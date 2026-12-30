"""Lists of which the program knows, while it runs, how large the numbers in them can be.

    var best = [0; n]
    for x in items {
      for i in (x.size..n).rev() { best[i] = best[i].max(best[i - x.size] + x.worth) }
    }

Every sum in the inner loop would have to be asked whether it fits. But nothing in `best` can be larger than what was there before
plus `x.worth`. So next to `best` lies one more number, its top: no element is further from 0 than that. One question before the inner
loop, does `top + |x.worth|` fit, then stands for all of them, and afterwards that is the new top. LLVM cannot find that out, since it
takes a look at all places where the list changes.

`Tops` finds the lists of a function for which that is possible: those of numbers, that begin with known ones, of which every change is
seen, and grows by no more than a sum. `TopsMixin` keeps their tops. A top is never too low; the largest number of all says that nothing
is known. codegen/clear.py asks for `growth` when it looks at a loop.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from functools import reduce

from core.layout import INT_TYPES
from core.tree import (
    AssignStmt, Binary, BlockExpr, Call, Cast, ClosureExpr, CompoundAssignStmt, ExprStmt, Field, ForStmt, IfExpr, Index, InOutArg, LetStmt, Lit, LockStmt, Match, MethodCall, Node,
    ParallelForStmt, ParallelScopeStmt, RangeExpr, TupleIndex, Unary, UnsafeStmt, Var, WhileStmt, children, render, walk,
)
from core.types import list_elem
from sema.common import MUTATING_KINDS, int_bits, int_range, is_unsigned, storage_origins
from sema.owners.places import owner

KEEPS = {"vec_sort", "vec_reverse", "vec_swap", "vec_truncate", "vec_pop", "vec_try_pop", "vec_clear", "vec_reserve", "vec_swap_remove", "vec_clone", "vec_capacity",
         "slice_swap"}  # none of these puts a number into a list that was not there
KNOWN = 1 << 61  # larger ones say too little


@dataclass
class Growth:
    """What one loop does to the tops. All sizes are trees that `TopsMixin._size` computes: a number, ("of", node), ("ends",), ("+" "*" "max", a, b)."""
    lists: set = field(default_factory=set)      # all that it reads or writes
    writes: list = field(default_factory=list)   # those that it writes
    sets: list = field(default_factory=list)     # what is written without a look at them
    adds: list = field(default_factory=list)     # what is added to one of their numbers before it is written
    fits: list = field(default_factory=list)     # (type, n, size): a sum of n of their numbers, and that much more, has to fit
    again: bool = False                          # a round may go on with what an earlier one wrote, so it adds up


def number(typ) -> bool:
    return typ in INT_TYPES and int_bits(typ) <= 64


class Tops:
    def __init__(self, tf, typed, checked, plan):
        self.tf, self.plans = tf, {}
        self.first = {}    # list -> where its numbers come from at first
        self.changes = {}  # node of a statement or a call -> (list, the number that is put into it)
        self.moves = {}    # node of a statement -> (list, the value it gets as a whole)
        nodes = list(walk(tf.ast.body))
        if not checked or any(isinstance(x, (ClosureExpr, ParallelForStmt, ParallelScopeStmt, LockStmt, UnsafeStmt)) for x in nodes):
            return
        self.first = {x.node_id: x.value for x in nodes if isinstance(x, LetStmt) and not x.lent and number(list_elem(tf.decl_types.get(x.node_id) or ""))}
        if not self.first:
            return
        self.within = {}   # node of a change -> the innermost loop around it
        self._see(tf.ast.body, None)
        loops = [x for x in nodes if isinstance(x, (ForStmt, WhileStmt)) and not any(isinstance(y, (ForStmt, WhileStmt)) for y in walk(x.body))]
        while self.first:
            self._settle()
            self.plans = {s.node_id: plan(tf, typed, s, checked, frozenset(self.first)) for s in loops}
            wrong = {decl for s in loops for decl in self._written_in(s) if (p := self.plans[s.node_id]) is None or p.growth is None}
            if not wrong:
                break
            self._drop(wrong)
        if not self.first or not any(p and p.growth and p.growth.fits for p in self.plans.values()):  # it would only cost time
            self.first, self.plans = {}, {}

    def _drop(self, wrong):
        self.first = {decl: value for decl, value in self.first.items() if decl not in wrong}

    def _list(self, e):
        """The list of `self.first` that `e` names."""
        decl = self.tf.resolved.get(e.node_id) if isinstance(e, Var) else None
        return decl if decl in self.first else None

    def _behind(self, e) -> set:
        """The lists that `e` may look into, by whatever name."""
        decls = {self.tf.resolved.get(x.node_id) for x in walk(e) if isinstance(x, Var)}
        return decls.union(s[1] for d in decls for s in storage_origins(self.tf.alias_info.get(d, {}).get("base_storage")))

    def _written_in(self, loop):
        return {decl for node, (decl, _value) in self.changes.items() if self.within.get(node) is loop and decl in self.first}

    def _see(self, tree, loop):
        """Goes through all places where such a list is named. One where it might change unseen ends it."""
        if isinstance(tree, tuple):
            for x in tree:
                self._see(x, loop)
            return
        if not isinstance(tree, Node):
            return
        if isinstance(tree, (ForStmt, WhileStmt)):
            loop = tree
        if isinstance(tree, InOutArg) or isinstance(tree, (ForStmt, Match)) and tree.inout:
            self._drop(self._behind(tree.expr if isinstance(tree, InOutArg) else tree.iterable if isinstance(tree, ForStmt) else tree.scrutinee))
        elif isinstance(tree, (AssignStmt, CompoundAssignStmt)):
            target = tree.target
            if (decl := self._list(target)) is not None:
                self.moves[tree.node_id] = decl, tree.value
            elif isinstance(target, Index) and (decl := self._list(target.obj)) is not None:
                self.changes[tree.node_id], self.within[tree.node_id] = (decl, tree), loop
            else:  # through a part of it that has a name
                self._drop(self._behind(owner(target, lambda call: True)))
        elif isinstance(tree, LetStmt) and tree.node_id in self.first:
            self.moves[tree.node_id] = tree.node_id, tree.value
        elif isinstance(tree, MethodCall) and (decl := self._list(tree.obj)) is not None:
            kind = self.tf.builtin_calls.get(tree.node_id, {}).get("kind")
            if kind in ("vec_push", "vec_resize") and isinstance(tree.args[-1], (Lit, Var)):
                self.changes[tree.node_id], self.within[tree.node_id] = (decl, tree.args[-1]), loop
            elif kind not in KEEPS and not (tree.name in ("as_slice", "__slice") and not tree.receiver_inout):
                self._drop({decl})
        elif isinstance(tree, MethodCall) and (tree.receiver_inout or tree.node_id in self.tf.method_calls or (
                kind := self.tf.builtin_calls.get(tree.node_id, {}).get("kind")) in MUTATING_KINDS and kind not in KEEPS):
            self._drop(self._behind(tree.obj))
        for part in children(tree):
            self._see(part, loop)

    def _settle(self):
        """A list that gets its numbers from one that is not known is not known either."""
        while wrong := {decl for decl, value in self.moves.values() if decl in self.first and self.source(value) is None}:
            self._drop(wrong)

    def source(self, value):
        """Where all the numbers of a list come from: another list, 0 if it has none, or None."""
        if isinstance(value, IfExpr) and isinstance(value.test, Lit) and value.test.value is True:
            return self.source(value.then_expr)
        if isinstance(value, BlockExpr):
            return self.source(value.tail)
        kind = self.tf.builtin_calls.get(value.node_id, {}).get("kind") if isinstance(value, Node) else None
        if kind == "vec_new":
            return 0
        if isinstance(value, Call) and kind == "lib_take" or isinstance(value, MethodCall) and kind == "vec_clone":
            value = value.args[0] if isinstance(value, Call) else value.obj
        return self._list(value)


# ---- what a loop does to them ----
def growth(look, nodes, tracked) -> Growth | None:
    """For codegen/clear.py: what the loop `look` adds to the lists `tracked`, or None if that cannot be said."""
    tf, out = look.tf, Growth()

    def the_list(e):
        decl = tf.resolved.get(e.obj.node_id) if isinstance(e, Index) and isinstance(e.obj, Var) else None
        return decl if decl in tracked else None

    def size(e):
        """(how many elements are summed up in `e`, how much is added to them at most), or None."""
        typ = look.typ(e)
        if not number(typ):
            return None
        most = max(map(abs, look.limit_anyway(e)))
        if most <= min(KNOWN, int_range(typ)[1] // 4) and the_list(e) is None:
            return 0, most
        if isinstance(e, Var):
            decl = tf.resolved.get(e.node_id)
            if decl in look.values:
                return size(look.values[decl])
            if decl == look.loop.node_id and isinstance(look.loop.iterable, RangeExpr):
                return 0, ("ends",)
            if decl in given:  # a `var` of the loop: it is one of the numbers that it gets
                values, given[decl] = given[decl], None
                found = reduce(either, map(size, values)) if values else None
                given[decl] = values
                return found
        if isinstance(e, (Var, Field, TupleIndex)):
            return (0, ("of", e)) if look.evenly(e) == 0 else None
        if isinstance(e, Index):
            return (1, 0) if the_list(e) is not None else None
        if isinstance(e, Cast):
            (low, high), (least, most) = int_range(typ), int_range(look.typ(e.expr)) if look.typ(e.expr) in INT_TYPES else (1, 0)
            return size(e.expr) if low <= least <= most <= high else None
        if isinstance(e, Unary):
            return size(e.operand) if e.op == "-" else None
        if isinstance(e, IfExpr):
            return None if None in (e.then_expr, e.else_expr) else either(size(e.then_expr), size(e.else_expr))
        if isinstance(e, BlockExpr):
            return size(e.tail)
        if isinstance(e, MethodCall):
            return size(e.obj) if e.name in ("abs", "clone") and not e.args else either(size(e.obj), size(e.args[0])) if e.name in ("min", "max") else None
        if not isinstance(e, (Binary, CompoundAssignStmt)):
            return None
        left, right = map(size, (e.target, e.value) if isinstance(e, CompoundAssignStmt) else (e.left, e.right))
        if e.op in ("/", "%", ">>"):
            return left
        if e.op == "-" and is_unsigned(typ):
            return left  # else it stops
        if left is None or right is None:
            return None
        if e.op in ("+", "-"):
            return left[0] + right[0], ("+", left[1], right[1])
        return (0, ("*", left[1], right[1])) if e.op == "*" and left[0] == right[0] == 0 else None

    def either(a, b):
        return None if a is None or b is None else (max(a[0], b[0]), ("max", a[1], b[1]))
    given = {s.node_id: [s.value] for s in nodes if isinstance(s, LetStmt) and s.mutable and number(look.typ(s.value))}
    for s in nodes:
        decl = tf.resolved.get(s.target.node_id) if isinstance(s, (AssignStmt, CompoundAssignStmt)) and isinstance(s.target, Var) else None
        if given.get(decl):
            given[decl] = [*given[decl], s.value] if isinstance(s, AssignStmt) else None
    lists = {the_list(x) for x in nodes} - {None}
    changes = [s for s in nodes if isinstance(s, (AssignStmt, CompoundAssignStmt)) and the_list(s.target) is not None]
    for s in changes:
        found = size(s if isinstance(s, CompoundAssignStmt) else s.value)
        if found is None or found[0] > 1:  # it might be twice as large after each run of the loop: that soon says nothing
            return None
        (out.adds if found[0] else out.sets).append(found[1])
    if not lists or sum(isinstance(x, Var) and tf.resolved.get(x.node_id) in tracked for x in nodes) != sum(
            the_list(x) is not None or isinstance(x, Field) and x.name == "len" and isinstance(x.obj, Var) and tf.resolved.get(x.obj.node_id) in tracked for x in nodes):
        return None
    out.writes = list(dict.fromkeys(the_list(s.target) for s in changes))
    out.lists = lists
    out.again = any(not _before(look, s, x, nodes) for s in changes for x in nodes
                    if the_list(x) == the_list(s.target) and (x is not s.target or isinstance(s, CompoundAssignStmt)))
    for node, (at, typ, what, _known) in look.plan.flags.items():
        if (what in ("+", "*", "abs") or what == "-" and not is_unsigned(typ)) and (found := size(at)) is not None:
            look.plan.free.add(node)
            out.fits.append((typ, *found))
    look.plan.flags = {node: flag for node, flag in look.plan.flags.items() if node not in look.plan.free}
    return out if out.fits or out.writes else None


def _before(look, s, other, nodes) -> bool:
    """Is what lies at `other` never something that this loop has written in `s`?"""
    place = s.target
    if look.evenly(place.index) is None or look.evenly(other.index) is None:
        return False
    here, there = look._weighed(place.index), look._weighed(other.index)
    step = here.get(look.loop.node_id, 0)
    apart = {x: there.get(x, 0) - here.get(x, 0) for x in here.keys() | there.keys()}
    apart = {x: n for x, n in apart.items() if n}
    if not step or look.loop.node_id in apart or any(key[0] in here or key[0] in there for key in look.plan.changed):
        return False
    if not apart:
        return render(place.index) == render(other.index) and _first(nodes, s, other)
    if apart.keys() == {""}:
        return (apart[""] > 0) == (step > 0) or apart[""] % step != 0
    return apart.pop("", 0) == 0 and all((n > 0) == (step > 0) and look.plan.apart_by.get(x, (None, 0))[1] >= 1 for x, n in apart.items())


def _first(nodes, s, other) -> bool:
    """Is `other` read before `s` writes, in the same round? Its own value is; what stands behind it is not."""
    if any(x is other for x in walk(s)):
        return True
    order = [id(x) for x in nodes]
    return order.index(id(other)) < order.index(id(s))


class TopsMixin:
    tops = None

    def find_tops(self):
        """At the start of a function."""
        from .clear import plan
        self.tops = Tops(self.tf, self.typed, self.checked and self.profile != "debug", plan)
        for decl in self.tops.first:
            self.add_entry_alloca(f"%top_{decl} = alloca i64, align 8")
            self.set_top(decl, "-1")

    def top(self, decl) -> str:
        return self.load("i64", f"%top_{decl}", 8)

    def set_top(self, decl, value):
        self.store("i64", value, f"%top_{decl}", 8)

    def raise_top(self, decl, value):
        self.set_top(decl, self._umax(self.top(decl), value))

    def after_change(self, s, value=None):
        """The statement `s` is done, and has put `value` into an element."""
        tops = self.tops
        if not tops or not tops.first or self.terminated:
            return
        decl, new = tops.moves.get(s.node_id, (None, None))
        if decl in tops.first:  # `var a = [0; n]`, `a = b`
            source = tops.source(new)
            return self.set_top(decl, "0" if source == 0 else self.top(source))
        at = s.expr if isinstance(s, ExprStmt) else s
        decl, new = tops.changes.get(at.node_id, (None, None))
        if decl in tops.first and getattr(tops.within[at.node_id], "node_id", None) not in tops.plans:  # such a loop has seen to it before it began
            typ = self.tf.expr_types[(new if value is None else s.target).node_id]
            self.raise_top(decl, self._magnitude(self.lower_expr(new) if value is None else value, typ))

    def _umax(self, a, b) -> str:
        return self.let(f"call i64 @llvm.umax.i64(i64 {a}, i64 {b})")

    def _magnitude(self, value, typ) -> str:
        """How far from 0, as a number of 64 bits without a sign."""
        ll = self.int_ll(typ)
        if ll != "i64":
            value = self.let(f"{'z' if is_unsigned(typ) else 's'}ext {ll} {value} to i64")
        return value if is_unsigned(typ) else self.let(f"call i64 @llvm.abs.i64(i64 {value}, i1 false)")

    def _size(self, tree, ends) -> str:
        """What a tree of `growth` comes to; if that is too much for 64 bits, the largest number there is."""
        if isinstance(tree, int):
            return str(tree)
        what = tree[0]
        if what == "of":
            return self._magnitude(self.lower_expr(tree[1]), self.tf.expr_types[tree[1].node_id])
        if what == "ends":
            return ends
        a, b = (self._size(x, ends) for x in tree[1:])
        if what == "max":
            return self._umax(a, b)
        return self._sum(a, b) if what == "+" else self._product(a, b)

    def _product(self, a, b) -> str:
        both = self.let(f"call {{ i64, i1 }} @llvm.umul.with.overflow.i64(i64 {a}, i64 {b})")
        return self.let(f"select i1 {self.let(f'extractvalue {{ i64, i1 }} {both}, 1')}, i64 -1, i64 {self.let(f'extractvalue {{ i64, i1 }} {both}, 0')}")

    def _sum(self, a, b) -> str:
        return a if b == "0" else b if a == "0" else self.let(f"call i64 @llvm.uadd.sat.i64(i64 {a}, i64 {b})")

    def ask_tops(self, grown: Growth, more="0", span=None) -> dict:
        """Before a loop, of which `more` rounds follow the first: may it leave out the questions of `grown.fits`? From here on the tops are what they are after
        the loop in any case. Returns lower ones, for the loop without questions."""
        ends = "0" if span is None else self._umax(*(self._magnitude(x, span[0]) for x in span[1:])) if number(span[0]) else "-1"
        before = {decl: self.top(decl) for decl in sorted(grown.lists)}
        most, added = reduce(self._umax, [*before.values(), *(self._size(x, ends) for x in grown.sets)]), reduce(self._sum, (self._size(x, ends) for x in grown.adds), "0")
        above = self._sum(most, self._product(added, self._sum(more, "1")) if added != "0" else "0")
        for decl in grown.writes:
            self.set_top(decl, self._umax(before[decl], above))
        for t, n in dict.fromkeys((t, n) for t, n, _ in grown.fits):
            size = reduce(self._umax, (self._size(x, ends) for *other, x in grown.fits if other == [t, n]))
            there = above if grown.again else most
            self.guard_ok_if(self.let(f"icmp ule i64 {self._sum(there if n == 1 else self._product(there, n) if n else '0', size)}, {min(int_range(t)[1], (1 << 63) - 1)}"))
        return {} if grown.again or not grown.writes else dict.fromkeys(grown.writes, self._sum(most, added))
