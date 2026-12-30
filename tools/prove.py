"""Which promises of a program hold for every input? Decided by reading the function, without running it.

A function is followed along all of its ways at once: a number is a sum of unknowns, and a way is the list of what has to
be true to be on it. A promise is proven when "on this way, and the promise is broken" has no solution in whole numbers.
A loop is followed once, from any state that its invariants allow; the invariants are guessed, and those that do not
hold are dropped until the rest keeps itself.

"Proven" is about functions that come back: + - * stop the program when the result does not fit, and so does an index
outside of a list. A contract itself has to be computed without such a stop; only its + - * are those of mathematics,
without a largest number. What is not followed (what a text says, floats, closures, threads) gives an unknown value or no
answer, never a wrong one.

`forall x in v` is shown for one number of an element that nobody knows anything about: `self.at`. What was shown for it holds for
every number; so a `forall` that is counted on may stand only where `each_alike` says so, and not under a `not`.
"""
from __future__ import annotations

from core.layout import FLOAT_TYPES, INT_TYPES
from collections import namedtuple
from itertools import count, islice

from core.tree import (
    AssignStmt, Binary, BoolOp, BreakStmt, Call, Cast, ClosureExpr, Compare, CompoundAssignStmt, ContinueStmt, DeferStmt, EnumInit,
    ExprStmt, Field, ForStmt, IfExpr, IfStmt, Implies, InOutArg, Index, LetStmt, Lit, LockStmt, Match, MethodCall, OldExpr,
    ParallelForStmt, ParallelScopeStmt, Quantifier, RangeExpr, ReturnStmt, StructLit, TupleIndex, TupleLetStmt, TupleLit, Unary,
    UnsafeStmt, Var, WhileStmt, operands, walk,
)
from core.types import args_of, is_a, list_elem, slice_elem, vec_elem
from sema.common import int_bits, int_range
from sema.owners.places import owner, steps
from tools import floats as fl
from tools.floats import FVal
from tools.linear import FALSE, TRUE, Fuel, GiveUp, atom, both, either, eq, impossible, le, lt, negated, number, plus, solutions, times

STEPS = 1_000_000  # for one function
QUESTION = 40_000  # for one question about it
WAYS = 400       # through one function
TOGETHER = 16    # so many ways at one place become one
FEW = 4          # a condition of a contract that is true on more ways than these says nothing
LAPS = 8         # a loop with so few rounds is followed round by round
LINKED = 6       # so many elements of a list are compared with a new one
SHORT = 60       # a function with so few parts is followed where it is called
DOUBTS = 8       # so many ways are remembered on which one promise is not shown
NOT_FOLLOWED = (ClosureExpr, DeferStmt, LockStmt, ParallelScopeStmt, UnsafeStmt)
COMPARE = {"<": lt, "<=": le, "==": eq, ">": lambda x, y: lt(y, x), ">=": lambda x, y: le(y, x), "!=": lambda x, y: either(lt(x, y), lt(y, x))}
LONGEST = (1 << 63) - 1
TEXT = ("Str", "String")
SAME = {"slice_view", "vec_clone", "deep_clone", "lib_copy", "lib_str_clone", "lib_as_str", "lib_as_bytes", "lib_from_str", "lib_take"}
LOOKS = SAME | {"lib_len", "lib_get", "lib_look", "lib_contains", "lib_cut", "lib_eq", "lib_cmp", "lib_opt_is_some", "lib_opt_is_none", "lib_res_is_ok",
                "lib_res_is_err", "lib_unwrap_or", "slice_first", "slice_last", "vec_capacity", "lib_map_keys", "lib_set_contains"}
SHORTER = {"vec_pop", "vec_try_pop", "vec_swap_remove", "vec_remove"}
NEVER_STOPS = LOOKS - {"lib_cut"} | {"vec_resize", "vec_push"}  # what a contract may use without a proof that it can be computed
REORDER = {"vec_swap", "vec_sort", "vec_reverse"}

Promise = namedtuple("Promise", "line text proven")  # `text` as it is written; of a function that is called, with its name in front


class Stops(Exception):
    """A contract may stop the program instead of saying yes or no; with what is true where it does."""


class Obj:
    """A value with parts: of a struct, a tuple, an enum, a list. It never changes; `part` finds out about a part when somebody asks."""
    def __init__(self, typ, parts=(), base=None):
        self.typ, self.parts, self.base = typ, dict(parts), base

    def part(self, key, make):
        at = self
        while at is not None:
            if key in at.parts:
                return at.parts[key]
            last, at = at, at.base
        last.parts[key] = made = make()
        return made

    def itself(self):
        """What a view without parts of its own looks at."""
        return self if self.base is None or self.parts else self.base.itself()

    def having(self, parts):
        return Obj(self.typ, parts, self)


class State:
    """What the variables hold on one way through the function, and what is true on it."""
    __slots__ = ("env", "facts", "age", "fbounds")

    def __init__(self, env, facts=(), age=0, fbounds=None):
        self.env, self.facts, self.age, self.fbounds = env, facts, age, fbounds  # age: how often somebody wrote through a slice

    def put(self, decl, value):
        return State({**self.env, decl: value}, self.facts, self.age, self.fbounds)

    def add(self, *formulas):
        """None when that cannot be true."""
        more = both(*formulas)
        return None if more == FALSE else self if more == TRUE else State(self.env, (*self.facts, more), self.age, self.fbounds)

    def with_fbounds(self, updates: dict):
        return State(self.env, self.facts, self.age, {**(self.fbounds or {}), **updates})


class Bodiless(Exception):
    """The body of this function is needed, and `kaelo check` left it out (sema/facts/memory.py): then the program is read again with all of them."""


class Prover:
    def __init__(self, typed):
        self.typed, self.done, self.busy = typed, {}, set()
        self.same_lists = {name for name, tf in typed.functions.items() if tf.module_id == "$std" and tf.ast.name.startswith("equal_lists__")}
        self.relied = {}  # name -> the functions whose contract or body had a part in what was found out about it
        self.walks = {}  # name -> the walk that `done` comes from

    @staticmethod
    def called(tf) -> set:
        return {c for t in (tf.call_targets, tf.method_calls) for c in map(_callee, t.values())}

    def has(self, name) -> bool:
        """Is there anything to prove?"""
        tf = self.typed.functions[name]
        return bool(tf.ast.ensures) or any(c in self.typed.functions and self.typed.functions[c].ast.requires for c in self.called(tf))

    def promises(self, name) -> tuple[list[Promise], list[Promise]]:
        """(each `ensure`, each `require` of a function it calls)"""
        tf = self.typed.functions[name]
        if tf.before:
            if tf.before.ensures is None:  # nobody asked for them when its body was here
                raise Bodiless(name)
            return tuple([Promise(tf.ast.span.line + down, text, True) for down, text in part] for part in (tf.before.ensures, tf.before.calls))
        if not self.has(name):
            return [], []
        if name not in self.done:
            self.busy.add(name)
            try:
                own, calls = self.shown(name, trust=True)
                if not all(p.proven for p in own) and name in self.called(tf):
                    own, calls = self.shown(name, trust=False)  # it may not count on itself
            except (GiveUp, RecursionError):
                own, calls = [Promise(c.span.line, text, False) for c, text in zip(tf.ast.ensures, tf.ensures)], self._unproven_calls(tf)
            self.busy.discard(name)
            self.done[name] = own, calls
        return self.done[name]

    def _unproven_calls(self, tf) -> list[Promise]:
        """Every `require` of a function called inside `tf` when the body was not followed."""
        out = []
        for n in walk(tf.ast.body):
            cname = _callee(tf.call_targets.get(n.node_id) or tf.method_calls.get(n.node_id))
            callee = self.typed.functions.get(cname) if cname else None
            if callee and callee.requires:
                line = n.span.line if getattr(n, "span", None) else tf.ast.span.line
                for req in callee.requires:
                    out.append(Promise(line, f"{callee.ast.name}: require {req}", False))
        return out

    def shown(self, name, trust):
        """What one walk through the function shows. If that is not all, and it calls short functions that promise nothing, a second
        one follows these into their bodies; that takes longer and may be too much, so what the first one has shown stays."""
        first = _Walk(self, name, trust)
        try:
            own, calls = first.run()
        except (GiveUp, RecursionError):
            own = None
        self.walks[name] = first
        if own is not None and all(p.proven for p in (*own, *calls.values())) or not first.helpers:
            if own is None:
                raise GiveUp("not followed")
            return own, [*calls.values()]
        second = _Walk(self, name, trust, helped=True)
        try:
            more, found = second.run()
        except (GiveUp, RecursionError):
            if own is None:
                raise
            return own, [*calls.values()]
        self.walks[name] = second
        if own is not None:
            more = [a if a.proven else b for a, b in zip(own, more)]
            found = {key: p if p.proven else found.get(key, p._replace(proven=True)) for key, p in calls.items()}  # else it is never called there
        return more, [*found.values()]

    def holds(self, name) -> bool:
        """May a caller count on what this function promises?"""
        return name not in self.busy and all(p.proven for p in self.promises(name)[0])


def _callee(target):
    return target.get("callee") if isinstance(target, dict) else target


class _Walk:
    def __init__(self, prover, name, trust, helped=False):
        self.helped, self.helpers = helped, False  # does it follow short functions? are there any?
        self.prover, self.typed, self.name, self.trust = prover, prover.typed, name, trust
        self.tf = self.root = self.typed.functions[name]
        self.fuel, self.ways, self.numbers, self.ranges = Fuel(STEPS), 0, count(1), {}
        self.known = {}      # a sum -> the atom for its half, its rest ...
        self.exits = []      # (state, "return" or "break" or "continue", value or label)
        self.calls = {}      # (call, number of the require) -> (line, its text, doubts)
        self.own = []        # the doubts about each `ensure`: what is true on a way where it is not shown
        self.at_one = False  # `self.at` is an element that a `forall` speaks about right now
        self.inside = (name,)  # the functions whose body is followed now
        self.contract = None   # what runs is a contract: "shown" has to be computed without a stop, "trusted" was computed already
        self.each = []  # (guard, a list, the `require forall x in list` about it)
        self.orders = []  # (guard, a list, "<" or "<=" ..., first, last): each of these elements stands so to the next one
        self.spans = []  # (guard, a list, the `require forall i in a..b` that reads it, what it adds to i to do so)
        self.at = atom(next(self.numbers))  # any number at all, a negative one too: `forall i in -5..5`
        self._in_computed = False
        self._pw_target = None  # (dst_decl, loop_decl, pw_key) during pointwise map evaluation
        self._red_target = None  # (acc_decl, op, red_key, hit_key) during pointwise reduction evaluation
        self._active_reds = ()  # reduction summaries executed along the current path before checking `ensure`
        self.f_preds: dict[tuple, tuple] = {}  # bool formula -> ("cmp", op, a, b) or ("pred", kind, a) for IEEE 754 float tracking
        self.f_diff: dict[tuple[tuple, tuple], float] = {}  # (expr_a, expr_b) -> certified |a - b| <= eps from Higham's theorem

    def run(self):
        fn, tf = self.tf.ast, self.tf
        if not self.typed.checked or tf.extern_calls or any("Ptr[" in t or "RawPtr" in t for t in tf.expr_types.values()) \
                or any(isinstance(n, NOT_FOLLOWED) or getattr(n, "unsafe", False) for s in fn.body for n in walk(s)):
            raise GiveUp("not followed")
        self.entry = state = State({p.node_id: self.fresh(tf.param_types.get(p.node_id, p.type)) for p in fn.params})
        for clause in fn.requires:
            state = state and self.trusting(clause, state)
            for part in self.parts(clause):
                if not state or not isinstance(part, Quantifier) or part.kind != "forall" or not self.each_alike(part.body):
                    continue
                if isinstance(part.iterable, RangeExpr):
                    for of, more in self.reads(part):
                        for end, obj in self.quietly(of, state):
                            self.spans.append((self._guard_of(end, state), obj, part, more))
                    self.orders += self.ordered(part, state)
                else:
                    for end, obj in self.quietly(part.iterable, state):
                        self.each.append((self._guard_of(end, state), obj, part))
        self.own = own = [[] for _ in fn.ensures]
        if state is not None:
            self.entry = State(self.entry.env, state.facts, 0, state.fbounds)
            for end in self.block(fn.body, state):
                self.exits.append((end, "return", None))
            for end, how, value in self.exits:
                if how != "return":
                    raise GiveUp("a loop was left in a way that is not followed")
                end = end if value is None else end.put(tf.result_decl_id, value)
                self._active_reds = tuple(v for k, v in end.env.items() if isinstance(k, tuple) and k[0] == "_red")
                try:
                    for i, clause in enumerate(fn.ensures):
                        own[i] += self.doubts(clause, end) if len(own[i]) < DOUBTS else ()
                finally:
                    self._active_reds = ()
        return ([Promise(c.span.line, text, not doubts) for c, text, doubts in zip(fn.ensures, tf.ensures, own)],
                {key: Promise(line, text, not doubts) for key, (line, text, doubts) in self.calls.items()})

    def where_in_doubt(self, tries):
        """What the unknowns may be where something was not shown, a few answers for each such place. It may still hold there."""
        for facts in (f for doubts in (*self.own, *(c[2] for c in self.calls.values())) for f in doubts[:DOUBTS]):
            try:
                yield from islice(solutions(self.limited(facts, wide=True), Fuel(QUESTION)), tries)
            except (GiveUp, RecursionError):
                pass

    # ---- unknown values ----
    def unknown(self, typ):
        a = next(self.numbers)
        self.ranges[a] = int_range(typ)
        return atom(a)

    def fresh(self, typ):
        if typ in INT_TYPES:
            return self.unknown(typ)
        if typ in FLOAT_TYPES:
            return fl.unknown(typ, next(self.numbers))
        if typ == "bool":
            return self.some_bool()
        return Obj(typ)

    def _narrow_f(self, v: FVal, state: State | None) -> FVal:
        if state is not None and state.fbounds and v.expr in state.fbounds:
            return fl.meet(v, state.fbounds[v.expr])
        return v

    def _apply_f(self, state: State, formula) -> State | None:
        if formula[0] == "and":
            for part in formula[1]:
                state = self._apply_f(state, part)
                if state is None:
                    return None
            return state
        if (info := self.f_preds.get(formula)) is not None:
            truth = True
        elif (info := self.f_preds.get(negated(formula))) is not None:
            truth = False
        else:
            return state
        if info[0] == "pred":
            _, kind, a = info
            a2 = fl.refine_pred(kind, self._narrow_f(a, state), truth)
            return None if a2 is None else state.with_fbounds({a2.expr: a2})
        _, op, a, b = info
        res = fl.refine_compare(op, self._narrow_f(a, state), self._narrow_f(b, state), truth)
        if res is None:
            return None
        return state.with_fbounds({res[0].expr: res[0], res[1].expr: res[1]})

    def _refine_add(self, state: State, formula) -> State | None:
        s = state.add(formula)
        return None if s is None else self._apply_f(s, formula)

    def _f_compare(self, op: str, a: FVal, b: FVal, state: State | None):
        a, b = self._narrow_f(a, state), self._narrow_f(b, state)
        if not a.may_nan and not b.may_nan and self.f_diff.get((a.expr, b.expr)) == 0.0:
            return TRUE if op in ("==", "<=", ">=") else FALSE
        dec = fl.compare(op, a, b)
        if dec is not None:
            return TRUE if dec else FALSE
        fb = self.some_bool()
        self.f_preds[fb] = ("cmp", op, a, b)
        return fb

    def _f_pred(self, kind: str, a: FVal, state: State | None):
        a = self._narrow_f(a, state)
        dec = fl.test_pred(kind, a)
        if dec is not None:
            return TRUE if dec else FALSE
        fb = self.some_bool()
        self.f_preds[fb] = ("pred", kind, a)
        return fb

    def some_bool(self):
        a = next(self.numbers)
        self.ranges[a] = 0, 1
        return le(number(1), atom(a))

    def length(self, obj):
        def new():
            whole = obj
            while whole.base:
                whole = whole.base
            if is_a(whole.typ, "Array"):
                return number(int(args_of(whole.typ)[1]))
            a = next(self.numbers)
            self.ranges[a] = 0, LONGEST
            return atom(a)
        return obj.part("len", new)

    def element(self, obj, typ, age):
        """The one with the number `self.at`."""
        return obj.part(("at", age), lambda: self.fresh(typ))

    def tag(self, obj):
        def new():
            a = next(self.numbers)
            self.ranges[a] = 0, len(self.typed.enums[obj.typ]) - 1
            return atom(a)
        return obj.part("tag", new)

    def is_variant(self, obj, *names):
        order = [name for name, _ in self.typed.enums[obj.typ]]
        return either(*(eq(self.tag(obj), number(order.index(n))) for n in names))

    # ---- is it true? ----
    def possible(self, state, *more) -> bool:
        return not self.contradiction((*state.facts, *more))

    def limited(self, facts, wide):
        """The facts, and between which numbers the unknowns in them are; with `wide` also the limits of 64 bits."""
        facts = [f[1] if f[0] == "wide" else f for f in facts if wide or f[0] != "wide"]
        used, open_ = set(), list(facts)
        while open_:
            f = open_.pop()
            if f[0] == "le":
                used.update(a for a, _ in f[1][0])
            else:
                open_ += f[1]
        limits = []
        for a in used:
            lo, hi = self.ranges.get(a, (None, None))
            if lo is not None and (wide or abs(lo) < 1 << 40):
                limits.append(le(number(lo), atom(a)))
            if hi is not None and (wide or hi < 1 << 40):
                limits.append(le(atom(a), number(hi)))
        return [*limits, *facts]

    def contradiction(self, facts, wide=False) -> bool:
        try:
            return impossible(self.limited(facts, wide), self.fuel.part(QUESTION))
        except GiveUp:
            if self.fuel.left < 0:
                raise
            return False  # nobody knows

    def proven(self, state, formula, wide=False) -> bool:
        if formula == TRUE:
            return True
        if self.f_preds and self._apply_f(state, negated(formula)) is None:
            return True
        return self.contradiction((*state.facts, negated(formula)), wide)

    # ---- contracts ----
    def parts(self, clause):
        """`a and b` promises two things."""
        if isinstance(clause, BoolOp) and clause.op == "and":
            return [*self.parts(clause.left), *self.parts(clause.right)]
        return [clause]

    def doubts(self, clause, state) -> list:
        """What is true where the clause may be false; nothing if it is shown."""
        for part in self.parts(clause):
            if sum(map(self.of_each, walk(part))) > (not self.at_one):
                return [state.facts]  # all of them would speak about the same element
            try:
                ways = self.quietly(part, state, "shown")
            except Stops as stop:
                return [stop.args[0]]
            if not ways and self.possible(state):
                return [state.facts]
            found = [(*s.facts, negated(f)) for s, f in ways if not self.proven(s, f)]
            if found:
                return found
        return []

    def trusting(self, clause, state):
        """The state where the clause is true, or None."""
        for part in self.parts(clause):
            each = sum(map(self.of_each, walk(part)))
            if each and not (self.of_each(part) and each == 1):
                continue
            said = self.quietly(part, state)
            ways = [end for s, f in said for end in [self._refine_add(s, f)] if end is not None and self.possible(end)]
            if said and not ways:
                return None
            if 0 < len(ways) <= FEW:
                state = ways[0] if len(ways) == 1 else self.merged(ways)
        return state

    def of_each(self, e) -> bool:
        """Does this speak about each element of a list? `a == b` for lists does, too."""
        return isinstance(e, Quantifier) or isinstance(e, Call) and self.tf.call_targets.get(e.node_id, "") in self.prover.same_lists

    def each_alike(self, e) -> bool:
        """Is `e` still true when each `forall` in it speaks about one element only, whichever that is?"""
        if isinstance(e, Quantifier):
            return e.kind != "forall" or self.each_alike(e.body)
        if isinstance(e, BoolOp):
            return self.each_alike(e.left) and self.each_alike(e.right)
        if isinstance(e, Implies):
            return self.each_alike(e.right) and not any(map(self.of_each, walk(e.left)))
        return self.of_each(e) or not any(map(self.of_each, walk(e)))

    def same_elements(self, a, b, state):
        """`a == b` for lists: they are as long, and the element `self.at` is the same."""
        elem = list_elem(a.typ)
        x, y = self.element(a, elem, state.age), self.element(b, elem, state.age)
        size = self.length(a)
        same = self._f_compare("==", x, y, state) if isinstance(x, FVal) and isinstance(y, FVal) else self.compared("==", x, y)
        return both(eq(size, self.length(b)), either(lt(self.at, number(0)), le(size, self.at), same))

    def quietly(self, e, state, how="trusted"):
        """Contracts do nothing, so what happens in them is no obligation."""
        kept = self.calls, self.contract
        self.calls, self.contract = {}, how
        try:
            return self.eval(e, state)
        finally:
            self.calls, self.contract = kept

    def met(self, key, found):
        """A call keeps a `require` only if it does so on every way."""
        line, text, doubts = found
        self.calls[key] = line, text, [*(self.calls[key][2] if key in self.calls else ()), *doubts]

    def goes_on(self, state, *formulas):
        """The state after a step that stops the program unless they are true; None when it certainly stops."""
        if self.contract == "shown" and not self.proven(state, both(*formulas), wide=True):
            raise Stops((*state.facts, negated(both(*formulas))))
        return state.add(*formulas)

    def fits(self, state, r, typ):
        """The same for a result that has to fit into its type. Limits of 64 bits matter only to another such question:
        they are kept as a "wide" fact, which the others do not look at."""
        (lo, hi), narrow = int_range(typ), int_bits(typ) < 40
        limits = both(le(number(lo), r), le(r, number(hi)))
        if self.contract == "shown":
            return self.goes_on(state, limits)
        if limits == FALSE:
            return None
        state = State(state.env, (*state.facts, ("wide", limits, r)), state.age, state.fbounds)
        return state if self.contract else state.add(*[le(number(lo), r)] * (narrow or lo == 0), *[le(r, number(hi))] * narrow)

    def may_stop(self, state):
        """After a step that is not followed and that may stop the program."""
        if self.contract == "shown" and self.possible(state):
            raise Stops(state.facts)

    # ---- places ----
    def place(self, e):
        """(variable, parts on the way, does it end at an element?, is it reached through a slice?) of a place."""
        path, inside, loose = [], False, False
        for x in steps(e, lambda call: True):
            if isinstance(x, Index):
                path, inside = [], True
                loose = loose or slice_elem(self.type_of(x.obj)) is not None
            elif isinstance(x, MethodCall):
                path, inside, loose = [], True, True
            elif isinstance(x, (Field, TupleIndex)):
                path.append(x.name if isinstance(x, Field) else x.index)
        root = owner(e, lambda call: True)
        decl = self.tf.resolved.get(root.node_id) if isinstance(root, Var) else None
        return decl, tuple(reversed(path)), inside, loose or slice_elem(self.type_of(e)) is not None

    def type_of(self, e):
        while isinstance(e, (InOutArg, OldExpr)):
            e = e.expr
        return self.tf.expr_types.get(e.node_id, "")

    def read(self, state, decl, path):
        value = state.env.get(decl)
        for key in path:
            if not isinstance(value, Obj):
                return None
            value = value.part(key, lambda v=value: self.fresh(self.part_type(v.typ, key)))
        return value

    def part_type(self, typ, key):
        if isinstance(key, int):
            args = args_of(typ)
            return args[key] if key < len(args) else ""
        return dict(self.typed.structs.get(typ, ())).get(key, "")

    def write(self, state, decl, path, value):
        if decl not in state.env:
            return state
        def change(old, path):
            if not path:
                return value
            if not isinstance(old, Obj):
                raise GiveUp("a part of something unknown")
            inner = old.part(path[0], lambda: self.fresh(self.part_type(old.typ, path[0])))
            return old.having({path[0]: change(inner, path[1:])})
        return state.put(decl, change(state.env[decl], path))

    def changed(self, state, e):
        """After somebody else wrote to the place `e`."""
        decl, path, inside, loose = self.place(e)
        if loose:
            state = State(state.env, state.facts, next(self.numbers))
        old = self.read(state, decl, path)
        if old is None:
            return state
        if isinstance(old, Obj) and (inside or slice_elem(old.typ) is not None) and list_elem(old.typ):
            return self.write(state, decl, path, Obj(old.typ, {"len": self.length(old)}))
        return self.write(state, decl, path, self.fresh(old.typ if isinstance(old, Obj) else self.type_of(e)))

    # ---- expressions: every way to evaluate one, as (state, value) ----
    def eval(self, e, state):
        self.fuel.burn()
        how = _EVAL.get(type(e))
        if how is None:
            raise GiveUp(type(e).__name__)
        return how(self, e, state)

    def eval_all(self, exprs, state):
        ways = [(state, [])]
        for e in exprs:
            ways = [(s2, [*values, v]) for s, values in ways for s2, v in self.eval(e, s)]
        return ways

    def unknown_value(self, e, state):
        ways = []
        for s, _ in self.eval_all(operands(e), state):
            for x in walk(e):
                if isinstance(x, InOutArg):
                    s = self.changed(s, x.expr)
            ways.append((s, self.fresh(self.type_of(e))))
        return ways

    def split(self, state, formula):
        """(the state where it is true, the state where it is not); None for a way that nobody can take"""
        out = []
        for f in (formula, negated(formula)):
            s = self._refine_add(state, f)
            if s is not None and f != TRUE:
                self.ways += 1
                if self.ways > WAYS * 20:
                    raise GiveUp("too many ways")
                s = s if self.possible(s) else None
            out.append(s)
        return out

    def _lit(self, e, state):
        value = e.value
        if isinstance(value, bool):
            return [(state, TRUE if value else FALSE)]
        if isinstance(value, int) and self.type_of(e) in INT_TYPES:
            return [(state, number(value))]
        if isinstance(value, (int, float)) and not isinstance(value, bool) and self.type_of(e) in FLOAT_TYPES:
            return [(state, fl.const(float(value), self.type_of(e)))]
        if isinstance(value, str):
            return [(state, Obj(self.type_of(e), {"len": number(len(value.encode()))}))]
        return [(state, self.fresh(self.type_of(e)))]

    def _var(self, e, state):
        bi = self.tf.builtin_calls.get(e.node_id, {})
        if bi.get("kind") == "constant" and isinstance(bi.get("value"), int):
            v = bi["value"]
            return [(state, (TRUE if v else FALSE) if isinstance(v, bool) else number(v))]
        value = state.env.get(self.tf.resolved.get(e.node_id))
        if isinstance(value, FVal):
            return [(state, self._narrow_f(value, state))]
        return [(state, self.fresh(self.type_of(e)) if value is None else value)]

    def _unary(self, e, state):
        out = []
        for s, v in self.eval(e.operand, state):
            if e.op == "not" and _is_bool(v):
                v = negated(v)
            elif e.op == "-" and _is_number(v):
                out += self.compute("-", number(0), v, self.type_of(e), s)
                continue
            elif e.op == "-" and isinstance(v, FVal):
                v = fl.neg(self._narrow_f(v, s))
            else:
                v = self.fresh(self.type_of(e))
            out.append((s, v))
        return out

    def _binary(self, e, state):
        return [w for s, (a, b) in self.eval_all((e.left, e.right), state) for w in self.compute(e.op, a, b, self.type_of(e), s)]

    def compute(self, op, a, b, typ, state):
        if typ in FLOAT_TYPES and isinstance(a, FVal) and isinstance(b, FVal):
            fa, fb = self._narrow_f(a, state), self._narrow_f(b, state)
            res = fl.binary(op, fa, fb)
            if op == "-" and (eps := self.f_diff.get((fa.expr, fb.expr))) is not None:
                res = fl.meet(res, FVal(typ, res.expr, -eps, eps, False))
            return [(state, res)]
        if not (typ in INT_TYPES and _is_number(a) and _is_number(b)):
            return [(state, self.fresh(typ))]
        facts, r = [], None
        if op in ("+", "-"):
            r = plus(a, b, 1 if op == "+" else -1)
        elif op == "*":
            if not a[0] or not b[0]:
                r = times(a, b[1]) if not b[0] else times(b, a[1])
            else:
                r = self.the("*", *sorted((a, b)), typ)
                facts.append(either(lt(a, number(0)), lt(b, number(0)), le(number(0), r)))
                facts.append(either(le(a, number(0)), le(b, number(0)), both(le(a, r), le(b, r))))
                facts.append(either(lt(number(0), a), lt(number(0), b), le(number(0), r)))
                if a == b:
                    facts += [le(number(0), r), le(a, r), le(times(a, -1), r)]
                facts += self._mccormick(a, b, r, state)
        elif op in ("/", "%"):
            q, rest = self.the("/", a, b, typ), self.the("%", a, b, typ)
            zero = number(0)
            if int_range(typ)[0] < 0:  # the smallest number has no opposite
                state = self.goes_on(state, either(lt(number(int_range(typ)[0]), a), lt(b, number(-1)), lt(number(-1), b)))
                if state is None:
                    return []
            if not b[0]:
                k = b[1]
                if k == 0:
                    return self.may_stop(state) or []
                if k > 0:
                    rest = plus(a, times(q, k), -1)
                    facts.append(either(both(le(zero, a), le(zero, q), le(zero, rest), lt(rest, b)),
                                        both(lt(a, zero), le(q, zero), le(rest, zero), lt(times(b, -1), rest))))
            else:
                state = self.goes_on(state, either(lt(b, zero), lt(zero, b)))
                if state is None:
                    return []
                facts += [either(lt(a, zero), le(b, zero), both(le(zero, q), le(q, a), le(zero, rest), le(rest, a), lt(rest, b)))]
            r = q if op == "/" else rest
        elif op == "&" and not b[0] and b[1] >= 0:
            r = self.unknown(typ)
            facts += [le(number(0), r), le(r, b)]
        elif op in ("<<", ">>"):
            state = self.goes_on(state, le(number(0), b), lt(b, number(int_bits(typ))))
            if state is None:
                return []
        if r is None:
            return [(state, self.unknown(typ))]
        state = state.add(*facts)
        if state and op in "+-*":
            if op == "*" and a[0] and b[0] and self.contract == "shown" and not any(f[0] == "wide" and f[2] == r for f in state.facts):
                raise Stops(state.facts)  # nobody knows if it fits, unless the function computed the same
            state = self.fits(state, r, typ)
        return [] if state is None else [(state, r)]

    def the(self, op, a, b, typ):
        key = op, a, b, typ
        if key not in self.known:
            self.known[key] = self.unknown(typ)
        return self.known[key]

    def _sum_bounds(self, x, state) -> tuple[int | None, int | None]:
        """Fast sound constant bounds `(lo, hi)` for a 1-atom linear sum from top-level facts in `state`."""
        terms, off = x
        if len(terms) != 1:
            return None, None
        v, k = terms[0]
        lo_v, hi_v = self.ranges.get(v, (None, None))
        if lo_v is not None and abs(lo_v) > 1_000_000_000:
            lo_v = None
        if hi_v is not None and abs(hi_v) > 1_000_000_000:
            hi_v = None
        stack = [f for f in state.facts if f[0] != "wide"]
        while stack:
            f = stack.pop()
            if f[0] == "and":
                stack.extend(f[1])
            elif f[0] == "le" and len(f[1][0]) == 1:
                (v2, ck), c = f[1][0][0], f[1][1]
                if v2 == v:
                    if ck > 0:
                        b = (-c) // ck
                        hi_v = b if hi_v is None else min(hi_v, b)
                    else:
                        m = -ck
                        b = (c + m - 1) // m
                        lo_v = b if lo_v is None else max(lo_v, b)
        lo = (None if lo_v is None else k * lo_v + off) if k > 0 else (None if hi_v is None else k * hi_v + off)
        hi = (None if hi_v is None else k * hi_v + off) if k > 0 else (None if lo_v is None else k * lo_v + off)
        if lo is not None and abs(lo) > 1_000_000_000:
            lo = None
        if hi is not None and abs(hi) > 1_000_000_000:
            hi = None
        if lo is not None and hi is not None and lo > hi:
            return None, None
        return lo, hi

    def _mccormick(self, a, b, r, state) -> list:
        """Exact McCormick bilinear envelope inequalities for integer `r == a * b` over `[la, ua] x [lb, ub]`."""
        la, ua = self._sum_bounds(a, state)
        lb, ub = self._sum_bounds(b, state)
        if la is None and ua is None and lb is None and ub is None:
            return []
        out = []
        if la is not None and lb is not None:
            out.append(le(plus(plus(times(a, lb), times(b, la)), number(-la * lb)), r))
        if ua is not None and ub is not None:
            out.append(le(plus(plus(times(a, ub), times(b, ua)), number(-ua * ub)), r))
        if la is not None and ub is not None:
            out.append(le(r, plus(plus(times(a, ub), times(b, la)), number(-la * ub))))
        if ua is not None and lb is not None:
            out.append(le(r, plus(plus(times(a, lb), times(b, ua)), number(-ua * lb))))
        if la is not None and ua is not None and lb is not None and ub is not None:
            corners = (la * lb, la * ub, ua * lb, ua * ub)
            out += [le(number(min(corners)), r), le(r, number(max(corners)))]
        return out

    def _compare(self, e, state):
        out = []
        for s, (a, b) in self.eval_all((e.left, e.right), state):
            res = self._f_compare(e.op, a, b, s) if isinstance(a, FVal) and isinstance(b, FVal) else self.compared(e.op, a, b)
            out.append((s, res))
        return out

    def compared(self, op, a, b):
        if _is_number(a) and _is_number(b):
            return COMPARE[op](a, b)
        if isinstance(a, FVal) and isinstance(b, FVal):
            return self._f_compare(op, a, b, None)
        if isinstance(a, Obj) and isinstance(b, Obj) and a.typ in TEXT and a.itself() is b.itself() and op in ("==", "!="):
            return TRUE if op == "==" else FALSE
        if _is_bool(a) and _is_bool(b) and op in ("==", "!="):
            same = either(both(a, b), both(negated(a), negated(b)))
            return same if op == "==" else negated(same)
        return self.some_bool()

    def _bool_op(self, e, state):
        return self.lazily(e.left, e.right, state, e.op == "and", lambda a, b: (both if e.op == "and" else either)(a, b))

    def _implies(self, e, state):
        return self.lazily(e.left, e.right, state, True, lambda a, b: either(negated(a), b))

    def lazily(self, left, right, state, when, join):
        """The right side runs only when the left one is `when`."""
        out = []
        for s, a in self.eval(left, state):
            runs, skips = a if when else negated(a), negated(a) if when else a
            inner = self._refine_add(s, runs)
            ways = [] if inner is None else self.eval(right, inner)
            if inner is not None and len(ways) == 1 and ways[0][0] is inner:
                out.append((s, join(a, ways[0][1])))
                continue
            out += ways
            other = self._refine_add(s, skips)
            if other is not None:
                out.append((other, join(FALSE if when else TRUE, FALSE)))
        return out

    def _cast(self, e, state):
        out, to = [], e.type
        for s, v in self.eval(e.expr, state):
            if to in INT_TYPES and _is_bool(v):
                r = self.unknown(to)
                s, v = s.add(either(both(v, eq(r, number(1))), both(negated(v), eq(r, number(0))))), r
            elif to in INT_TYPES and _is_number(v):
                lo, hi = int_range(to)
                fits = both(le(number(lo), v), le(v, number(hi)))
                if e.checked:
                    s = self.goes_on(s, fits)
                elif to != self.type_of(e.expr) and not self.proven(s, fits, wide=True):
                    r = self.unknown(to)
                    s, v = s.add(either(negated(fits), eq(r, v))), r
            elif to in FLOAT_TYPES and isinstance(v, FVal):
                v = fl.cast(self._narrow_f(v, s), to)
            elif to in FLOAT_TYPES and _is_number(v):
                lo, hi = self.limits(v)
                v = fl.from_int_range(lo, hi, to, next(self.numbers))
            else:
                if to in INT_TYPES:  # a float may be too large, or no number
                    self.may_stop(s)
                v = self.fresh(to)
            if s is not None:
                out.append((s, v))
        return out

    def _struct(self, e, state):
        typ = self.type_of(e)
        return [(s, Obj(typ, {f.name: v for f, v in zip(e.fields, values)})) for s, values in self.eval_all([f.value for f in e.fields], state)]

    def _tuple(self, e, state):
        return [(s, Obj(self.type_of(e), enumerate(values))) for s, values in self.eval_all(e.items, state)]

    def _part(self, e, state):
        key, out = e.name if isinstance(e, Field) else e.index, []
        for s, obj in self.eval(e.obj, state):
            if not isinstance(obj, Obj):
                v = self.fresh(self.type_of(e))
            elif key == "len" and obj.typ not in self.typed.structs:
                v = self.length(obj)
            else:
                v = obj.part(key, lambda: self.fresh(self.type_of(e)))
            out.append((s, v))
        return out

    def _index(self, e, state):
        if isinstance(e.index, RangeExpr):
            return [w for s, (obj, a, b) in self.eval_all((e.obj, e.index.start, e.index.end), state)
                    for w in self.cut_out(obj, a, plus(b, number(1)) if e.index.inclusive and _is_number(b) else b, self.type_of(e), s)]
        out = []
        for s, (obj, i) in self.eval_all((e.obj, e.index), state):
            v = self.fresh(self.type_of(e))
            if isinstance(obj, Obj) and _is_number(i) and (obj.typ in TEXT or list_elem(obj.typ)):
                s = self.goes_on(s, le(number(0), i), lt(i, self.length(obj)))
                if s and obj.typ not in TEXT:
                    s, v = self.looked_up(s, obj, i, v, self.type_of(e))
            else:  # the item of a map
                self.may_stop(s)
            if s is not None:
                out.append((s, v))
        return out

    def cut_out(self, obj, a, b, typ, state):
        """`v[a..b]`: it stops unless both ends are in the list, one behind the other; a text also between the bytes of a letter."""
        known = isinstance(obj, Obj) and _is_number(a) and _is_number(b)
        if known:
            state = self.goes_on(state, le(number(0), a), le(a, b), le(b, self.length(obj)))
        if state is None:
            return []
        if not known or typ in TEXT:
            self.may_stop(state)
        return [(state, Obj(typ, {"len": plus(b, a, -1)}) if known else self.fresh(typ))]

    def read_at(self, x, clause):
        """(a list, n) if `x` is list[i + n] and `clause` is `forall i in a..b: ...`"""
        if isinstance(x, Index) and isinstance(x.obj, Var):
            i, n = x.index, 0
            if isinstance(i, Binary) and i.op in "+-" and isinstance(i.right, Lit) and type(i.right.value) is int:
                i, n = i.left, i.right.value if i.op == "+" else -i.right.value
            if isinstance(i, Var) and self.tf.resolved.get(i.node_id) == clause.node_id:
                return x.obj, n
        return None

    def reads(self, clause):
        """What `read_at` says of everything in it, each once."""
        out = []
        for found in (self.read_at(x, clause) for x in walk(clause.body)):
            if found and found not in out:
                out.append(found)
        return out

    def _guard_of(self, end, state):
        """The path condition added on top of `state` to reach `end`."""
        raw = end.facts[len(state.facts):] if end.facts[:len(state.facts)] == state.facts else end.facts
        extra = [f for f in raw if f[0] != "wide"]
        return both(*extra) if extra else TRUE

    def _only_certain(self, ways, state):
        """The single value of `ways` only if evaluating it did not depend on an unproven branch condition."""
        if len(ways) != 1:
            return None
        guard = self._guard_of(ways[0][0], state)
        return ways[0][1] if guard == TRUE or self.proven(state, guard) else None

    def ordered(self, clause, state) -> list:
        """`forall i in 1..v.len: v[i - 1] <= v[i]` says more: every element is <= each one behind it."""
        body = clause.body
        reads = [self.read_at(x, clause) for x in (body.left, body.right)] if isinstance(body, Compare) and body.op in ("<", "<=", ">", ">=") else [None]
        if not (all(reads) and abs(reads[0][1] - reads[1][1]) == 1 and reads[0][0].name == reads[1][0].name
                and self.type_of(body.left) in INT_TYPES and self.type_of(body.right) == self.type_of(body.left)):
            return []
        (of, n), (_, m) = reads  # as they stand in the text: the left one first
        op = body.op if n < m else {"<": ">", "<=": ">=", ">": "<", ">=": "<="}[body.op]
        found = self.quietly(TupleLit(items=(of, clause.iterable.start, clause.iterable.end), span=clause.span, node_id=clause.node_id), state)
        out = []
        for end, value in found:
            obj, a, b = value.parts.values()
            if _is_number(a) and _is_number(b):
                out.append((self._guard_of(end, state), obj, op, plus(a, number(min(n, m))), plus(b, number(max(n, m) - (not clause.iterable.inclusive)))))
        return out

    def in_order(self, state, obj, i, value, others):
        """What the order of the whole list says about two of its elements."""
        for guard, about, op, first, last in self.orders:
            if state and self.tf is self.root and about.itself() is obj.itself() and state.age == 0 and (guard == TRUE or self.proven(state, guard)):
                guarded = () if guard == TRUE else (negated(guard),)
                for j, other in others:
                    outside = [*guarded, lt(i, first), lt(last, i), lt(j, first), lt(last, j)]
                    state = state and state.add(either(le(j, i), *outside, self.compared(op, value, other)), either(le(i, j), *outside, self.compared(op, other, value)))
        return state

    def seen(self, obj, age) -> dict:
        """{number: (the element with that number, how it compares with those read before)}"""
        return obj.part(("seen", age), dict)

    def looked_up(self, state, obj, i, value, typ):
        """(the state, the element `i`): the same one for the same number."""
        seen = self.seen(obj, state.age)
        if i in seen:  # maybe on another way through the function: what follows from the list alone is true here as well
            value, links = seen[i]
            state = state and state.add(*(x for x in links if x not in state.facts))
        else:
            if isinstance(value, FVal) and i == self.at and ("at", state.age) in obj.parts:
                value = obj.parts[("at", state.age)]
            others, before = [(j, other) for j, (other, _) in list(seen.items())[-LINKED:]], len(state.facts) if state else 0
            state = self.in_order(state, obj, i, value, others)
            for j, other in others:
                if state and _alike(value, other):
                    state = state.add(either(lt(i, j), lt(j, i), self.compared("==", value, other)))
            seen[i] = value, state.facts[before:] if state else ()
        state = state and self.is_element(state, obj, i, value, typ)
        if state is not None and isinstance(value, FVal):
            value = self._narrow_f(value, state)
        return state, value

    def is_element(self, state, obj, i, value, typ):
        """What follows from `value` being the element `i` of the list `obj`."""
        state = state and state.add(self.if_at(i, value, self.element(obj, typ, state.age)))
        state = self.in_order(state, obj, i, value, [(self.at, self.element(obj, typ, 0))])
        for guard, about, clause, more in self.spans:
            if state and self.tf is self.root and about.itself() is obj.itself() and state.age == 0 and (guard == TRUE or self.proven(state, guard)):
                known, self.spans = self.spans, []
                env, at = {**self.entry.env}, plus(i, number(more), -1)
                kept = self.contract
                self.contract = "trusted"
                try:
                    base = State(env, state.facts, 0, state.fbounds)
                    bounds = self.eval_all((clause.iterable.start, clause.iterable.end), base)
                    if (of := self._only_certain(bounds, base)) is not None:
                        s = bounds[0][0]
                        there = both(le(of[0], at), (le if clause.iterable.inclusive else lt)(at, of[1]))
                        res = self.for_all(clause, s, at, there)
                        if (true := self._only_certain(res, s)) is not None:
                            state = self._refine_add(State(state.env, res[0][0].facts, state.age, res[0][0].fbounds), true)
                finally:
                    self.spans, self.contract = known, kept
        for guard, about, clause in self.each:
            if state and self.tf is self.root and about.itself() is obj.itself() and state.age == 0 and (guard == TRUE or self.proven(state, guard)):
                known, self.each = self.each, []  # the clause may read elements itself
                then = State({**self.entry.env, clause.node_id: value}, state.facts, 0, state.fbounds)  # it was true when the function began
                ways = self.quietly(clause.body, then)
                self.each = known
                if (true := self._only_certain(ways, then)) is not None:
                    state = self._refine_add(State(state.env, ways[0][0].facts, state.age, ways[0][0].fbounds), true)
        return state

    def if_at(self, i, value, known):
        """If `i` is the number of the element that is spoken about, `value` is that element."""
        if _alike(value, known):
            return either(lt(i, self.at), lt(self.at, i), self.compared("==", value, known))
        return TRUE

    def _quantifier(self, e, state):
        out, ends = [], isinstance(e.iterable, RangeExpr) and (e.iterable.start, e.iterable.end)
        for s, of in self.eval_all(ends or (e.iterable,), state):
            if ends and all(map(_is_number, of)):
                value, there = self.at, both(le(of[0], self.at), (le if e.iterable.inclusive else lt)(self.at, of[1]))
            elif isinstance(of[0], Obj) and list_elem(of[0].typ):
                value = self.element(of[0], list_elem(of[0].typ), s.age)
                there = both(le(number(0), self.at), lt(self.at, self.length(of[0])))
            else:
                there = None
            if e.kind != "forall" or there is None:
                self.may_stop(s)
                out.append((s, self.some_bool()))
            else:
                out += self.for_all(e, s, value, there)
        return out

    def for_all(self, e, state, value, there):
        """What `e` says about one element, if that is `there`."""
        inner = state.add(there)
        if inner is None:
            return [(state, TRUE)]
        kept, self.at_one = self.at_one, True
        ways = self.eval(e.body, inner.put(e.node_id, value))
        self.at_one = kept
        if len(ways) != 1:
            return [(state, self.some_bool())]
        extra = [f for f in ways[0][0].facts[len(inner.facts):] if f[0] != "wide"]  # what a division in it says about its result
        return [(state.add(*(either(negated(there), f) for f in extra)) or state, either(negated(there), ways[0][1]))]

    def _old(self, e, state):
        return [(state.add(*s.facts[len(self.entry.facts):]) or state, v) for s, v in self.eval(e.expr, self.entry)]

    def _enum(self, e, state):
        made, args = self.tf.enum_inits.get(e.node_id), e.args
        out = []
        for s, values in self.eval_all(args, state):
            obj = Obj(self.type_of(e))
            order = [name for name, _ in self.typed.enums.get(obj.typ, ())]
            parts = {(made["variant"], i): v for i, v in enumerate(values)}
            if made["variant"] in order:
                parts["tag"] = number(order.index(made["variant"]))
            out.append((s, obj.having(parts)))
        return out

    def _if(self, e, state):
        out = []
        for s, test in self.eval(e.test, state):
            for inner, body, tail in zip(self.split(s, test), (e.then_stmts, e.else_stmts), (e.then_expr, e.else_expr)):
                for end in self.block(body, inner) if inner else ():
                    out += [(end, None)] if tail is None else self.eval(tail, end)
        return self.few(out)

    def _match(self, e, state):
        info, out = self.tf.match_info[e.node_id], []
        for s, value in self.eval(e.scrutinee, state):
            rest = [s]  # what no arm took so far
            for arm, ai in zip(e.arms, info["arms"]):
                fits, env = self.fitting(info, arm, ai, value)
                ways, rest = [self.split(s, fits) for s in rest], []
                for yes, no in ways:
                    rest += [no] if no else []
                    if yes is None:
                        continue
                    yes = State({**yes.env, **env}, yes.facts, yes.age, yes.fbounds)
                    for w, guard in [(yes, TRUE)] if arm.pattern.guard is None else self.eval(arm.pattern.guard, yes):
                        run, other = self.split(w, guard)
                        rest += [other] if other else []
                        if run is not None:
                            out += self.eval(arm.body, run) if arm.body_kind == "expr" else [(end, None) for end in self.block(arm.body, run)]
                self.few(rest)
        return self.few(out)

    def fitting(self, info, arm, ai, value):
        """(when does this arm fit the value?, what do the names in its pattern hold?)"""
        if info.get("mode") == "scalar":
            env = {} if ai["bind_id"] is None else {ai["bind_id"]: value}
            if ai["kind"] == "lit" and _is_bool(value):
                return value if ai["lit_value"] else negated(value), env
            if ai["kind"] not in ("lit", "range"):
                return TRUE, env
            lo, hi = (ai["lit_value"],) * 2 if ai["kind"] == "lit" else (ai["range_lo"], ai["range_hi"])
            return both(le(number(lo), value), le(value, number(hi))) if _is_number(value) and isinstance(lo, int) else self.some_bool(), env
        if not isinstance(value, Obj):
            raise GiveUp("a match on something unknown")
        if ai["wildcard"]:
            return TRUE, {}
        parts = dict(self.typed.enums[value.typ])[ai["variant"]]
        return self.is_variant(value, ai["variant"]), {
            bind.node_id: value.part((ai["variant"], i), lambda: self.fresh(part)) for i, (bind, part) in enumerate(zip(arm.pattern.bindings, parts))}

    def few(self, ways):
        if len(ways) > WAYS:
            raise GiveUp("too many ways")
        return ways

    # ---- calls ----
    def _call(self, e, state):
        tf = self.tf
        if e.node_id in tf.enum_inits:
            return self._enum(e, state)
        args = (e.obj, *e.args) if isinstance(e, MethodCall) else e.args
        bi = tf.builtin_calls.get(e.node_id)
        if bi is not None:
            return self.builtin(e, bi["kind"], args, state)
        name = _callee(tf.method_calls.get(e.node_id)) or tf.call_targets.get(e.node_id)
        callee = self.typed.functions.get(name)
        if callee is not None:
            return [w for s, values in self.eval_all(args, state) for w in self.user_call(e, name, callee, args, values, s)]
        out = []
        for s, values in self.eval_all(args, state):
            r = None
            if isinstance(e, MethodCall) and all(map(_is_number, values)):
                if e.name in ("min", "max") and len(values) == 2:
                    a, b = values if e.name == "min" else values[::-1]
                    r = self.unknown(self.type_of(e))
                    s = s.add(either(both(le(a, b), eq(r, values[0])), both(lt(b, a), eq(r, values[1]))))
                elif e.name == "abs":
                    r = self.unknown(self.type_of(e))
                    lowest = int_range(self.type_of(e))[0]
                    s = self.goes_on(s, le(number(lowest + (lowest < 0)), values[0]))
                    if s is None:
                        continue
                    s = s.add(either(both(le(number(0), values[0]), eq(r, values[0])), both(lt(values[0], number(0)), eq(r, times(values[0], -1)))))
            if isinstance(e, MethodCall) and values and isinstance(values[0], FVal):
                f0 = self._narrow_f(values[0], s)
                if e.name in ("is_nan", "is_finite", "is_inf") and len(values) == 1:
                    r = self._f_pred(e.name, f0, s)
                elif e.name in ("abs", "sqrt", "sin", "cos", "exp") and len(values) == 1:
                    on_gpu = any(a.name == "gpu" for a in self.root.ast.attributes) and e.name in ("sin", "cos", "exp")
                    r = fl.method(e.name, f0, opaque_id=next(self.numbers) if on_gpu else None)
                elif e.name in ("min", "max") and len(values) == 2 and isinstance(values[1], FVal):
                    r = fl.method(e.name, f0, self._narrow_f(values[1], s))
            if r is None:
                r = self.fresh(self.type_of(e))
                for a in args:
                    if isinstance(a, InOutArg):
                        s = self.changed(s, a.expr)
            out.append((s, r))
        return out

    def computed(self, name, callee, before):
        """What a function that a contract calls gives, as its body says it: [(what is true then, the result)]. None if it is not
        followed: it goes round in a loop or calls itself, so nobody here knows whether it comes to an end."""
        if callee.before:
            raise Bodiless(name)
        if name in self.inside or self.typed.functions[name].extern_calls or callee.ast.return_type in (None, "void") \
                or any(isinstance(n, (*NOT_FOLLOWED, ParallelForStmt, WhileStmt)) or getattr(n, "unsafe", False) for s in callee.ast.body for n in walk(s)):
            return None
        kept = self.tf, self.entry, self.exits, self.inside, self._in_computed
        self.tf, self.entry, self.exits, self.inside, self._in_computed = callee, before, [], (*self.inside, name), True
        try:
            self.block(callee.ast.body, before)
            return None if any(end.age != before.age for end, _, _ in self.exits) else [(end.facts, end.fbounds, value) for end, _, value in self.exits]
        except GiveUp:
            return None
        finally:
            self.tf, self.entry, self.exits, self.inside, self._in_computed = kept

    def helper(self, name, callee, before):
        """The same for a short function that promises nothing itself, called by one that runs: what is true if it comes back."""
        if callee.ast.ensures or any(p.mode == "inout" for p in callee.ast.params) or sum(1 for s in callee.ast.body for _ in walk(s)) > SHORT:
            return None
        self.helpers = True
        if not self.helped:
            return None
        kept, self.calls = self.calls, {}  # it answers for itself for what it calls
        try:
            ways = self.computed(name, callee, before)
        except GiveUp:
            return None
        finally:
            self.calls = kept
        return ways if ways is not None and len(ways) <= FEW else None

    def user_call(self, e, name, callee, args, values, state):
        self.prover.relied.setdefault(self.name, set()).add(name)
        params = callee.ast.params
        before = State({p.node_id: v for p, v in zip(params, values)}, state.facts, state.age, state.fbounds)
        kept = self.tf, self.entry
        self.tf = callee
        try:
            meets = True
            for i, clause in enumerate(callee.ast.requires):
                doubts = self.doubts(clause, before)
                meets = meets and not doubts
                self.met((e.node_id, i), (e.span.line, f"{callee.ast.name}: require {callee.requires[i]}", doubts))
        finally:
            self.tf, self.entry = kept
        if self.contract and name in self.prover.same_lists and len(self.inside) == 1 and all(isinstance(v, Obj) and list_elem(v.typ) in (*INT_TYPES, *FLOAT_TYPES) for v in values):
            return [(state, self.same_elements(*values, state))]
        if self.contract == "shown" and not meets:
            raise Stops(state.facts)
        ways = self.computed(name, callee, before) if self.contract else None
        if ways is not None:
            return [(State(state.env, facts, state.age, fb), value) for facts, fb, value in ways]
        ways = None if self.contract else self.helper(name, callee, before)
        if ways is not None:
            return [(State(state.env, facts, state.age, fb), value) for facts, fb, value in ways]
        self.may_stop(state)
        after = state
        for p, a in zip(params, args):
            if p.mode == "inout":
                after = self.changed(after, a)
        result = self.fresh(callee.ast.return_type) if callee.ast.return_type not in (None, "void") else None
        if meets and callee.ast.ensures and (self.prover.holds(name) or self.trust and name == self.name):
            env = dict(before.env)
            for p, a in zip(params, args):
                if p.mode == "inout":
                    decl, path, inside, _ = self.place(a)
                    if inside or decl not in after.env:
                        env[p.node_id] = self.fresh(callee.param_types.get(p.node_id, p.type))
                    else:
                        env[p.node_id] = self.read(after, decl, path)
            if result is not None:
                env[callee.result_decl_id] = result
            there = State(env, after.facts, after.age, after.fbounds)
            self.tf, self.entry = callee, before
            try:
                for clause in callee.ast.ensures:
                    there = there and self.trusting(clause, there)
            finally:
                self.tf, self.entry = kept
            if there is None:
                return [(after, result)] if self.contract else []
            after = State(after.env, there.facts, after.age, there.fbounds)
        return [(after, result)]

    def builtin(self, e, kind, args, state):
        if kind == "lib_panic":
            for s, _ in self.eval_all(args, state):
                self.may_stop(s)
            return []
        out, typ = [], self.type_of(e)
        for s, values in self.eval_all(args, state):
            first = values[0] if values else None
            if kind == "lib_try":
                out += self.passed_on(first, typ, s)
                continue
            if kind == "lib_unwrap_or" and isinstance(first, Obj) and len(values) == 2:
                good = "Some" if is_a(first.typ, "Option") else "Ok"
                yes, no = self.split(s, self.is_variant(first, good))
                out += [(yes, first.part((good, 0), lambda: self.fresh(typ)))] * (yes is not None) + [(no, values[1])] * (no is not None)
                continue
            if kind == "slice_view" and len(values) == 3:
                out += self.cut_out(*values, typ, s)
                continue
            r = None
            if kind == "array_of":
                r = Obj(typ, {("seen", s.age): {number(i): (v, ()) for i, v in enumerate(values)}})
                if not isinstance(first, Obj):
                    s = s.add(*(self.if_at(number(i), v, self.element(r, args_of(typ)[0], s.age)) for i, v in enumerate(values)))
            elif kind == "array_fill":
                r = Obj(typ, {("at", s.age): first})
            elif kind == "vec_new":
                r = Obj(typ, {"len": number(0)})
            elif kind == "lib_literal" and isinstance(e, Lit) and isinstance(e.value, str):
                r = Obj(typ, {"len": number(len(e.value.encode()))})
            elif isinstance(first, Obj):
                if kind in SAME and len(values) == 1:
                    r = first if first.typ == typ else Obj(typ, {}, first)
                elif kind == "lib_len":
                    r = self.length(first)
                elif kind in ("lib_opt_is_some", "lib_opt_is_none", "lib_res_is_ok", "lib_res_is_err"):
                    r = self.is_variant(first, kind.rpartition("_")[2].capitalize())
            if r is None:
                if kind not in NEVER_STOPS:
                    self.may_stop(s)
                if kind not in LOOKS and isinstance(e, MethodCall):
                    s = self.list_changed(s, e, kind, values)
                for a in e.args if hasattr(e, "args") else ():
                    if isinstance(a, InOutArg):
                        s = self.changed(s, a.expr)
                r = self.fresh(typ)
            if s is not None:
                out.append((s, r))
        return out

    def list_changed(self, state, e, kind, values):
        """`e.obj` after a method that changes it."""
        old, n = values[0], None
        decl, path, inside, loose = self.place(e.obj)
        if not isinstance(old, Obj) or not vec_elem(old.typ) or inside or loose or decl is None:
            return self.changed(state, e.obj)
        size, facts, parts = self.length(old), [], {}
        if kind == "vec_push":
            n = plus(size, number(1))
            typ = vec_elem(old.typ)
            now, was = self.fresh(typ), self.element(old, typ, state.age)
            parts["at", state.age] = now
            parts["seen", state.age] = {**self.seen(old, state.age), size: (values[1], ())}
            if _alike(now, was):
                facts = [self.if_at(size, now, values[1]), either(eq(self.at, size), self.compared("==", now, was))]
        elif kind == "vec_clear":
            n = number(0)
        elif kind == "vec_resize" and len(values) > 1 and _is_number(values[1]):
            n = values[1]
        elif kind in REORDER:
            n = size
        elif kind in SHORTER:
            n = self.unknown("usize")
            facts = [le(n, size), le(size, plus(n, number(1)))]
        elif kind == "vec_extend_from_slice" and len(values) == 2 and isinstance(values[1], Obj):
            n = plus(size, self.length(values[1]))
        new = Obj(old.typ, parts if n is None else {**parts, "len": n})
        state = self.write(state, decl, path, new)
        return state.add(*facts)

    def passed_on(self, value, typ, state):
        """`value?`: the good part goes on, and the rest is what the function returns."""
        if not isinstance(value, Obj):
            raise GiveUp("'?' on something unknown")
        option = is_a(value.typ, "Option")
        good, bad = ("Some", "None") if option else ("Ok", "Err")
        yes, no = self.split(state, self.is_variant(value, good))
        if no is not None:
            gives = self.tf.ast.return_type
            out = Obj(gives)
            order = [name for name, _ in self.typed.enums.get(gives, ())]
            parts = {"tag": number(order.index(bad))} if bad in order else {}
            self.exits.append((no, "return", out.having(parts)))
        return [] if yes is None else [(yes, value.part((good, 0), lambda: self.fresh(typ)))]

    # ---- statements: the states at the end; what leaves earlier goes to `exits` ----
    def block(self, stmts, state):
        states = [state]
        for s in stmts:
            states = self.few([end for st in states for end in self.stmt(s, st)])
            if len(states) > TOGETHER:
                states = [x for x in [self.merged(states)] if x]
        return states

    def stmt(self, s, state):
        self.fuel.burn()
        if isinstance(s, LetStmt):
            return [st.put(s.node_id, v) for st, v in self.eval(s.value, state)]
        if isinstance(s, ExprStmt):
            return [st for st, _ in self.eval(s.expr, state)]
        if isinstance(s, (AssignStmt, CompoundAssignStmt)):
            return self.assign(s, state)
        if isinstance(s, ReturnStmt):
            self.exits += [(state, "return", None)] if s.value is None else [(st, "return", v) for st, v in self.eval(s.value, state)]
            return []
        if isinstance(s, (BreakStmt, ContinueStmt)):
            self.exits.append((state, "break" if isinstance(s, BreakStmt) else "continue", s.label))
            return []
        if isinstance(s, IfStmt):
            ginfo = self.tf.parallel_info.get(s.node_id)
            if ginfo and ginfo.get("kind") == "gathered":
                if (res := self.pointwise_reduce_gathered(ginfo, state)) is not None:
                    return res
                raise GiveUp("ParallelForStmt")
            return [end for st, test in self.eval(s.test, state)
                    for inner, body in zip(self.split(st, test), (s.then_body, s.else_body or ())) if inner is not None
                    for end in self.block(body, inner)]
        if isinstance(s, TupleLetStmt):
            info, out = self.tf.tuple_lets[s.node_id], []
            if info["kind"] != "tuple_unpack":
                raise GiveUp("views of one list")
            for st, v in self.eval(s.value, state):
                for i, (decl, _, typ) in enumerate(info["decls"]):
                    if decl is not None:
                        st = st.put(decl, v.part(i, lambda: self.fresh(typ)) if isinstance(v, Obj) else self.fresh(typ))
                out.append(st)
            return out
        if isinstance(s, ParallelForStmt):
            for handler in (self.pointwise_map, self.pointwise_map_strided, self.pointwise_map_2d, self.pointwise_reduce):
                if (res := handler(s, state)) is not None:
                    return res
            raise GiveUp("ParallelForStmt")
        if isinstance(s, (WhileStmt, ForStmt)):
            if isinstance(s, ForStmt):
                if self._in_computed or any(self.of_each(n) for c in self.tf.ast.ensures for n in walk(c)):
                    for handler in (self.pointwise_map, self.pointwise_map_strided, self.pointwise_map_2d):
                        if (res := handler(s, state)) is not None:
                            return res
                if self._in_computed or any(isinstance(n, Call) and self.tf.call_targets.get(n.node_id) in self.typed.functions
                                            for c in self.tf.ast.ensures for n in walk(c)):
                    if (res := self.pointwise_reduce(s, state)) is not None:
                        return res
            if self._in_computed:
                raise GiveUp(type(s).__name__)
            return self.loop(s, state)
        raise GiveUp(type(s).__name__)

    def _bind_pw_elem(self, st: State, clean_env: dict, dst_decl: int, dst_obj: Obj, new_dst: Obj, elem: str, val) -> State | None:
        if isinstance(val, FVal):
            dst_here = Obj(dst_obj.typ, {"len": self.length(dst_obj), ("at", st.age): self._narrow_f(val, st)})
            return State({**clean_env, dst_decl: dst_here}, st.facts, st.age, st.fbounds)
        return State(clean_env, st.facts, st.age, st.fbounds).add(self.compared("==", self.element(new_dst, elem, st.age), val))
    def _always_writes_at(self, stmts, dst_decl: int, loop_decl: int) -> bool:
        """Every path through `stmts` assigns `dst[loop_var] = ...`."""
        for s in reversed(stmts or ()):
            if isinstance(s, AssignStmt) and isinstance(s.target, Index) and isinstance(s.target.obj, Var) and isinstance(s.target.index, Var):
                if self.tf.resolved.get(s.target.obj.node_id) == dst_decl and self.tf.resolved.get(s.target.index.node_id) == loop_decl:
                    return True
            if isinstance(s, IfStmt) and s.else_body:
                if self._always_writes_at(s.then_body, dst_decl, loop_decl) and self._always_writes_at(s.else_body, dst_decl, loop_decl):
                    return True
        return False

    def pointwise_map(self, s, state):
        """Summarize a pure `for i in 0..n` / `parallel for i in 0..n` loop that fills every `dst[i]` independently."""
        if self.at_one or not isinstance(s.iterable, RangeExpr) or s.iterable.inclusive:
            return None
        if isinstance(s, ForStmt) and (s.inout or s.second or s.pair or s.mutable):
            return None
        if isinstance(s, ParallelForStmt):
            pinfo = self.tf.parallel_info.get(s.node_id, {})
            if pinfo.get("gathers") or pinfo.get("together") or pinfo.get("mutexes"):
                return None
        body_nodes = [n for st in s.body for n in walk(st)]
        if any(isinstance(n, (ForStmt, ParallelForStmt, WhileStmt, BreakStmt, ContinueStmt, ReturnStmt,
                              LockStmt, DeferStmt, UnsafeStmt, ClosureExpr, ParallelScopeStmt, InOutArg))
               or (isinstance(n, Match) and n.inout)
               or getattr(n, "unsafe", False) or n.node_id in self.tf.extern_calls for n in body_nodes):
            return None
        locals_in = {s.node_id}
        for n in body_nodes:
            if isinstance(n, LetStmt):
                locals_in.add(n.node_id)
            elif isinstance(n, TupleLetStmt):
                tl = self.tf.tuple_lets.get(n.node_id, {})
                locals_in.update(d for d, _, _ in tl.get("decls", ()) if d is not None)
        dst_decl = None
        write_obj_ids: set[int] = set()
        for n in body_nodes:
            if isinstance(n, MethodCall) and (
                    self.tf.builtin_calls.get(n.node_id, {}).get("kind") in (SHORTER | REORDER | {"vec_push", "vec_clear", "vec_resize", "vec_extend_from_slice"})
                    or n.receiver_inout or self.tf.method_calls.get(n.node_id, {}).get("self_mode") == "inout"):
                return None
            if isinstance(n, CompoundAssignStmt):
                d, _, _, _ = self.place(n.target)
                if d not in locals_in:
                    return None
            elif isinstance(n, AssignStmt):
                if isinstance(n.target, Var) and self.tf.resolved.get(n.target.node_id) in locals_in:
                    continue
                if isinstance(n.target, Index) and isinstance(n.target.obj, Var) and isinstance(n.target.index, Var):
                    d = self.tf.resolved.get(n.target.obj.node_id)
                    idx_d = self.tf.resolved.get(n.target.index.node_id)
                    if d is not None and d not in locals_in and idx_d == s.node_id:
                        if dst_decl is None:
                            dst_decl = d
                        elif dst_decl != d:
                            return None
                        write_obj_ids.add(n.target.obj.node_id)
                        continue
                return None
        if dst_decl is None or not self._always_writes_at(s.body, dst_decl, s.node_id):
            return None
        if any(isinstance(n, Var) and self.tf.resolved.get(n.node_id) == dst_decl and n.node_id not in write_obj_ids for n in body_nodes):
            return None
        dst_obj = state.env.get(dst_decl)
        elem = list_elem(dst_obj.typ) if isinstance(dst_obj, Obj) else None
        if not elem or slice_elem(dst_obj.typ) is not None or elem not in (*INT_TYPES, *FLOAT_TYPES, "bool"):
            return None
        ends = self.eval_all((s.iterable.start, s.iterable.end), state)
        if (ab := self._only_certain(ends, state)) is None:
            return None
        a, b = ab
        if a != number(0) or not _is_number(b) or not self.proven(state, eq(b, self.length(dst_obj))):
            return None
        new_dst = Obj(dst_obj.typ)
        base = ends[0][0].add(eq(self.length(new_dst), self.length(dst_obj)))
        if base is None:
            return []
        inside, outside = self.split(base, both(le(number(0), self.at), lt(self.at, b)))
        out: list[State] = []
        if outside is not None:
            out.append(outside.put(dst_decl, new_dst))
        if inside is not None:
            pw_key = ("_pw", s.node_id)
            kept_pw, kept_calls = self._pw_target, dict(self.calls)
            self._pw_target = ("1d", dst_decl, s.node_id, pw_key)
            try:
                ran = self.block(s.body, inside.put(s.node_id, self.at).put(dst_decl, new_dst))
            finally:
                self._pw_target = kept_pw
            if any(pw_key not in st.env for st in ran):
                self.calls = kept_calls
                return None
            for st in ran:
                val = st.env[pw_key]
                clean_env = {k: v for k, v in st.env.items() if k not in (pw_key, s.node_id)}
                bound = self._bind_pw_elem(st, clean_env, dst_decl, dst_obj, new_dst, elem, val)
                if bound is not None:
                    out.append(bound)
        return self.few(out)

    def _affine_index(self, expr, loop_decl: int) -> tuple[int, int] | None:
        """(stride, offset) when `expr` is `stride * i + offset` with integer constants, 1 <= stride <= 4, 0 <= offset < stride."""
        def lin(e):
            if isinstance(e, Cast) and e.type in ("i64", "usize"):
                return lin(e.expr)
            if isinstance(e, Var) and self.tf.resolved.get(e.node_id) == loop_decl:
                return 1, 0
            if isinstance(e, Lit) and type(e.value) is int:
                return 0, e.value
            if isinstance(e, Binary) and e.op in ("+", "-", "*"):
                l, r = lin(e.left), lin(e.right)
                if l is None or r is None:
                    return None
                if e.op == "+":
                    return l[0] + r[0], l[1] + r[1]
                if e.op == "-":
                    return l[0] - r[0], l[1] - r[1]
                if l[0] == 0:
                    return l[1] * r[0], l[1] * r[1]
                if r[0] == 0:
                    return r[1] * l[0], r[1] * l[1]
            return None
        got = lin(expr)
        return got if got is not None and 2 <= got[0] <= 4 and 0 <= got[1] < got[0] else None

    def pointwise_map_strided(self, s, state):
        """Summarize a pure `0..b` loop that writes all `K` interleaved lanes `dst[K * i + r]` (`K in 2..4`, `dst.len == K * b`)."""
        if (pure := self._pure_loop_locals(s)) is None:
            return None
        if isinstance(s, ParallelForStmt) and self.tf.parallel_info.get(s.node_id, {}).get("gathers"):
            return None
        body_nodes, locals_in = pure
        dst_decl, stride = None, None
        write_obj_ids: set[int] = set()
        offsets_seen: set[int] = set()
        for n in body_nodes:
            if isinstance(n, MethodCall) and (
                    self.tf.builtin_calls.get(n.node_id, {}).get("kind") in (SHORTER | REORDER | {"vec_push", "vec_clear", "vec_resize", "vec_extend_from_slice"})
                    or n.receiver_inout or self.tf.method_calls.get(n.node_id, {}).get("self_mode") == "inout"):
                return None
            if isinstance(n, CompoundAssignStmt):
                d, _, _, _ = self.place(n.target)
                if d not in locals_in:
                    return None
            elif isinstance(n, AssignStmt):
                if isinstance(n.target, Var) and self.tf.resolved.get(n.target.node_id) in locals_in:
                    continue
                if isinstance(n.target, Index) and isinstance(n.target.obj, Var):
                    d = self.tf.resolved.get(n.target.obj.node_id)
                    aff = self._affine_index(n.target.index, s.node_id)
                    if d is not None and d not in locals_in and aff is not None:
                        k, r = aff
                        if dst_decl is None:
                            dst_decl, stride = d, k
                        elif dst_decl != d or stride != k:
                            return None
                        offsets_seen.add(r)
                        write_obj_ids.add(n.target.obj.node_id)
                        continue
                return None
        if dst_decl is None or stride is None or offsets_seen != set(range(stride)):
            return None
        if any(isinstance(n, Var) and self.tf.resolved.get(n.node_id) == dst_decl and n.node_id not in write_obj_ids for n in body_nodes):
            return None
        dst_obj = state.env.get(dst_decl)
        elem = list_elem(dst_obj.typ) if isinstance(dst_obj, Obj) else None
        if not elem or slice_elem(dst_obj.typ) is not None or elem not in (*INT_TYPES, *FLOAT_TYPES, "bool"):
            return None
        ends = self.eval_all((s.iterable.start, s.iterable.end), state)
        if (ab := self._only_certain(ends, state)) is None:
            return None
        a, b = ab
        if a != number(0) or not _is_number(b) or not self.proven(state, eq(times(b, stride), self.length(dst_obj))):
            return None
        new_dst = Obj(dst_obj.typ)
        base = ends[0][0].add(eq(self.length(new_dst), self.length(dst_obj)))
        if base is None:
            return []
        inside, outside = self.split(base, both(le(number(0), self.at), lt(self.at, self.length(new_dst))))
        out: list[State] = []
        if outside is not None:
            out.append(outside.put(dst_decl, new_dst))
        if inside is not None:
            q = self.the("/", self.at, number(stride), "usize")
            pw_prefix = ("_pws", s.node_id)
            kept_pw, kept_calls = self._pw_target, dict(self.calls)
            self._pw_target = ("strided", dst_decl, s.node_id, stride, pw_prefix)
            try:
                for r in range(stride):
                    lane = inside.add(eq(self.at, plus(times(q, stride), number(r))), le(number(0), q), lt(q, b))
                    if lane is None or not self.possible(lane):
                        continue
                    ran = self.block(s.body, lane.put(s.node_id, q).put(dst_decl, new_dst))
                    target_key = (pw_prefix, r)
                    if any(target_key not in st.env for st in ran):
                        self.calls = kept_calls
                        return None
                    for st in ran:
                        val = st.env[target_key]
                        clean_env = {k: v for k, v in st.env.items() if not (isinstance(k, tuple) and len(k) == 2 and k[0] == pw_prefix) and k != s.node_id}
                        bound = self._bind_pw_elem(st, clean_env, dst_decl, dst_obj, new_dst, elem, val)
                        if bound is not None:
                            out.append(bound)
            finally:
                self._pw_target = kept_pw
        return self.few(out)

    def _same_cols(self, e, cols_expr, locals_in: set[int]) -> bool:
        if isinstance(e, Cast) and e.type in ("i64", "usize"):
            e = e.expr
        if isinstance(cols_expr, Cast) and cols_expr.type in ("i64", "usize"):
            cols_expr = cols_expr.expr
        if isinstance(e, Lit) and isinstance(cols_expr, Lit):
            return type(e.value) is int and e.value == cols_expr.value
        if isinstance(e, Var) and isinstance(cols_expr, Var):
            d = self.tf.resolved.get(e.node_id)
            return d is not None and d not in locals_in and d == self.tf.resolved.get(cols_expr.node_id)
        return False

    def _is_row_major_idx(self, expr, i_decl: int, j_decl: int, cols_expr, locals_in: set[int]) -> bool:
        if isinstance(expr, Cast) and expr.type in ("i64", "usize"):
            expr = expr.expr
        if not (isinstance(expr, Binary) and expr.op == "+"):
            return False
        for mul, j_side in ((expr.left, expr.right), (expr.right, expr.left)):
            if isinstance(mul, Cast) and mul.type in ("i64", "usize"):
                mul = mul.expr
            if isinstance(j_side, Cast) and j_side.type in ("i64", "usize"):
                j_side = j_side.expr
            if not (isinstance(mul, Binary) and mul.op == "*" and isinstance(j_side, Var) and self.tf.resolved.get(j_side.node_id) == j_decl):
                continue
            for a, b in ((mul.left, mul.right), (mul.right, mul.left)):
                if isinstance(a, Cast) and a.type in ("i64", "usize"):
                    a = a.expr
                if isinstance(a, Var) and self.tf.resolved.get(a.node_id) == i_decl and self._same_cols(b, cols_expr, locals_in):
                    return True
        return False

    def pointwise_map_2d(self, s, state):
        """Summarize a pure 2D row-major loop `for i in 0..rows { for j in 0..cols { dst[i * cols + j] = ... } }`."""
        if self.at_one or not isinstance(s.iterable, RangeExpr) or s.iterable.inclusive or len(s.body) != 1:
            return None
        if isinstance(s, ForStmt) and (s.inout or s.second or s.pair or s.mutable):
            return None
        if isinstance(s, ParallelForStmt):
            pinfo = self.tf.parallel_info.get(s.node_id, {})
            if pinfo.get("gathers") or pinfo.get("together") or pinfo.get("mutexes"):
                return None
        inner = s.body[0]
        if not isinstance(inner, ForStmt) or (pure := self._pure_loop_locals(inner)) is None:
            return None
        body_nodes, locals_in = pure
        locals_in = locals_in | {s.node_id}
        cols_expr = inner.iterable.end
        dst_decl = None
        write_obj_ids: set[int] = set()
        for n in body_nodes:
            if isinstance(n, MethodCall) and (
                    self.tf.builtin_calls.get(n.node_id, {}).get("kind") in (SHORTER | REORDER | {"vec_push", "vec_clear", "vec_resize", "vec_extend_from_slice"})
                    or n.receiver_inout or self.tf.method_calls.get(n.node_id, {}).get("self_mode") == "inout"):
                return None
            if isinstance(n, CompoundAssignStmt):
                d, _, _, _ = self.place(n.target)
                if d not in locals_in:
                    return None
            elif isinstance(n, AssignStmt):
                if isinstance(n.target, Var) and self.tf.resolved.get(n.target.node_id) in locals_in:
                    continue
                if isinstance(n.target, Index) and isinstance(n.target.obj, Var):
                    d = self.tf.resolved.get(n.target.obj.node_id)
                    if d is not None and d not in locals_in and self._is_row_major_idx(n.target.index, s.node_id, inner.node_id, cols_expr, locals_in):
                        if dst_decl is None:
                            dst_decl = d
                        elif dst_decl != d:
                            return None
                        write_obj_ids.add(n.target.obj.node_id)
                        continue
                return None
        if dst_decl is None:
            return None
        if any(isinstance(n, Var) and self.tf.resolved.get(n.node_id) == dst_decl and n.node_id not in write_obj_ids for n in body_nodes):
            return None
        dst_obj = state.env.get(dst_decl)
        elem = list_elem(dst_obj.typ) if isinstance(dst_obj, Obj) else None
        if not elem or slice_elem(dst_obj.typ) is not None or elem not in (*INT_TYPES, *FLOAT_TYPES, "bool"):
            return None
        ends = self.eval_all((s.iterable.start, s.iterable.end, inner.iterable.start, inner.iterable.end), state)
        if (quad := self._only_certain(ends, state)) is None:
            return None
        a1, rows, a2, cols = quad
        if a1 != number(0) or a2 != number(0) or not _is_number(rows) or not _is_number(cols):
            return None
        idx_typ = self.type_of(inner.iterable.end)
        if idx_typ not in INT_TYPES:
            idx_typ = "usize"
        if not cols[0]:
            if cols[1] <= 0:
                return None
            prod = times(rows, cols[1])
        elif not rows[0]:
            if rows[1] <= 0:
                return None
            prod = times(cols, rows[1])
        else:
            pair = sorted((rows, cols))
            prod = next((v for (op_k, x_k, y_k, _), v in self.known.items() if op_k == "*" and [x_k, y_k] == pair), None)
            if prod is None:
                prod = self.the("*", *pair, idx_typ)
        base = ends[0][0]
        if not self.proven(base, eq(self.length(dst_obj), prod)):
            return None
        new_dst = Obj(dst_obj.typ)
        base = base.add(eq(self.length(new_dst), self.length(dst_obj)))
        if base is None:
            return []
        inside, outside = self.split(base, both(le(number(0), self.at), lt(self.at, self.length(new_dst))))
        out: list[State] = []
        if outside is not None:
            out.append(outside.put(dst_decl, new_dst))
        if inside is not None:
            if not cols[0]:
                c_val = cols[1]
                qi = self.the("/", self.at, number(c_val), idx_typ)
                rj = plus(self.at, times(qi, c_val), -1)
                seed = inside.add(le(number(0), qi), lt(qi, rows), le(number(0), rj), lt(rj, number(c_val)))
            else:
                if not self.proven(inside, both(lt(number(0), rows), lt(number(0), cols))):
                    return None
                qi = self.the("/", self.at, cols, idx_typ)
                rj = self.the("%", self.at, cols, idx_typ)
                qi_cols = self.the("*", *sorted((qi, cols)), idx_typ)
                seed = inside.add(le(number(0), qi), lt(qi, rows), le(number(0), rj), lt(rj, cols), eq(plus(qi_cols, rj), self.at))
            if seed is not None:
                pw_key = ("_pw2d", s.node_id)
                kept_pw, kept_calls = self._pw_target, dict(self.calls)
                self._pw_target = ("2d", dst_decl, s.node_id, inner.node_id, cols_expr, locals_in, pw_key)
                try:
                    ran = self.block(inner.body, seed.put(s.node_id, qi).put(inner.node_id, rj).put(dst_decl, new_dst))
                finally:
                    self._pw_target = kept_pw
                if any(pw_key not in st.env for st in ran):
                    self.calls = kept_calls
                    return None
                for st in ran:
                    val = st.env[pw_key]
                    clean_env = {k: v for k, v in st.env.items() if k not in (pw_key, s.node_id, inner.node_id)}
                    bound = self._bind_pw_elem(st, clean_env, dst_decl, dst_obj, new_dst, elem, val)
                    if bound is not None:
                        out.append(bound)
        return self.few(out)

    def _pure_loop_locals(self, s):
        """None if `s` is not a pure 0..n loop body without control-flow/external side effects, else (body_nodes, locals_in)."""
        if self.at_one or not isinstance(s.iterable, RangeExpr) or s.iterable.inclusive:
            return None
        if isinstance(s, ForStmt) and (s.inout or s.second or s.pair or s.mutable):
            return None
        if isinstance(s, ParallelForStmt):
            pinfo = self.tf.parallel_info.get(s.node_id, {})
            if pinfo.get("together") or pinfo.get("mutexes"):
                return None
        body_nodes = [n for st in s.body for n in walk(st)]
        if any(isinstance(n, (ForStmt, ParallelForStmt, WhileStmt, BreakStmt, ContinueStmt, ReturnStmt,
                              LockStmt, DeferStmt, UnsafeStmt, ClosureExpr, ParallelScopeStmt, InOutArg))
               or (isinstance(n, Match) and n.inout)
               or getattr(n, "unsafe", False) or n.node_id in self.tf.extern_calls for n in body_nodes):
            return None
        locals_in = {s.node_id}
        for n in body_nodes:
            if isinstance(n, LetStmt):
                locals_in.add(n.node_id)
            elif isinstance(n, TupleLetStmt):
                tl = self.tf.tuple_lets.get(n.node_id, {})
                locals_in.update(d for d, _, _ in tl.get("decls", ()) if d is not None)
        return body_nodes, locals_in

    def _reduce_safe(self, base, op: str, typ: str, init, b, ran, red_key) -> bool:
        """True if accumulating `op` over `0..b` can never overflow `typ` (regardless of evaluation order)."""
        if op in ("max", "min"):
            return True
        lo_t, hi_t = int_range(typ)
        if all(self.proven(st, both(le(number(0), st.env[red_key]), le(st.env[red_key], number(1)))) for st in ran):
            if self.proven(base, both(le(number(0), init), le(plus(init, b), number(hi_t))), wide=True):
                return True
        for m in (1, 255, 1_000, 10_000, 1_000_000, 1 << 30):
            if all(self.proven(st, both(le(number(-m), st.env[red_key]), le(st.env[red_key], number(m)))) for st in ran):
                if self.proven(base, both(le(number(lo_t), plus(init, times(b, -m))), le(plus(init, times(b, m)), number(hi_t))), wide=True):
                    return True
                break
        return False

    def _run_reduce_float(self, body, start_expr, end_expr, loop_decl: int, acc_decl: int, target_decl: int, op: str, red_id: int, state):
        """Soundness-checked IEEE 754 float reduction summarizer:
        - `max`/`min` with finite `init`: exact equivalence across sequential and parallel orders.
        - `+` with finite `init`, bounded `0..b <= n_max`, and finite `|v_i| <= m_elem`:
          Higham (2002, Thm 4.2) certified difference bound `|par_sum - seq_sum| <= eps`."""
        init = self._narrow_f(state.env.get(acc_decl), state)
        typ = self.tf.decl_types.get(acc_decl, "")
        if not isinstance(init, FVal) or typ not in FLOAT_TYPES or not init.is_finite:
            return None
        ends = self.eval_all((start_expr, end_expr), state)
        if (ab := self._only_certain(ends, state)) is None:
            return None
        a, b = ab
        if a != number(0) or not _is_number(b):
            return None
        base = ends[0][0]
        inside, _outside = self.split(base, both(le(number(0), self.at), lt(self.at, b)))
        red_key, hit_key = ("_rv", red_id), ("_rh", red_id)
        if self.contract and self._active_reds:
            for r1 in self._active_reds:
                if r1[0] != "float":
                    continue
                _, res1, op1, typ1, init1, b1, age1, ran1, n_max1, m_init1, m_elem1 = r1
                if op1 != op or typ1 != typ or base.age != age1:
                    continue
                if fl.compare("==", init1, init) is not True or not self.proven(base, eq(b1, b)):
                    continue
                if inside is not None and not ran1:
                    continue
                ok = True
                if inside is not None:
                    kept_red = self._red_target
                    self._red_target = (target_decl, op, typ, red_key, hit_key)
                    try:
                        for f1, fb1, val1, hit1 in ran1:
                            merged_fb = {**(base.fbounds or {}), **(fb1 or {})} or None
                            start2 = State(base.env, base.facts, base.age, merged_fb).add(*f1)
                            if start2 is None:
                                continue
                            seed2 = start2.put(loop_decl, self.at).put(red_key, None).put(hit_key, FALSE)
                            ran2 = self.block(body, seed2)
                            if not ran2 and self.possible(start2):
                                ok = False
                                break
                            for st2 in ran2:
                                h2 = st2.env[hit_key]
                                if h2 == "multi" or not self.proven(st2, self.compared("==", hit1, h2)):
                                    ok = False
                                    break
                                if hit1 != FALSE:
                                    v2 = st2.env.get(red_key)
                                    if not isinstance(v2, FVal) or not isinstance(val1, FVal):
                                        ok = False
                                        break
                                    v2 = self._narrow_f(v2, st2)
                                    if op == "+":
                                        if not (val1.is_finite and v2.is_finite and (val1.expr == v2.expr or fl.compare("==", val1, v2) is True)):
                                            ok = False
                                            break
                                    else:
                                        if not (val1.expr == v2.expr or (not val1.may_nan and not v2.may_nan and fl.compare("==", val1, v2) is True)):
                                            ok = False
                                            break
                            if not ok:
                                break
                    finally:
                        self._red_target = kept_red
                if ok:
                    if op in ("max", "min"):
                        # Value-equal (`-0.0 == +0.0`), but distinct `expr` so signed-zero bit operations
                        # like `1.0 / par_max == 1.0 / seq_max` are never falsely proven equal.
                        res2 = FVal(typ, ("atom", next(self.numbers)), res1.lo, res1.hi, False)
                        self.f_diff[(res1.expr, res2.expr)] = 0.0
                        self.f_diff[(res2.expr, res1.expr)] = 0.0
                        return [base.put(acc_decl, res2)]
                    cert = fl.sum_error_bound(typ, n_max1, m_init1, m_elem1)
                    if cert is not None:
                        eps, val_bound = cert
                        res2 = FVal(typ, ("atom", next(self.numbers)), -val_bound, val_bound, False)
                        self.f_diff[(res1.expr, res2.expr)] = eps
                        self.f_diff[(res2.expr, res1.expr)] = eps
                        return [base.put(acc_decl, res2)]
            return None
        ran: list[State] = []
        if inside is not None:
            kept_red, kept_calls = self._red_target, dict(self.calls)
            self._red_target = (target_decl, op, typ, red_key, hit_key)
            seed = inside.put(loop_decl, self.at).put(red_key, None).put(hit_key, FALSE)
            try:
                ran = self.block(body, seed)
            finally:
                self._red_target = kept_red
            if any(st.env.get(hit_key) == "multi" for st in ran):
                self.calls = kept_calls
                return None
        if inside is not None and not ran:
            base = base.add(le(b, number(0)))
            if base is None:
                return []
        base_len = len(base.facts)
        ran_specs = tuple((
            tuple(f for f in st.facts[base_len:] if f[0] != "wide"),
            st.fbounds,
            self._narrow_f(st.env[red_key], st) if isinstance(st.env.get(red_key), FVal) else None,
            st.env[hit_key],
        ) for st in ran)
        m_init = max(abs(init.lo), abs(init.hi))
        n_max = -1
        m_elem = 0.0
        if op == "+":
            _, n_max_opt = self._sum_bounds(b, base)
            if n_max_opt is None or n_max_opt < 0:
                return None
            n_max = n_max_opt
            for _, _, v, h in ran_specs:
                if h != FALSE:
                    if not isinstance(v, FVal) or not v.is_finite:
                        return None
                    m_elem = max(m_elem, abs(v.lo), abs(v.hi))
            cert = fl.sum_error_bound(typ, n_max, m_init, m_elem)
            if cert is None:
                return None
            _, val_bound = cert
            res = FVal(typ, ("atom", next(self.numbers)), -val_bound, val_bound, False)
        else:
            vals = [init] + [v for _, _, v, h in ran_specs if h != FALSE and isinstance(v, FVal) and not v.must_nan]
            lo_r = init.lo if op == "max" else min(v.lo for v in vals)
            hi_r = init.hi if op == "min" else max(v.hi for v in vals)
            res = FVal(typ, ("atom", next(self.numbers)), lo_r, hi_r, False)
        after = base.put(acc_decl, res)
        after = after.put(("_red", red_id), ("float", res, op, typ, init, b, base.age, ran_specs, n_max, m_init, m_elem))
        return [after]

    def _run_reduce(self, body, start_expr, end_expr, loop_decl: int, acc_decl: int, target_decl: int, op: str, red_id: int, state):
        """Core soundness-checked reduction summarizer shared by `for` and lowered `parallel for` reductions."""
        init = state.env.get(acc_decl)
        typ = self.tf.decl_types.get(acc_decl, "")
        if isinstance(init, FVal) and typ in FLOAT_TYPES:
            return self._run_reduce_float(body, start_expr, end_expr, loop_decl, acc_decl, target_decl, op, red_id, state)
        if not _is_number(init) or typ not in INT_TYPES:
            return None
        ends = self.eval_all((start_expr, end_expr), state)
        if (ab := self._only_certain(ends, state)) is None:
            return None
        a, b = ab
        if a != number(0) or not _is_number(b):
            return None
        base = ends[0][0]
        inside, _outside = self.split(base, both(le(number(0), self.at), lt(self.at, b)))
        red_key, hit_key = ("_rv", red_id), ("_rh", red_id)
        ran: list[State] = []
        if inside is not None:
            kept_red, kept_calls = self._red_target, dict(self.calls)
            self._red_target = (target_decl, op, typ, red_key, hit_key)
            seed = inside.put(loop_decl, self.at).put(red_key, number(0) if op == "+" else None).put(hit_key, TRUE if op == "+" else FALSE)
            try:
                ran = self.block(body, seed)
            finally:
                self._red_target = kept_red
            if any(st.env.get(hit_key) == "multi" for st in ran):
                self.calls = kept_calls
                return None
            if op == "+" and not self._reduce_safe(base, op, typ, init, b, ran, red_key):
                self.calls = kept_calls
                return None
        if inside is not None and not ran:
            base = base.add(le(b, number(0)))
            if base is None:
                return []
        matched_res = None
        if self.contract and self._active_reds:
            for r1 in self._active_reds:
                if r1[0] == "float":
                    continue
                res1, op1, typ1, init1, b1, age1, ran1 = r1
                if op1 != op or typ1 != typ or base.age != age1:
                    continue
                if not self.proven(base, both(eq(init1, init), eq(b1, b))):
                    continue
                if inside is not None and not ran1:
                    continue
                ok = True
                if inside is not None:
                    kept_red = self._red_target
                    self._red_target = (target_decl, op, typ, red_key, hit_key)
                    try:
                        for f1, val1, hit1 in ran1:
                            start2 = State(base.env, base.facts, base.age, base.fbounds).add(*f1)
                            if start2 is None:
                                continue
                            seed2 = start2.put(loop_decl, self.at).put(red_key, number(0) if op == "+" else None).put(hit_key, TRUE if op == "+" else FALSE)
                            ran2 = self.block(body, seed2)
                            if not ran2 and self.possible(start2):
                                ok = False
                                break
                            for st2 in ran2:
                                h2, v2 = st2.env[hit_key], st2.env[red_key]
                                if h2 == "multi" or not self.proven(st2, self.compared("==", hit1, h2)):
                                    ok = False
                                    break
                                if hit1 != FALSE and (v2 is None or val1 is None or not self.proven(st2, either(negated(hit1), eq(val1, v2)))):
                                    ok = False
                                    break
                            if not ok:
                                break
                    finally:
                        self._red_target = kept_red
                if ok:
                    matched_res = res1
                    break
        res = matched_res if matched_res is not None else self.unknown(typ)
        facts = [either(lt(number(0), b), eq(res, init))]
        if matched_res is None:
            if op == "max" or (op == "+" and all(self.proven(st, le(number(0), st.env[red_key])) for st in ran)):
                facts.append(le(init, res))
            elif op == "min" or (op == "+" and all(self.proven(st, le(st.env[red_key], number(0))) for st in ran)):
                facts.append(le(res, init))
        after = base.add(*facts)
        if after is None:
            return []
        after = after.put(acc_decl, res)
        if not self.contract:
            base_len = len(base.facts)
            ran_specs = tuple((tuple(f for f in st.facts[base_len:] if f[0] != "wide"), st.env[red_key], st.env[hit_key]) for st in ran)
            after = after.put(("_red", red_id), (res, op, typ, init, b, base.age, ran_specs))
        return [after]

    def pointwise_reduce_gathered(self, ginfo: dict, state):
        """Summarize a lowered `parallel for` reduction (`+=`, `max`, `min`) recorded by sema."""
        if self.at_one:
            return None
        body, loop_decl = ginfo["body"], ginfo["loop_decl"]
        acc_decl, local_decl, op = ginfo["acc_decl"], ginfo["local_acc_decl"], ginfo["op"]
        body_nodes = [n for st in body for n in walk(st)]
        if any(isinstance(n, (ForStmt, ParallelForStmt, WhileStmt, BreakStmt, ContinueStmt, ReturnStmt,
                              LockStmt, DeferStmt, UnsafeStmt, ClosureExpr, ParallelScopeStmt, InOutArg))
               or (isinstance(n, Match) and n.inout)
               or getattr(n, "unsafe", False) or n.node_id in self.tf.extern_calls for n in body_nodes):
            return None
        locals_in = {loop_decl, local_decl}
        for n in body_nodes:
            if isinstance(n, LetStmt):
                locals_in.add(n.node_id)
            elif isinstance(n, TupleLetStmt):
                tl = self.tf.tuple_lets.get(n.node_id, {})
                locals_in.update(d for d, _, _ in tl.get("decls", ()) if d is not None)
        acc_ids: set[int] = set()
        for n in body_nodes:
            if isinstance(n, MethodCall) and (
                    self.tf.builtin_calls.get(n.node_id, {}).get("kind") in (SHORTER | REORDER | {"vec_push", "vec_clear", "vec_resize", "vec_extend_from_slice"})
                    or n.receiver_inout or self.tf.method_calls.get(n.node_id, {}).get("self_mode") == "inout"):
                return None
            if isinstance(n, CompoundAssignStmt):
                d, path, inside, _ = self.place(n.target)
                if d == local_decl and op == "+" and n.op in ("+", "+%") and not path and not inside and isinstance(n.target, Var):
                    acc_ids.add(n.target.node_id)
                    continue
                if d not in locals_in:
                    return None
            elif isinstance(n, AssignStmt):
                if isinstance(n.target, Var) and self.tf.resolved.get(n.target.node_id) == local_decl \
                        and isinstance(n.value, MethodCall) and n.value.name == op and len(n.value.args) == 1 \
                        and isinstance(n.value.obj, Var) and self.tf.resolved.get(n.value.obj.node_id) == local_decl:
                    acc_ids.add(n.target.node_id)
                    acc_ids.add(n.value.obj.node_id)
                    continue
                if isinstance(n.target, Var) and self.tf.resolved.get(n.target.node_id) in locals_in and self.tf.resolved.get(n.target.node_id) != local_decl:
                    continue
                return None
        if any(isinstance(n, Var) and self.tf.resolved.get(n.node_id) == local_decl and n.node_id not in acc_ids for n in body_nodes):
            return None
        return self._run_reduce(body, ginfo["start"], ginfo["end"], loop_decl, acc_decl, local_decl, op, loop_decl, state)

    def pointwise_reduce(self, s, state):
        """Summarize a pure `for i in 0..n` / `parallel for i in 0..n` reduction (`+=`, `max`, `min`) on one integer variable."""
        if (pure := self._pure_loop_locals(s)) is None:
            return None
        body_nodes, locals_in = pure
        acc_decl, op = None, None
        acc_ids: set[int] = set()
        for n in body_nodes:
            if isinstance(n, MethodCall) and (
                    self.tf.builtin_calls.get(n.node_id, {}).get("kind") in (SHORTER | REORDER | {"vec_push", "vec_clear", "vec_resize", "vec_extend_from_slice"})
                    or n.receiver_inout or self.tf.method_calls.get(n.node_id, {}).get("self_mode") == "inout"):
                return None
            if isinstance(n, CompoundAssignStmt):
                d, path, inside, _ = self.place(n.target)
                if d in locals_in:
                    continue
                if n.op == "+" and not path and not inside and isinstance(n.target, Var) and d is not None:
                    if acc_decl is None:
                        acc_decl, op = d, "+"
                    elif acc_decl != d or op != "+":
                        return None
                    acc_ids.add(n.target.node_id)
                    continue
                return None
            elif isinstance(n, AssignStmt):
                if isinstance(n.target, Var) and self.tf.resolved.get(n.target.node_id) in locals_in:
                    continue
                if isinstance(n.target, Var) and isinstance(n.value, MethodCall) and n.value.name in ("max", "min") \
                        and len(n.value.args) == 1 and isinstance(n.value.obj, Var):
                    d = self.tf.resolved.get(n.target.node_id)
                    d_obj = self.tf.resolved.get(n.value.obj.node_id)
                    if d is not None and d not in locals_in and d == d_obj:
                        if acc_decl is None:
                            acc_decl, op = d, n.value.name
                        elif acc_decl != d or op != n.value.name:
                            return None
                        acc_ids.add(n.target.node_id)
                        acc_ids.add(n.value.obj.node_id)
                        continue
                return None
        if acc_decl is None:
            return None
        if any(isinstance(n, Var) and self.tf.resolved.get(n.node_id) == acc_decl and n.node_id not in acc_ids for n in body_nodes):
            return None
        return self._run_reduce(s.body, s.iterable.start, s.iterable.end, s.node_id, acc_decl, acc_decl, op, s.node_id, state)

    def assign(self, s, state):
        """As the program does it: `=` takes the value first, `+=` the place; an index is computed once."""
        if self._pw_target is not None and isinstance(s, AssignStmt) and isinstance(s.target, Index) and isinstance(s.target.obj, Var):
            mode = self._pw_target[0]
            if mode == "1d":
                _, dst_decl, loop_decl, pw_key = self._pw_target
                if isinstance(s.target.index, Var) and self.tf.resolved.get(s.target.obj.node_id) == dst_decl and self.tf.resolved.get(s.target.index.node_id) == loop_decl:
                    return [st.put(pw_key, v) for st, v in self.eval(s.value, state)]
            elif mode == "strided":
                _, dst_decl, loop_decl, stride, pw_prefix = self._pw_target
                if self.tf.resolved.get(s.target.obj.node_id) == dst_decl:
                    aff = self._affine_index(s.target.index, loop_decl)
                    if aff is not None and aff[0] == stride:
                        return [st.put((pw_prefix, aff[1]), v) for st, v in self.eval(s.value, state)]
            elif mode == "2d":
                _, dst_decl, i_decl, j_decl, cols_expr, locals_in, pw_key = self._pw_target
                if self.tf.resolved.get(s.target.obj.node_id) == dst_decl and self._is_row_major_idx(s.target.index, i_decl, j_decl, cols_expr, locals_in):
                    return [st.put(pw_key, v) for st, v in self.eval(s.value, state)]
        if self._red_target is not None:
            acc_decl, op, acc_typ, red_key, hit_key = self._red_target
            if op == "+" and isinstance(s, CompoundAssignStmt) and s.op in ("+", "+%") and isinstance(s.target, Var) \
                    and self.tf.resolved.get(s.target.node_id) == acc_decl:
                val_expr = s.value.expr if (
                    s.op == "+%" and isinstance(s.value, Cast) and acc_typ in INT_TYPES
                    and self.type_of(s.value.expr) == acc_typ and s.value.type in INT_TYPES
                    and int_bits(s.value.type) > int_bits(acc_typ)
                ) else s.value
                out = []
                for st, v in self.eval(val_expr, state):
                    if acc_typ in FLOAT_TYPES:
                        if st.env[hit_key] == TRUE:
                            out.append(st.put(hit_key, "multi"))
                        else:
                            out.append(st.put(red_key, v).put(hit_key, TRUE))
                        continue
                    cur = st.env[red_key]
                    for st2, added in self.compute("+", cur, v, acc_typ, st):
                        out.append(st2.put(red_key, added))
                return out
            if op in ("max", "min") and isinstance(s, AssignStmt) and isinstance(s.target, Var) \
                    and self.tf.resolved.get(s.target.node_id) == acc_decl and isinstance(s.value, MethodCall) \
                    and s.value.name == op and len(s.value.args) == 1:
                out = []
                for st, v in self.eval(s.value.args[0], state):
                    if st.env[hit_key] == TRUE:
                        out.append(st.put(hit_key, "multi"))
                    else:
                        out.append(st.put(red_key, v).put(hit_key, TRUE))
                return out
        target, step = s.target, isinstance(s, CompoundAssignStmt)
        decl, path, inside, _ = self.place(target)
        if inside and not isinstance(target, Index):  # v[i].x = ...
            exprs = (target, s.value) if step else (s.value, target)
            return [self.changed(st, target) for st, _ in self.eval_all(exprs, state)]
        at = (target.obj, target.index) if inside else ()
        out = []
        for st, values in self.eval_all((*at, s.value) if step else (s.value, *at), state):
            v = values.pop() if step else values.pop(0)
            if not inside:
                olds = self.eval(target, State(state.env, st.facts, state.age, st.fbounds)) if step else [(st, None)]
                for known, old in olds:
                    known = State(st.env, known.facts, st.age, known.fbounds)
                    out += [self.write(w, decl, path, r) for w, r in (self.compute(s.op, old, v, self.type_of(target), known) if step else [(known, v)])]
                continue
            obj, i = values
            typ = self.type_of(target)
            if not (isinstance(obj, Obj) and _is_number(i) and list_elem(obj.typ)):
                out.append(self.changed(st, target))
                continue
            if step:  # the value is computed after the element was read, and may change others
                old = self.fresh(typ)
                st = st.add(self.if_at(i, old, self.element(obj, typ, state.age)))
                ways = self.compute(s.op, old, v, typ, st) if st else []
            else:
                ways = [(st, v)]
            for st, v in ways:
                now = self.read(st, decl, path)
                new = self.changed(st, target).add(le(number(0), i), lt(i, self.length(obj)))
                there = new and self.read(new, decl, path)
                if new and isinstance(there, Obj) and there.typ == obj.typ and isinstance(now, Obj):
                    was, new_one = self.element(now, typ, st.age), self.element(there, typ, new.age)
                    if _alike(new_one, was):
                        new = new.add(self.if_at(i, new_one, v), either(eq(self.at, i), self.compared("==", new_one, was)))
                        if new:
                            new = self.still_there(new, now, there, i, v, typ, st.age)
                if new is not None:
                    out.append(new)
        return out

    def still_there(self, state, before, after, i, value, typ, age):
        """What is known about the other elements once the one with the number i is `value`."""
        now = self.seen(after, state.age)
        for j, (old, _) in list(self.seen(before, age).items())[-LINKED:]:
            apart = plus(i, j, -1)
            if not apart[0]:
                if apart[1]:
                    now[j] = old, ()
            elif _alike(old, value):
                here = self.fresh(typ)
                now[j] = here, ()
                state = state and state.add(either(both(eq(i, j), self.compared("==", here, value)), both(either(lt(i, j), lt(j, i)), self.compared("==", here, old))))
        now[i] = value, ()
        return state

    # ---- several ways become one ----
    def merged(self, states):
        """One state that allows what each of them allows: what differs is unknown, and one of the ways says what it is."""
        first = states[0]
        same = 0
        while all(len(s.facts) > same and s.facts[same] is first.facts[same] for s in states):
            same += 1
        says = [[f for f in s.facts[same:] if f[0] != "wide"] for s in states]
        env = {d: self.either_of([s.env[d] for s in states], says) for d in first.env if all(d in s.env for s in states)}
        age = first.age if all(s.age == first.age for s in states) else next(self.numbers)
        return State(env, first.facts[:same], age).add(either(*(both(*x) for x in says)))

    def either_of(self, values, says):
        """A value that is values[n] if says[n] is what is true."""
        first = values[0]
        if all(v is first or v == first and not isinstance(v, Obj) for v in values):
            return first
        if all(map(_is_number, values)):
            a = next(self.numbers)
            limits = [self.limits(v) for v in values]
            self.ranges[a] = None if any(lo is None for lo, _ in limits) else min(lo for lo, _ in limits), None if any(hi is None for _, hi in limits) else max(hi for _, hi in limits)
            made = atom(a)
        elif all(map(_is_bool, values)):
            made = self.some_bool()
        elif all(isinstance(v, FVal) and v.typ == first.typ for v in values):
            return fl.hull(values, next(self.numbers))
        elif all(isinstance(v, Obj) and v.typ == first.typ for v in values):
            keys = [k for k in first.parts if not (isinstance(k, tuple) and k[0] == "seen") and all(k in v.parts for v in values)]
            return Obj(first.typ, {k: self.either_of([v.parts[k] for v in values], says) for k in keys})
        else:
            return None
        for v, more in zip(values, says):
            more.append(self.compared("==", made, v))
        return made

    def limits(self, x):
        """Between which numbers a sum can be, as far as that is seen at once."""
        if not x[0]:
            return x[1], x[1]
        if len(x[0]) == 1 and x[0][0][1] == 1 and not x[1]:
            return self.ranges.get(x[0][0][0], (None, None))
        return None, None

    # ---- loops ----
    def loop(self, s, state):
        if isinstance(s, WhileStmt):
            return self.settle(s, state, (s.test, *s.body), None)
        if s.inout or s.second or s.pair or s.mutable:
            raise GiveUp("a loop that is not in its plain form")
        out = []
        if isinstance(s.iterable, RangeExpr):
            for st, (a, b) in self.eval_all((s.iterable.start, s.iterable.end), state):
                if not (_is_number(a) and _is_number(b)):
                    raise GiveUp("the ends of a range")
                laps = plus(b, a, -1)
                if not laps[0] and laps[1] + s.iterable.inclusive <= LAPS and not any(isinstance(x, (ForStmt, WhileStmt)) for x in walk(s.body)):
                    out += self.lap_by_lap(s, st, (a, plus(b, number(1)) if s.iterable.inclusive else b, None))
                    continue
                out += self.settle(s, st, s.body, (a, plus(b, number(1)) if s.iterable.inclusive else b, None))
            return out
        for st, obj in self.eval(s.iterable, state):
            listed = isinstance(obj, Obj) and list_elem(obj.typ)
            out += self.settle(s, st, s.body, (number(0), self.length(obj), obj) if listed else (number(0), self.unknown("usize"), Obj("")))
        return out

    def settle(self, s, state, nodes, over):
        """Finds invariants that hold before the loop and after every round, and gives the states behind it."""
        counter = "round", s.node_id
        if over:
            state = state.put(counter, over[0])
        places, loose = self.written(nodes, state)
        keep = [g for g in self.guesses(s, nodes, places, over and counter, state) if self.guess_holds(g, state)]
        while True:
            st = State(state.env, state.facts, next(self.numbers) if loose else state.age)
            for e in places.values():
                st = self.changed(st, e)
            if over:
                a, b, _ = over
                k = atom(next(self.numbers))
                st = st.put(counter, k).add(le(a, k), either(eq(k, a), le(k, b)))
            for g in keep:
                f = g(st)
                st = st and f and st.add(f) or st
            ends, after, left, calls = self.lap(s, st, over, counter)
            wrong = [g for g in keep if not all(self.guess_holds(g, end) for end in ends)]
            if not wrong:
                self.exits += left
                for key, found in calls.items():
                    self.met(key, found)
                return self.few(after)
            keep = [g for g in keep if g not in wrong]

    def lap_by_lap(self, s, state, over):
        """A loop with a few rounds needs no invariants."""
        counter, out = ("round", s.node_id), []
        states = [state.put(counter, over[0])]
        while states:
            ends = []
            for st in states:
                more, after, left, calls = self.lap(s, st, over, counter)
                ends += more
                out += after
                self.exits += left
                for key, found in calls.items():
                    self.met(key, found)
            states = [x for x in [self.merged(ends)] if x] if len(ends) > TOGETHER else ends
        return self.few(out)

    def lap(self, s, state, over, counter):
        """(the states after one round, the states behind the loop, what leaves the function, the calls in it)"""
        kept = self.exits, self.calls
        self.exits, self.calls = [], {}
        ends, after = self.round(s, state, over, counter)
        left, own = [], (None, s.label) if s.label else (None,)
        for x in self.exits:
            if x[1] == "return" or x[2] not in own:
                left.append(x)
            else:
                (ends if x[1] == "continue" else after).append(x[0])
        if over:
            ends = [end.put(counter, plus(end.env[counter], number(1))) for end in ends]
        calls, (self.exits, self.calls) = self.calls, kept
        return ends, after, left, calls

    def round(self, s, state, over, counter):
        """(the states after one round, the states that leave the loop at its head)"""
        ends, after = [], []
        if not over:
            for st, test in self.eval(s.test, state):
                go, stop = self.split(st, test)
                ends += self.block(s.body, go) if go else []
                after += [stop] if stop else []
            return ends, after
        _, b, obj = over
        k = state.env[counter]
        go, stop = self.split(state, lt(k, b))
        if go:
            typ = self.tf.loop_var_types.get(s.node_id) or self.tf.decl_types.get(s.node_id, "")
            value = k if obj is None else self.fresh(typ)
            if obj is not None and obj.typ:
                found, value = self.looked_up(go, obj, k, value, typ)
                go = found or go
            ends = self.block(s.body, go.put(s.node_id, value))
        return ends, [stop] if stop else []

    def written(self, nodes, state):
        """({place: an expression for it} of what the nodes may change, do they write through a slice?)"""
        out, loose = {}, False
        for n in (x for node in nodes for x in walk(node)):
            targets = []
            if isinstance(n, (AssignStmt, CompoundAssignStmt)):
                targets.append(n.target)
            elif isinstance(n, InOutArg):
                targets.append(n.expr)
            elif isinstance(n, MethodCall):
                bi, own = self.tf.builtin_calls.get(n.node_id), self.tf.method_calls.get(n.node_id)
                if bi and bi["kind"] not in LOOKS or own and own.get("self_mode") == "inout":
                    targets.append(n.obj)
            elif isinstance(n, Match) and n.inout:
                raise GiveUp("a match that changes parts")
            for t in targets:
                decl, path, inside, through = self.place(t)
                loose = loose or through
                if decl in state.env and not (inside and (decl, path) in out):
                    out[decl, path] = t  # writing to an element keeps the length, so anything else counts for more
        return out, loose

    def guesses(self, s, nodes, places, counter, state):
        """Functions from a state to a formula that may stay true in the loop."""
        spots = [(counter, ())] if counter else []
        for decl, path in places:
            spots += self.numbers_in(self.read(state, decl, path), decl, path)
        spots = spots[:8]
        def look(st, spot):
            decl, path = spot
            v = self.read(st, decl, path[:-1] if path[-1:] == ("len",) else path)
            return self.length(v) if path[-1:] == ("len",) and isinstance(v, Obj) and v.typ not in self.typed.structs else v
        start = {x: look(state, x) for x in spots}
        spots = [x for x in spots if _is_number(start[x])]
        out = []
        for x in spots:
            out += [lambda st, x=x: le(start[x], look(st, x)), lambda st, x=x: le(look(st, x), start[x]), lambda st, x=x: le(number(0), look(st, x))]
        list_lens = [self.length(v) for v in state.env.values() if isinstance(v, Obj) and list_elem(v.typ)][:4]
        for x in spots:
            for bound in list_lens:
                out.append(lambda st, x=x, b=bound: le(look(st, x), b))
        by = {x: 1 if x[0] == counter else self.step(nodes, x) for x in spots}
        for i, x in enumerate(spots):
            for y in spots[i + 1:]:
                out += [
                    lambda st, x=x, y=y: le(look(st, x), look(st, y)),
                    lambda st, x=x, y=y: le(look(st, y), look(st, x)),
                    lambda st, x=x, y=y: le(plus(look(st, x), look(st, y)), plus(start[x], start[y])),
                    lambda st, x=x, y=y: le(plus(start[x], start[y]), plus(look(st, x), look(st, y))),
                    lambda st, x=x, y=y: le(plus(look(st, x), look(st, y), -1), plus(start[x], start[y], -1)),
                    lambda st, x=x, y=y: le(plus(start[x], start[y], -1), plus(look(st, x), look(st, y), -1)),
                ]
                if by[x] and by[y]:
                    def apart(st, x=x, y=y):
                        return plus(times(plus(look(st, x), start[x], -1), by[y]), times(plus(look(st, y), start[y], -1), by[x]), -1)
                    out += [lambda st, f=apart: le(f(st), number(0)), lambda st, f=apart: le(number(0), f(st))]
        fn = self.tf.ast
        clauses = [(part, None) for c in fn.requires for part in self.parts(c)]
        if isinstance(s, WhileStmt):
            clauses += [(part, "weaker") for part in self.parts(s.test)]
        for c in fn.ensures:
            for part in self.parts(c):
                uses = any(isinstance(n, Var) and self.tf.resolved.get(n.node_id) == self.tf.result_decl_id for n in walk(part))
                clauses += [(part, (decl, path)) for decl, path in places if self.has_type(state, decl, path, fn.return_type)] if uses else [(part, None)]
                if counter and self.of_each(part):
                    clauses += [(part, (decl, path, counter)) for decl, path in places] if uses else [(part, (None, None, counter))]
        for clause in (n for c in fn.ensures for n in walk(c) if self.of_each(n) and getattr(n, "kind", "") != "exists"):
            clauses += [(clause, (None, x, side)) for x in spots if x[0] != counter for side in ("before", "behind")]
        for part, how in clauses:
            if sum(map(self.of_each, walk(part))) < 2:
                out.append(lambda st, part=part, how=how: self.guessed(part, how, st, look))
        return out

    def guessed(self, clause, how, state, look):
        """What the clause says in the middle of the loop: with a variable as the result, for the elements so far or on one
        side of a number, or with < as <=."""
        if isinstance(how, tuple) and how[0] is not None:
            value = self.read(state, how[0], how[1])
            if value is None or self.tf.result_decl_id is None:
                return None
            state = state.put(self.tf.result_decl_id, value)
        try:
            ways = self.quietly(clause, state, "shown")
        except Stops:
            return None
        if len(ways) != 1 or not _is_bool(ways[0][1]):
            return None
        f = ways[0][1]
        if how == "weaker":
            return ("le", (f[1][0], f[1][1] - 1)) if f[0] == "le" else None
        if isinstance(how, tuple) and how[-1] in ("before", "behind"):  # it is so for the elements on this side of a number
            end = look(state, how[1])
            return either(le(end, self.at) if how[2] == "before" else lt(self.at, end), f) if _is_number(end) else None
        return either(le(state.env[how[2]], self.at), f) if isinstance(how, tuple) and len(how) == 3 else f

    def guess_holds(self, guess, state) -> bool:
        f = guess(state)
        return f is not None and self.proven(state, f)

    def has_type(self, state, decl, path, typ):
        v = self.read(state, decl, path)
        return v.typ == typ if isinstance(v, Obj) else v is not None and (typ == "bool" if _is_bool(v) else typ in INT_TYPES)

    def numbers_in(self, value, decl, path, depth=2):
        if _is_number(value):
            return [(decl, path)]
        if not isinstance(value, Obj) or not depth:
            return []
        if value.typ in self.typed.structs:
            return [x for name, _ in self.typed.structs[value.typ]
                    for x in self.numbers_in(value.part(name, lambda: self.fresh(self.part_type(value.typ, name))), decl, (*path, name), depth - 1)]
        return [(decl, (*path, "len"))] if vec_elem(value.typ) else []

    def step(self, nodes, spot):
        """By how much `x += 2`, `x = x + 2`, or `v.push(...)` moves it."""
        decl, path = spot
        for n in (x for node in nodes for x in walk(node)):
            if isinstance(n, CompoundAssignStmt) and n.op in "+-" and isinstance(n.value, Lit) and type(n.value.value) is int and self.place(n.target)[:2] == spot:
                return n.value.value if n.op == "+" else -n.value.value
            if isinstance(n, AssignStmt) and isinstance(n.value, Binary) and n.value.op in "+-" and self.place(n.target)[:2] == spot:
                l, r = n.value.left, n.value.right
                if isinstance(r, Lit) and type(r.value) is int and self.place(l)[:2] == spot:
                    return r.value if n.value.op == "+" else -r.value
                if n.value.op == "+" and isinstance(l, Lit) and type(l.value) is int and self.place(r)[:2] == spot:
                    return l.value
            if path[-1:] == ("len",) and isinstance(n, MethodCall) and self.place(n.obj)[:2] == (decl, path[:-1]):
                kind = self.tf.builtin_calls.get(n.node_id, {}).get("kind")
                if kind == "vec_push" or kind in SHORTER:
                    return 1 if kind == "vec_push" else -1
        return 0


def _is_number(v):
    return isinstance(v, tuple) and isinstance(v[0], tuple)


def _is_bool(v):
    return isinstance(v, tuple) and isinstance(v[0], str)


def _alike(a, b):
    return _is_number(a) and _is_number(b) or _is_bool(a) and _is_bool(b)


_EVAL = {
    RangeExpr: _Walk.unknown_value, Lit: _Walk._lit, Var: _Walk._var, Unary: _Walk._unary, Binary: _Walk._binary, Compare: _Walk._compare, BoolOp: _Walk._bool_op,
    Implies: _Walk._implies, Cast: _Walk._cast, StructLit: _Walk._struct, TupleLit: _Walk._tuple, Field: _Walk._part,
    TupleIndex: _Walk._part, Index: _Walk._index, Quantifier: _Walk._quantifier, OldExpr: _Walk._old, EnumInit: _Walk._enum,
    IfExpr: _Walk._if, Match: _Walk._match, Call: _Walk._call, MethodCall: _Walk._call,
    InOutArg: lambda self, e, state: self.eval(e.expr, state),
}
