"""Structured concurrency and data-race checking (Sema Pass 2e)."""
from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from typing import Any

from core.layout import FLOAT_TYPES, NUM_TYPES
from core.templates import KNOWN
from core.tree import (
    AssignStmt, Binary, BlockExpr, Call, Cast, ClosureExpr, Compare, CompoundAssignStmt, DeferStmt, ExprStmt, Field, ForStmt, IfExpr, IfStmt, InOutArg, Index, LetStmt, Lit, LockStmt,
    Match, MethodCall, ParallelForStmt, ParallelScopeStmt, RangeExpr, ReturnStmt, TupleIndex, TupleLetStmt, UnsafeStmt, Var, WhileStmt,
    operands, render, replaced, walk, replace,
)
from core.diagnostics import ErrorCode
from core.types import args_of, is_a, made, slice_elem, split_tuple_types
from sema.owners import places
from sema.common import MUTATING_KINDS, VarInfo, int_bits, is_borrow_type, storage_origins
from sema.names.library import is_map

PARALLEL = "parallel for"  # stands among the names of the loops: it can go on with the next number, but not stop
MOST_RUNS = 16_384  # into how many parts a loop that adds something up is cut; the sum of floats depends on it, so it is the same everywhere
MOST_BRANCHES = 64  # what `kaelort_run_parallel_tasks` has room for


@dataclass(frozen=True)
class Access:
    """One read or write, inside a parallel body, of a variable declared outside it."""
    decl: int
    name: str
    way: tuple  # from the variable to the place: ("part", x), ("at", index), ("key", index) or ("chunk", size)
    write: bool
    node: Any


def bare(x):
    """The number itself, without the change of its type that makes it a position."""
    return bare(x.expr) if isinstance(x, Cast) and x.type in ("i64", "usize") else x


class _AccessScan:
    """What a parallel body reads, writes and captures from outside itself."""

    def __init__(self, tc, stmts, local_decls, outer_names, loop_decl=None):
        self.tc, self.names, self.loop_decl = tc, outer_names, loop_decl
        self.locals = set(local_decls)
        self.spans: dict[int, str] = {}  # loop variable that stays in the chunk of this iteration -> the size of the chunk
        self.inner_bounds: dict[int, tuple[tuple, Any]] = {}  # inner `for j in 0..cols` -> (stride_key, cols_expr)
        self.stride_guards: list[Any] = []  # dynamic stride expressions used in row-major writes (for --fast overflow check)
        self.captured: list[int] = []
        self.accesses: list[Access] = []
        self.views: dict[int, tuple] = {}  # local view -> ((outer variable, way), ...) it reaches
        self.scan_stmts(stmts)

    def writes(self):
        return [a for a in self.accesses if a.write]

    # ---- where a place leads ----
    def _is_view(self, call) -> bool:
        return self.tc.tf.builtin_calls.get(call.node_id, {}).get("kind") == "slice_view"

    def _way(self, place):
        """The variable a place belongs to, and the way from it to the place."""
        way: list = []
        for x in places.steps(place, self._is_view):
            if isinstance(x, Index) and is_map(self.tc.tf.expr_types.get(x.obj.node_id, "")):
                way.append(("key", x.index))  # a new key may move the whole map, so two keys are never two places
            elif isinstance(x, Index) and (span := self.spans.get(self.tc.tf.resolved.get(bare(x.index).node_id))):
                way += ("at", x.index), ("chunk", span)
            elif isinstance(x, Index) and (row := self._row_major(x.index)) is not None:
                way += ("at", x.index), ("chunk", row[0])
            elif isinstance(x, Index):
                way.append(("at", x.index))
            elif isinstance(x, (Field, TupleIndex)):
                way.append(("part", x.name if isinstance(x, Field) else x.index))
            elif isinstance(x, MethodCall) and not self.tc.tf.builtin_calls[x.node_id].get("full"):
                # Positions inside a part of a list say nothing about positions in the list.
                chunk = self._chunk(*x.args) if x.name == "__slice" and self._outer_list(x.obj) else None
                way = [("chunk", chunk)]
        decl = self.tc.tf.resolved.get(x.node_id) if isinstance(x, Var) else None
        return x, decl, tuple(reversed(way))

    def _outer_list(self, x) -> bool:
        return isinstance(x, Var) and self.tc.tf.resolved.get(x.node_id) in self.names

    def _chunk(self, low, high) -> str | None:
        """The size K of the part i*K..(i+1)*K, or i*K..i*K+K, that belongs to iteration i alone; None for any other part.

        K is a number or a variable from outside the loop that never changes, so two iterations never share an element.
        """
        def fixed(x):
            d = self.tc.tf.resolved.get(x.node_id) if isinstance(x, Var) else None
            return isinstance(x, Lit) or d in self.names and not self.tc.now.mutable.get(d, True)

        def both(op, a, b):
            return {f"({a}{op}{b})", f"({b}{op}{a})"}

        def text(x):
            x = bare(x)
            if isinstance(x, Binary):
                return f"({text(x.left)}{x.op}{text(x.right)})"
            return str(x.value) if isinstance(x, Lit) else render(x)

        low, high = bare(low), bare(high)
        if self.loop_decl is None or not isinstance(low, Binary) or low.op != "*":
            return None
        for i, k in ((low.left, low.right), (low.right, low.left)):
            i, k = bare(i), bare(k)
            if self._own_index(i) and fixed(k):
                after = {t for n in both("+", i.name, 1) for t in both("*", n, text(k))} | both("+", text(low), text(k))
                if text(high) in after:
                    return text(k)
        return None

    def _reached(self, decl, way):
        """The outer variables behind a variable, each with the way to the same place."""
        if decl not in self.locals:
            return ((decl, way),)
        if decl in self.views:
            return tuple((d, w + way) for d, w in self.views[decl])
        info, seen = self.tc.tf.alias_info.get(decl), {decl}
        if not info:
            return ()
        # Prefer the nearest named view, so split_at halves stay disjoint.
        base = info.get("base_decl")
        while base in self.locals and base not in seen:
            seen.add(base)
            base = self.tc.tf.alias_info.get(base, {}).get("base_decl")
        if base is not None and base not in self.locals:
            return ((base, (("chunk", None),)),)
        return tuple((x[1], (("chunk", None),)) for x in storage_origins(info.get("base_storage"))
                     if x[1] not in self.locals)

    def _note(self, place, write, node):
        root, decl, way = self._way(place)
        if decl is None:
            if write:
                self.tc.error(ErrorCode.E201_ALIAS_VIOLATION, f"nobody can tell what '{render(place)}' belongs to, and the others may use it", node,
                              suggested_fix="give the value a name in here first: 'var ... = ...'")
            return
        if decl in self.locals and not write:
            return  # a view was noted as a read of its owner where it was made
        for d, w in self._reached(decl, way):
            if d not in self.captured:
                self.captured.append(d)
            self.accesses.append(Access(d, self.names.get(d, root.name), w, write, node))

    def disjoint(self, a: Access, b: Access) -> bool:
        """The two never touch the same storage when different iterations or branches make them."""
        for (kind, x), (other, y) in zip(a.way, b.way):
            if kind != other or kind == "key":
                return False
            if kind == "part":
                if x != y:
                    return True
            elif kind == "chunk":
                return x is not None and x == y
            elif self._own_index(x) and self._own_index(y) or (
                    isinstance(x, Lit) and isinstance(y, Lit) and x.value != y.value):
                return True
            elif (ax := self._affine(x)) is not None and (ay := self._affine(y)) is not None:
                (s1, o1), (s2, o2) = ax, ay
                if (s1 == s2 and o1 == o2) or (o2 - o1) % math.gcd(s1, s2) != 0:
                    return True
        return False

    def _affine(self, index) -> tuple[int, int] | None:
        """(stride, offset) when `index` is `stride * i + offset` with integer constants and stride > 0."""
        def lin(e) -> tuple[int, int] | None:
            e = bare(e)
            if self._own_index(e):
                return 1, 0
            if isinstance(e, Lit) and isinstance(e.value, int) and not isinstance(e.value, bool):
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
        got = lin(index)
        return got if got is not None and 0 < got[0] < (1 << 30) and 0 <= got[1] < (1 << 30) else None

    def _fixed_stride(self, x) -> tuple | None:
        """Canonical key for a non-negative constant or immutable outer integer variable usable as a row stride."""
        x = bare(x)
        if isinstance(x, Lit) and isinstance(x.value, int) and not isinstance(x.value, bool) and 0 < x.value < (1 << 30):
            return ("lit", x.value)
        if isinstance(x, Var):
            d = self.tc.tf.resolved.get(x.node_id)
            if d in self.names and not self.tc.now.mutable.get(d, True) and self.tc.tf.expr_types.get(x.node_id) in ("i64", "usize"):
                return ("var", d)
        return None

    def _row_major(self, index) -> tuple[str, Any] | None:
        """(chunk_key, stride_expr) when `index` is `i * cols + j` (any operand order) with `j` looping `0..cols`."""
        e = bare(index)
        if self.loop_decl is None or not isinstance(e, Binary) or e.op != "+":
            return None
        for mul, inner in ((e.left, e.right), (e.right, e.left)):
            mul, inner = bare(mul), bare(inner)
            if not (isinstance(mul, Binary) and mul.op == "*" and isinstance(inner, Var)):
                continue
            j_decl = self.tc.tf.resolved.get(inner.node_id)
            bound = self.inner_bounds.get(j_decl)
            if bound is None:
                continue
            b_key, b_expr = bound
            for a, b in ((mul.left, mul.right), (mul.right, mul.left)):
                if self._own_index(a) and self._fixed_stride(b) == b_key:
                    return f"row:{b_key[0]}:{b_key[1]}", b_expr
        return None

    def affine_guard(self) -> tuple[int, int]:
        """(max_stride, max_offset) of affine writes, so codegen prevents wrap-around aliasing even under --fast."""
        stride, offset = 1, 0
        for w in self.writes():
            for kind, x in w.way:
                if kind == "at":
                    if (ax := self._affine(x)) is not None and ax != (1, 0):
                        stride = max(stride, ax[0])
                        offset = max(offset, max(0, ax[1]))
                    elif (row := self._row_major(x)) is not None:
                        s_expr = row[1]
                        if isinstance(s_expr, Lit):
                            stride = max(stride, s_expr.value)
                        elif s_expr not in self.stride_guards:
                            self.stride_guards.append(s_expr)
        return stride, offset

    def _own_index(self, index) -> bool:
        index = bare(index)
        decl = self.tc.tf.resolved.get(index.node_id) if isinstance(index, Var) else None
        return self.loop_decl is not None and decl is not None and decl in (self.loop_decl, self.tc.now.runs.get(self.loop_decl))

    def clash(self, a: Access, b: Access) -> bool:
        if not (a.write or b.write):
            return False
        return not self.disjoint(a, b) if a.decl == b.decl else self.tc._alias_conflict(a.decl, b.decl)

    # ---- expressions ----
    def scan_expr(self, e):
        if e is None:
            return
        if isinstance(e, Field) and e.name == "len" and isinstance(e.obj, Var) and is_a(
                self.tc.tf.expr_types.get(e.obj.node_id, ""), "Slice", "Array"):
            # These have a length that never changes; reading it cannot race with element writes.
            d = self.tc.tf.resolved.get(e.obj.node_id)
            if d is not None and d not in self.locals and d not in self.captured:
                self.captured.append(d)
        elif isinstance(e, (Var, *places.PARTS)) or isinstance(e, MethodCall) and self._is_view(e):
            self._note(e, False, e)
            self._scan_inside(e)
        elif isinstance(e, InOutArg):
            self._note(e.expr, True, e)
            self._scan_inside(e.expr)
        elif isinstance(e, IfExpr):
            self.scan_expr(e.test)
            self.scan_stmts(e.then_stmts)
            self.scan_expr(e.then_expr)
            self.scan_stmts(e.else_stmts)
            self.scan_expr(e.else_expr)
        elif isinstance(e, BlockExpr):
            self.scan_stmts(e.statements)
            self.scan_expr(e.tail)
        elif isinstance(e, ClosureExpr):
            self.locals.add(e.node_id)
            self.locals.update(did for did, _nm, _t in self.tc.tf.closures.get(e.node_id, {}).get("params", ()))
            if e.is_block:
                self.scan_stmts(e.body)
            else:
                self.scan_expr(e.body)
        elif isinstance(e, MethodCall):
            self.scan_method_call(e)
        elif isinstance(e, Match):
            self.scan_match(e)
        else:
            called = self.tc.tf.fn_ptr_calls.get(e.node_id, {}).get("decl")  # a function that a variable holds
            if called is not None and called not in self.locals and called not in self.captured:
                self.captured.append(called)
            for ch in operands(e):
                self.scan_expr(ch)

    def _scan_inside(self, place):
        """The indexes and bounds that a place is computed from; its owner if that is no variable."""
        for x in places.steps(place, self._is_view):
            if isinstance(x, Index):
                self.scan_expr(x.index)
            elif isinstance(x, MethodCall) and self._is_view(x):
                for a in x.args:
                    self.scan_expr(a)
        if not isinstance(x, Var) and x is not place:
            self.scan_expr(x)

    def scan_method_call(self, e):
        bi = self.tc.tf.builtin_calls.get(e.node_id, {})
        mc = self.tc.tf.method_calls.get(e.node_id, {})
        if (bi.get("kind") in MUTATING_KINDS or bi.get("kind") == "arena_alloc" or e.receiver_inout
                or mc.get("self_mode") == "inout"):
            self._note(e.obj, True, e)
            self._scan_inside(e.obj)
        else:
            self.scan_expr(e.obj)
        for a in e.args:
            self.scan_expr(a)

    def scan_match(self, e):
        self.scan_expr(e.scrutinee)
        mi = self.tc.tf.match_info.get(e.node_id, {})
        for arm_info in mi.get("arms", []):
            for bind_id, _bn, _bt, _sl in arm_info.get("bindings", []):
                self.locals.add(bind_id)
            if arm_info.get("bind_id") is not None:
                self.locals.add(arm_info["bind_id"])
        for arm in e.arms:
            self.scan_expr(getattr(arm.pattern, "guard", None))
            if arm.body_kind == "expr":
                self.scan_expr(arm.body)
            else:
                self.scan_stmts(arm.body)

    # ---- statements ----
    def _name_view(self, decl, place, *more):
        """`decl` is another name for a place: what it reaches is known exactly."""
        _root, base, way = self._way(place)
        if base is not None:
            self.views[decl] = self._reached(base, (*way, *more))

    def scan_stmts(self, seq):
        for s in seq:
            target = places.written(s)
            if isinstance(s, LetStmt):
                self.scan_expr(s.value)
                if is_borrow_type(self.tc.tf.decl_types.get(s.node_id)):
                    self._name_view(s.node_id, s.value)
                self.locals.add(s.node_id)
            elif isinstance(s, TupleLetStmt):
                self.scan_expr(s.value)
                tl = self.tc.tf.tuple_lets.get(s.node_id, {})
                made = [tl.get("left_decl"), tl.get("right_decl"), *(d for d, _nm, _et in tl.get("decls", ()))]
                self.locals.update(d for d in made if d is not None)
            elif target is not None:
                self._note(target, True, s)
                self._scan_inside(target)
                self.scan_expr(s.value)
            elif isinstance(s, ExprStmt):
                self.scan_expr(s.expr)
            elif isinstance(s, ReturnStmt):
                self.scan_expr(s.value)
            elif isinstance(s, IfStmt):
                self.scan_expr(s.test)
                self.scan_stmts(s.then_body)
                self.scan_stmts(s.else_body or ())
            elif isinstance(s, WhileStmt):
                self.scan_expr(s.test)
                self.scan_stmts(s.body)
            elif isinstance(s, ForStmt):
                self.scan_expr(s.iterable)
                self.locals.add(s.node_id)
                if isinstance(s.iterable, RangeExpr) and not s.iterable.inclusive:
                    if (span := self._chunk(s.iterable.start, s.iterable.end)):
                        self.spans[s.node_id] = span
                    elif isinstance(bare(s.iterable.start), Lit) and bare(s.iterable.start).value == 0 \
                            and (s_key := self._fixed_stride(s.iterable.end)) is not None:
                        self.inner_bounds[s.node_id] = (s_key, bare(s.iterable.end))
                self.scan_stmts(s.body)
            elif isinstance(s, ParallelForStmt):
                self.scan_expr(s.iterable)
                self.scan_expr(s.threads)
                self.locals.add(s.node_id)
                self.scan_stmts(s.body)
            elif isinstance(s, ParallelScopeStmt):
                for br in s.branches:
                    self.scan_stmts(br.body)
            elif isinstance(s, LockStmt):
                self.scan_expr(s.mutex)
                self.locals.add(s.node_id)
                self.scan_stmts(s.body)
            elif isinstance(s, (DeferStmt, UnsafeStmt)):
                self.scan_stmts(s.body)


class _ParallelMixin:
    def is_send_type(self, t, seen=()):
        if t in seen:
            return True
        if t == "RawPtr" or is_a(t, "CPtr", "CMutPtr"):
            return False
        return all(self.is_send_type(x, (*seen, t)) for x in self._parts_of(t))

    def _parts_of(self, t) -> list[str]:
        """The types that a value of type `t` holds directly."""
        parts = [ft for _, ft in self.structs.get(t, ())]
        parts += [ft for _, ps in self.enums.get(t, ()) for ft in ps]
        return [*parts, *args_of(t)]

    def _wait_for_each_other(self, captured) -> bool:
        """Whether these variables hold a channel. One part may then wait for what another one does, so no part waits for its turn."""
        def holds(t, seen=()):
            return is_a(t, "Channel") or t not in seen and any(holds(x, (*seen, t)) for x in self._parts_of(t))
        return any(holds(self.tf.decl_types[d]) for d in captured)

    def _mutexes_of(self, captured) -> int:
        """How many Mutexes these variables hold; 2 stands for more. Only with two can one thread hold what another one wants, and the other way round."""
        def count(t, seen=()):
            if t in seen:
                return 0
            found = is_a(t, "Mutex") + sum(count(x, (*seen, t)) for x in self._parts_of(t))
            one_of_each = t in self.structs or t in self.enums or split_tuple_types(t) or is_a(t, "Mutex")
            return found if one_of_each and not self.ns.contains_itself(t) else 2 * found
        return min(2, sum(count(self.tf.decl_types[d]) for d in captured))

    def _decl_name_map(self, scopes) -> dict[int, str]:
        names: dict[int, str] = {}
        for sc in scopes.stack:
            for nm, info in sc.items():
                names[info.decl_id] = nm
        return names

    # ---- `parallel for i in a..b { total += f(i) }` ----
    def _gathers(self, stmt, scopes) -> dict[str, str]:
        """The numbers from outside to which the loop only adds, or of which it keeps the largest or the smallest: name -> "+", "+%", "max", "min"."""
        found, uses = {}, {}
        for x in walk(stmt.body):
            if isinstance(x, Var):
                uses.setdefault(x.name, []).append(x)
            place = places.written(x)
            if not isinstance(place, Var) or x is place:
                continue
            what, held = None, ()
            if isinstance(x, CompoundAssignStmt) and x.op in ("+", "-", "+%", "-%"):
                known = scopes.lookup(place.name)
                lonely = x.op == "-" and known is not None and known.type == "u128"  # a run that only takes away would be below 0, and no type holds both
                what, held = None if lonely else "+" + x.op[1:], (place,)
            elif isinstance(x, AssignStmt) and isinstance(x.value, MethodCall) and x.value.name in ("max", "min") and len(x.value.args) == 1 \
                    and isinstance(x.value.obj, Var) and x.value.obj.name == place.name:
                what, held = x.value.name, (place, x.value.obj)
            entry = found.setdefault(place.name, [what, []])
            entry[0] = what if entry[0] == what else None
            entry[1] += held
        inside = {n for x in walk(stmt.body) for n in (getattr(x, "name", None) if isinstance(x, (LetStmt, LockStmt)) else None, getattr(x, "var", None), getattr(x, "second", None),
                                                       *(x.names if isinstance(x, TupleLetStmt) else x.params if isinstance(x, ClosureExpr) else ()))}
        out = {}
        for name, (what, held) in found.items():
            known = scopes.lookup(name)
            if what is None or known is None or what == "+%" and int_bits(known.type) > 64 and name[:2] != "__" or not known.mutable or known.type not in NUM_TYPES or name in inside or name == stmt.var:
                continue
            other = next((x for x in uses[name] if not any(x is y for y in held)), None)
            if other is not None:
                self.error(ErrorCode.E235_DATA_RACE, f"all threads put something into '{name}', so nobody knows what it is before the loop ends", other,
                           suggested_fix=f"read '{name}' after the loop")
            out[name] = what
        return out

    def _in_runs(self, stmt, gathers, scopes):
        """The loop in runs of rounds that follow each other. Each has a sum of its own; they are put together after the loop, always in the
        same order, so the result does not depend on the threads. Whole numbers are added in a wider type: only the end has to fit.
        Nothing is wider than 128 bits, so there every step has to."""
        new, var, number = self._new, self._var, self._number

        def let(kind, value, typ="usize", mutable=False):
            name, start = self._bind(stmt, kind, value, mutable, typ)
            lets.append(start)
            return name

        def math(op, a, b):
            return new(stmt, Binary, op=op, left=a, right=b)
        lets = []
        low, high = let("low", stmt.iterable.start), let("high", stmt.iterable.end)
        count = let("count", self._choose(stmt, new(stmt, Compare, op="<", left=var(stmt, low), right=var(stmt, high)), math("-", var(stmt, high), var(stmt, low)), number(stmt, 0)))
        run = let("run", math("+", math("/", var(stmt, count), number(stmt, MOST_RUNS)), number(stmt, 1)))
        rest = new(stmt, Compare, op=">", left=math("%", var(stmt, count), var(stmt, run)), right=number(stmt, 0))
        runs = let("runs", math("+", math("/", var(stmt, count), var(stmt, run)), self._choose(stmt, rest, number(stmt, 1), number(stmt, 0))))
        nth, begin, own, ends, after, body = self._hidden(stmt, "nth"), self._hidden(stmt, "first"), {}, [], [], stmt.body
        starts = []
        for name, what in gathers.items():
            typ = scopes.lookup(name).type
            wide = typ if typ in FLOAT_TYPES or what in ("max", "min") or int_bits(typ) > 64 else "i64" if int_bits(typ) <= 32 else "i128"  # what holds the sum of any run
            most = wide if wide == typ else "i128"  # and that of all runs
            cells = self._hidden(stmt, "cells")
            lets.append(new(stmt, LetStmt, name=cells, mutable=True, type_ann=KNOWN + made("Vec", most), value=new(stmt, Call, name="__repeat", args=(number(stmt, 0), var(stmt, runs)))))
            mine, start = self._bind(stmt, name, var(stmt, name) if what in ("max", "min") else number(stmt, 0), True, wide)
            own[name] = mine, typ, wide
            starts.append(start)
            ends.append(new(stmt, AssignStmt, target=new(stmt, Index, obj=var(stmt, cells), index=var(stmt, nth)),
                            value=var(stmt, mine) if most == wide else new(stmt, Cast, expr=var(stmt, mine), type=most)))
            at = next(x for x in walk(stmt.body) if isinstance(x, (AssignStmt, CompoundAssignStmt)) and isinstance(x.target, Var) and x.target.name == name)
            all_of = self._std(at, f"gathered_{what if what in ('max', 'min') else 'sum'}", new(at, InOutArg, expr=var(at, cells)))
            if wide != typ:
                all_of = new(at, Cast, expr=math("+", new(at, Cast, expr=var(at, name), type=most), all_of), type=typ, checked=what == "+")
            elif what[0] == "+":
                all_of = new(at, Binary, op="+", left=var(at, name), right=all_of)
            after.append(new(at, AssignStmt, target=var(at, name), value=all_of))

        def inside(x):
            place = places.written(x)
            if not isinstance(x, (AssignStmt, CompoundAssignStmt)) or not isinstance(place, Var) or place.name not in own:
                return x
            mine, typ, wide = own[place.name]
            if isinstance(x, AssignStmt):
                return replace(x, target=var(x, mine), value=replace(x.value, obj=var(x, mine)))
            if wide == typ:
                return replace(x, target=var(x, mine))
            value, start = self._bind(x, "value", x.value, typ=typ)
            return self._scope(x, (start, replace(x, target=var(x, mine), op=x.op[0] + "%", value=new(x, Cast, expr=var(x, value), type=wide))))
        body = tuple(replaced(s, inside) for s in stmt.body)
        first = new(stmt, LetStmt, name=begin, mutable=False, type_ann=KNOWN + "usize", value=math("+", var(stmt, low), math("*", var(stmt, nth), var(stmt, run))))
        size = new(stmt, MethodCall, obj=var(stmt, run), name="min", args=(math("-", var(stmt, high), var(stmt, begin)),))
        rounds = new(stmt, ForStmt, var=stmt.var, mutable=False, body=body, label=PARALLEL,
                     iterable=replace(stmt.iterable, start=var(stmt, begin), end=math("+", var(stmt, begin), size), node_id=number(stmt, 0).node_id))
        loop = new(stmt, ParallelForStmt, var=nth, threads=stmt.threads, body=(*starts, first, rounds, *ends),
                   iterable=replace(stmt.iterable, start=number(stmt, 0), end=var(stmt, runs), node_id=number(stmt, 0).node_id))
        self.now.runs[loop.node_id] = rounds.node_id
        some = new(stmt, Compare, op=">", left=var(stmt, runs), right=number(stmt, 0))
        scope = self._scope(stmt, (*lets, loop, self._when(stmt, some, *after)))
        if len(gathers) == 1 and not stmt.iterable.inclusive:
            gname, gwhat = next(iter(gathers.items()))
            if gwhat in ("+", "max", "min"):
                self.tf.parallel_info[scope.node_id] = {
                    "kind": "gathered",
                    "start": lets[0].value,
                    "end": lets[1].value,
                    "loop_decl": rounds.node_id,
                    "body": rounds.body,
                    "acc_decl": scopes.lookup(gname).decl_id,
                    "local_acc_decl": starts[0].node_id,
                    "op": gwhat,
                }
        return scope

    def _check_parallel_for(self, stmt: ParallelForStmt, scopes, return_type):
        iterable = stmt.iterable
        if stmt.node_id not in self.now.runs and isinstance(iterable, RangeExpr) and (gathers := self._gathers(stmt, scopes)):
            return self._become(stmt, self._in_runs(stmt, gathers, scopes), scopes, return_type)
        if not isinstance(iterable, RangeExpr):
            self.error(ErrorCode.E206_BAD_OPERAND,
                       "parallel for goes over a range 'a..b'", iterable,
                       suggested_fix="write 'parallel for i in 0..items.len { ... }'")
        self._bad_redeclare(stmt.var, scopes, stmt)
        for bound in (iterable.start, iterable.end):
            self._check_usize_arg(bound, scopes, "a bound of 'parallel for'")
        self.tf.expr_types[iterable.node_id] = "range<usize>"
        if stmt.threads is not None:
            self._check_usize_arg(stmt.threads, scopes, "parallel for threads")
        self.tf.loop_var_types[stmt.node_id] = "usize"
        self.tf.decl_types[stmt.node_id] = "usize"
        self.now.mutable[stmt.node_id] = False
        outer_names = self._decl_name_map(scopes)
        fact = self._range_loop_fact(stmt, iterable, scopes)
        if fact is not None:
            self.now.loop_facts.append(fact)
        scopes.push()
        scopes.define(stmt.var, VarInfo(stmt.node_id, "usize", mutable=False,
                                        is_param=False, mode="loop", name=stmt.var))
        try:
            with self._no_exit("parallel_for"):
                self.now.loop_labels = [PARALLEL]
                self.check_block(stmt.body, scopes, return_type)
        finally:
            scopes.pop()
            if fact is not None:
                self.now.loop_facts.pop()

        acc = _AccessScan(self, self._rewritten(stmt.body), {stmt.node_id}, outer_names, stmt.node_id)
        for d in acc.captured:
            t = self.tf.decl_types[d]
            if not self.is_send_type(t):
                self.error(ErrorCode.E223_NON_SEND_TYPE, f"{t} cannot be sent to another thread", stmt)
        for w in acc.writes():
            t = self.tf.decl_types.get(w.decl, "")
            if not acc.disjoint(w, w):
                self.error(ErrorCode.E235_DATA_RACE,
                           f"threads would write '{w.name}' at the same time", w.node,
                           counterexample={"variable": w.name, "loop_var": stmt.var},
                           suggested_fix=f"'{w.name} += value', '{w.name} = {w.name}.max(value)' and '{w.name} = {w.name}.min(value)' put together what all iterations find"
                           if t in NUM_TYPES and isinstance(places.written(w.node), Var) else f"add it up in a variable of its own, and put that into '{render(places.written(w.node))}' after the loop"
                           if isinstance(places.written(w.node), (Field, TupleIndex)) else f"let every iteration fill its own element of a list, and put them into '{w.name}' after the loop"
                           if is_map(t) or is_a(t, "HashSet") else f"write only to the element of this iteration, such as '{w.name}[{stmt.var}] = ...', "
                                         f"or to its own slice such as '{w.name}[{stmt.var} * n..({stmt.var} + 1) * n]'")
            for other in acc.accesses:
                if other is not w and acc.clash(w, other):
                    self.error(ErrorCode.E235_DATA_RACE,
                               f"threads would meet: '{other.name}' is {'written' if other.write else 'read'} here "
                               f"while another iteration writes '{w.name}'", other.node,
                               counterexample={"write": w.name, "other": other.name, "loop_var": stmt.var},
                               suggested_fix=f"use only the element '{stmt.var}' of '{w.name}', or read from a separate list")
        self.tf.parallel_info[stmt.node_id] = {
            "kind": "parallel_for",
            "gathers": stmt.node_id in self.now.runs,  # each number of the loop is a run of rounds, with sums of its own
            "loop_decl": stmt.node_id,
            "captured": acc.captured,
            "changed": self._changed_in_place(acc),
            "written": {w.decl for w in acc.writes()},  # also the lists it only sees
            "together": self._wait_for_each_other(acc.captured),
            "mutexes": self._mutexes_of(acc.captured),
            "affine_guard": acc.affine_guard(),
            "stride_guards": tuple(acc.stride_guards),
        }

    def _changed_in_place(self, acc) -> list[int]:
        """Captured variables that the body changes: it needs the variable itself, not a copy."""
        return sorted({w.decl for w in acc.writes() if slice_elem(self.tf.decl_types[w.decl]) is None})

    def _check_parallel_scope(self, stmt: ParallelScopeStmt, scopes, return_type):
        outer_names = self._decl_name_map(scopes)
        if len(stmt.branches) > MOST_BRANCHES:
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"at most {MOST_BRANCHES} 'spawn' stand in one 'parallel'", stmt,
                       suggested_fix="write 'parallel for i in 0..n { ... }'")
        with self._no_exit("parallel_scope"):
            for br in stmt.branches:
                self.check_block(br.body, scopes, return_type)

        branch_acc = [_AccessScan(self, self._rewritten(br.body), set(), outer_names) for br in stmt.branches]
        for acc in branch_acc:
            for d in acc.captured:
                if not self.is_send_type(self.tf.decl_types[d]):
                    self.error(ErrorCode.E223_NON_SEND_TYPE,
                               f"{self.tf.decl_types[d]} cannot be sent to another thread", stmt)
        for (i, one), (j, two) in itertools.combinations(enumerate(branch_acc), 2):
            for a, b in itertools.product(one.accesses, two.accesses):
                if one.clash(a, b):
                    done = {True: "writes", False: "reads"}
                    self.error(ErrorCode.E235_DATA_RACE,
                               f"threads would meet: one branch {done[a.write]} '{a.name}' while another "
                               f"{done[b.write]} '{b.name}'", b.node,
                               counterexample={"branch_a": i, "branch_b": j, "left": a.name, "right": b.name},
                               suggested_fix=f"give each branch its own part: 'let (l, r) = split_at(mut {a.name}, mid)', "
                                             f"different fields, or separate variables")
        branch_meta = [{"captured": acc.captured, "changed": self._changed_in_place(acc)} for acc in branch_acc]
        captured = {d for acc in branch_acc for d in acc.captured}
        self.tf.parallel_info[stmt.node_id] = {
            "kind": "parallel_scope",
            "branches": branch_meta,
            "together": self._wait_for_each_other(captured),
            "mutexes": self._mutexes_of(captured),
        }
