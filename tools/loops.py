"""Pointwise map (1D, strided, 2D) and reduction (`+`, `max`, `min` on int and float) summaries for `tools/prove.py`."""
from __future__ import annotations

from core.layout import FLOAT_TYPES, INT_TYPES
from core.tree import (
    AssignStmt, Binary, BreakStmt, Cast, ClosureExpr, CompoundAssignStmt, ContinueStmt, DeferStmt,
    ForStmt, IfStmt, InOutArg, Index, LetStmt, Lit, LockStmt, Match, MethodCall, ParallelForStmt,
    ParallelScopeStmt, RangeExpr, ReturnStmt, TupleLetStmt, UnsafeStmt, Var, WhileStmt, walk,
)
from core.types import list_elem, slice_elem
from sema.common import int_range
from tools import floats as fl
from tools.floats import FVal
from tools.linear import FALSE, TRUE, both, either, eq, le, lt, negated, number, plus, times

MUTATES_LIST = {
    "vec_pop", "vec_try_pop", "vec_swap_remove", "vec_remove",
    "vec_swap", "vec_sort", "vec_reverse",
    "vec_push", "vec_clear", "vec_resize", "vec_extend_from_slice",
}
UNFOLLOWED_LOOP_NODES = (
    ForStmt, ParallelForStmt, WhileStmt, BreakStmt, ContinueStmt, ReturnStmt,
    LockStmt, DeferStmt, UnsafeStmt, ClosureExpr, ParallelScopeStmt, InOutArg,
)


def _is_number(v) -> bool:
    return isinstance(v, tuple) and isinstance(v[0], tuple)


class LoopProofs:
    """Mixin for `_Walk` summarizing pure element-wise maps and sequential/parallel reductions."""

    def _bind_pw_elem(self, st, clean_env: dict, dst_decl: int, dst_obj, new_dst, elem: str, val):
        if isinstance(val, FVal):
            dst_here = self._make_obj(dst_obj.typ, {"len": self.length(dst_obj), ("at", st.age): self._narrow_f(val, st)})
            return st.replace(env={**clean_env, dst_decl: dst_here})
        return st.replace(env=clean_env).add(self.same_value(self.element(new_dst, elem, st.age), val))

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
        if any(isinstance(n, UNFOLLOWED_LOOP_NODES) or (isinstance(n, Match) and n.inout)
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

    def _mutates_via_method(self, n) -> bool:
        return isinstance(n, MethodCall) and (
            self.tf.builtin_calls.get(n.node_id, {}).get("kind") in MUTATES_LIST
            or n.receiver_inout
            or self.tf.method_calls.get(n.node_id, {}).get("self_mode") == "inout"
        )

    def pointwise_map(self, s, state):
        """Summarize a pure `for i in 0..n` / `parallel for i in 0..n` loop that fills every `dst[i]` independently."""
        if (pure := self._pure_loop_locals(s)) is None:
            return None
        if isinstance(s, ParallelForStmt) and self.tf.parallel_info.get(s.node_id, {}).get("gathers"):
            return None
        body_nodes, locals_in = pure
        dst_decl = None
        write_obj_ids: set[int] = set()
        for n in body_nodes:
            if self._mutates_via_method(n):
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
        elem = list_elem(dst_obj.typ) if self._is_obj(dst_obj) else None
        if not elem or slice_elem(dst_obj.typ) is not None or elem not in (*INT_TYPES, *FLOAT_TYPES, "bool"):
            return None
        ends = self.eval_all((s.iterable.start, s.iterable.end), state)
        if (ab := self._only_certain(ends, state)) is None:
            return None
        a, b = ab
        if a != number(0) or not _is_number(b) or not self.proven(state, eq(b, self.length(dst_obj))):
            return None
        new_dst = self._make_obj(dst_obj.typ)
        base = ends[0][0].add(eq(self.length(new_dst), self.length(dst_obj)))
        if base is None:
            return []
        inside, outside = self.split(base, both(le(number(0), self.at), lt(self.at, b)))
        out = []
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
        """(stride, offset) when `expr` is `stride * i + offset` with integer constants, 2 <= stride <= 4, 0 <= offset < stride."""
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
            if self._mutates_via_method(n):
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
        elem = list_elem(dst_obj.typ) if self._is_obj(dst_obj) else None
        if not elem or slice_elem(dst_obj.typ) is not None or elem not in (*INT_TYPES, *FLOAT_TYPES, "bool"):
            return None
        ends = self.eval_all((s.iterable.start, s.iterable.end), state)
        if (ab := self._only_certain(ends, state)) is None:
            return None
        a, b = ab
        if a != number(0) or not _is_number(b) or not self.proven(state, eq(times(b, stride), self.length(dst_obj))):
            return None
        new_dst = self._make_obj(dst_obj.typ)
        base = ends[0][0].add(eq(self.length(new_dst), self.length(dst_obj)))
        if base is None:
            return []
        inside, outside = self.split(base, both(le(number(0), self.at), lt(self.at, self.length(new_dst))))
        out = []
        if outside is not None:
            out.append(outside.put(dst_decl, new_dst))
        if inside is not None:
            q = self.the("/", self.at, number(stride))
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
            if self._mutates_via_method(n):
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
        elem = list_elem(dst_obj.typ) if self._is_obj(dst_obj) else None
        if not elem or slice_elem(dst_obj.typ) is not None or elem not in (*INT_TYPES, *FLOAT_TYPES, "bool"):
            return None
        ends = self.eval_all((s.iterable.start, s.iterable.end, inner.iterable.start, inner.iterable.end), state)
        if (quad := self._only_certain(ends, state)) is None:
            return None
        a1, rows, a2, cols = quad
        if a1 != number(0) or a2 != number(0) or not _is_number(rows) or not _is_number(cols):
            return None
        if not cols[0]:
            if cols[1] <= 0:
                return None
            prod = times(rows, cols[1])
        elif not rows[0]:
            if rows[1] <= 0:
                return None
            prod = times(cols, rows[1])
        else:
            prod = self.the("*", *sorted((rows, cols)))
        base = ends[0][0]
        if not self.proven(base, eq(self.length(dst_obj), prod)):
            return None
        new_dst = self._make_obj(dst_obj.typ)
        base = base.add(eq(self.length(new_dst), self.length(dst_obj)))
        if base is None:
            return []
        inside, outside = self.split(base, both(le(number(0), self.at), lt(self.at, self.length(new_dst))))
        out = []
        if outside is not None:
            out.append(outside.put(dst_decl, new_dst))
        if inside is not None:
            if not cols[0]:
                c_val = cols[1]
                qi = self.the("/", self.at, number(c_val))
                rj = plus(self.at, times(qi, c_val), -1)
                seed = inside.add(le(number(0), qi), lt(qi, rows), le(number(0), rj), lt(rj, number(c_val)))
            else:
                if not self.proven(inside, both(lt(number(0), rows), lt(number(0), cols))):
                    return None
                qi = self.the("/", self.at, cols)
                rj = self.the("%", self.at, cols)
                qi_cols = self.the("*", *sorted((qi, cols)))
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
        - `max`/`min` with finite `init`: exact value equivalence (`f_diff == 0.0`, distinct `expr` to prevent signed-zero aliasing).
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
                            start2 = base.replace(fbounds=merged_fb).add(*f1)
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
        ran = []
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
        ran = []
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
                            start2 = base.add(*f1)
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
        if any(isinstance(n, UNFOLLOWED_LOOP_NODES) or (isinstance(n, Match) and n.inout)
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
            if self._mutates_via_method(n):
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
        """Summarize a pure `for i in 0..n` / `parallel for i in 0..n` reduction (`+=`, `max`, `min`) on one scalar variable."""
        if (pure := self._pure_loop_locals(s)) is None:
            return None
        body_nodes, locals_in = pure
        acc_decl, op = None, None
        acc_ids: set[int] = set()
        for n in body_nodes:
            if self._mutates_via_method(n):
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
