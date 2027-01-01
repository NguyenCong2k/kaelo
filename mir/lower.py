"""Lower typed Kaelo functions in the scalar core to Kaelo MIR.

The supported subset is intentionally explicit: integer, floating-point and boolean scalar
values, direct calls, let/assign/compound-assign, if/while/range-for (including inclusive ranges
and loop labels), break/continue, return, numeric casts, short-circuit boolean operators,
if-expressions, block expressions and scalar match expressions/statements.  Anything else
(contracts, collections, ownership-sensitive values, closures, enum/text matches, threads,
unknown builtins) raises `MirUnsupported` instead of being approximated.
"""
from __future__ import annotations

from typing import Iterable

from core.layout import FLOAT_TYPES, INT_TYPES
from core.tree import (
    AssignStmt, Binary, BlockExpr, BoolOp, BreakStmt, Call, Cast, Compare, CompoundAssignStmt,
    ContinueStmt, ExprStmt, ForStmt, IfExpr, IfStmt, Implies, InOutArg, LetStmt, Lit, Match,
    RangeExpr, ReturnStmt, Unary, Var, WhileStmt,
)
from sema.common import int_range
from mir.ir import (
    Binary as MirBinary, Block, Branch, Call as MirCall, Cast as MirCast, Compare as MirCompare,
    Const, Copy, Jump, Local, MirFunction, MirProgram, MirUnsupported, Return, SCALAR_TYPES,
    Unary as MirUnary, Unreachable,
)
from mir.scalars import COMPARE_OPS, FLOAT_BINARY_OPS, INT_BINARY_OPS, to_f32
from mir.verify import verify_program

NUMERIC_TYPES = INT_TYPES | FLOAT_TYPES


def _return_type(tf) -> str | None:
    r = tf.ast.return_type
    return None if r in (None, "void") else r


def _require_scalar(typ: str | None, name: str, node) -> str:
    if typ not in SCALAR_TYPES:
        raise MirUnsupported(f"type {typ!r}", name, node)
    return typ


class _Builder:
    def __init__(self, owner, name: str, tf):
        self.owner = owner
        self.name = name
        self.tf = tf
        self.ret = _return_type(tf)
        if self.ret is not None:
            _require_scalar(self.ret, name, tf.ast)
        self.locals: list[Local] = []
        self.locals_by_id: dict[int, Local] = {}
        self.decl_local: dict[int, int] = {}
        self.blocks: dict[str, list] = {}
        self.order: list[str] = []
        self.counter = 0
        self.cur = ""
        self.terminated = False
        self.loop_stack: list[tuple[str | None, str, str]] = []  # label, break target, continue target
        self.pending: set[str] = set()
        self._switch(self._new_block("entry"))
        self._declare_params()

    def _new_block(self, prefix: str) -> str:
        label = prefix
        while label in self.blocks:
            self.counter += 1
            label = f"{prefix}{self.counter}"
        self.blocks[label] = [[], None]
        self.order.append(label)
        return label

    def _switch(self, label: str) -> None:
        self.cur = label
        self.terminated = self.blocks[label][1] is not None

    def _emit(self, instr) -> None:
        if self.terminated:
            raise MirUnsupported("instruction after terminator", self.name)
        self.blocks[self.cur][0].append(instr)

    def _terminate(self, terminator) -> None:
        if self.terminated:
            raise MirUnsupported("duplicate terminator", self.name)
        self.blocks[self.cur][1] = terminator
        self.terminated = True

    def _new_local(self, name: str, typ: str, mutable: bool, kind: str, source_node=None) -> int:
        _require_scalar(typ, self.name, source_node or self.tf.ast)
        lid = len(self.locals)
        loc = Local(lid, name, typ, mutable, kind, source_node)
        self.locals.append(loc)
        self.locals_by_id[lid] = loc
        return lid

    def _temp(self, typ: str, stem: str = "_t") -> int:
        return self._new_local(stem, typ, False, "temp")

    def _local_type(self, lid: int) -> str:
        return self.locals_by_id[lid].typ

    def _declare_params(self) -> None:
        for p in self.tf.ast.params:
            typ = self.tf.param_types.get(p.node_id, p.type)
            _require_scalar(typ, self.name, p)
            if p.mode not in ("",):
                raise MirUnsupported(f"parameter mode {p.mode!r}", self.name, p)
            if p.default is not None:
                raise MirUnsupported("default parameter value", self.name, p)
            lid = self._new_local(p.name, typ, False, "param", p.node_id)
            self.decl_local[p.node_id] = lid

    def _const(self, value, typ: str, node=None) -> int:
        dst = self._temp(typ, "_const")
        self._emit(Const(dst, value, typ))
        return dst

    # ---- statements ----

    def _lower_stmts(self, stmts) -> None:
        for s in stmts or ():
            if self.terminated:
                break
            self._lower_stmt(s)

    def _lower_stmt(self, s) -> None:
        if isinstance(s, LetStmt):
            if s.lent:
                raise MirUnsupported("lent binding", self.name, s)
            typ = self.tf.decl_types.get(s.node_id, self.tf.expr_types.get(s.value.node_id))
            _require_scalar(typ, self.name, s)
            value = self.lower_expr(s.value)
            if value is None:
                raise MirUnsupported("let of a void expression", self.name, s)
            if self._local_type(value) != typ:
                raise MirUnsupported("let binding type mismatch", self.name, s)
            lid = self._new_local(s.name, typ, s.mutable, "let", s.node_id)
            self._emit(Copy(lid, value))
            self.decl_local[s.node_id] = lid
            return
        if isinstance(s, AssignStmt):
            local = self._target_local(s.target, s)
            value = self.lower_expr(s.value)
            if value is None:
                raise MirUnsupported("assignment of a void expression", self.name, s)
            if not self.locals_by_id[local].mutable:
                raise MirUnsupported("assignment to an immutable local", self.name, s)
            if self._local_type(value) != self._local_type(local):
                raise MirUnsupported("assignment type mismatch", self.name, s)
            self._emit(Copy(local, value))
            return
        if isinstance(s, CompoundAssignStmt):
            local = self._target_local(s.target, s)
            if not self.locals_by_id[local].mutable:
                raise MirUnsupported("compound assignment to an immutable local", self.name, s)
            typ = self._local_type(local)
            if typ in FLOAT_TYPES:
                if s.op not in FLOAT_BINARY_OPS:
                    raise MirUnsupported(f"compound assignment {s.op!r} on {typ}", self.name, s)
            elif typ not in INT_TYPES or s.op not in INT_BINARY_OPS:
                raise MirUnsupported(f"compound assignment {s.op!r} on {typ}", self.name, s)
            old = self._temp(typ, "_compound_old")
            self._emit(Copy(old, local))
            rhs = self.lower_expr(s.value)
            if rhs is None or self._local_type(rhs) != typ:
                raise MirUnsupported("compound assignment operand type mismatch", self.name, s)
            dst = self._temp(typ, "_compound")
            self._emit(MirBinary(dst, s.op, old, rhs, typ))
            self._emit(Copy(local, dst))
            return
        if isinstance(s, ExprStmt):
            self.lower_expr(s.expr)
            return
        if isinstance(s, ReturnStmt):
            if s.value is None:
                if self.ret is not None:
                    raise MirUnsupported("return without value in non-void function", self.name, s)
                self._terminate(Return(None))
                return
            if self.ret is None:
                raise MirUnsupported("return with value in void function", self.name, s)
            value = self.lower_expr(s.value)
            if value is None or self._local_type(value) != self.ret:
                raise MirUnsupported("return value type mismatch", self.name, s)
            self._terminate(Return(value))
            return
        if isinstance(s, IfStmt):
            self._lower_if_stmt(s)
            return
        if isinstance(s, WhileStmt):
            self._lower_while(s)
            return
        if isinstance(s, ForStmt):
            self._lower_for(s)
            return
        if isinstance(s, BreakStmt):
            self._terminate(Jump(self._loop_target(s.label, "break", s)[1]))
            return
        if isinstance(s, ContinueStmt):
            self._terminate(Jump(self._loop_target(s.label, "continue", s)[2]))
            return
        raise MirUnsupported(type(s).__name__, self.name, s)

    def _loop_target(self, label, what: str, node) -> tuple[str | None, str, str]:
        if label is None:
            if not self.loop_stack:
                raise MirUnsupported(f"{what} outside loop", self.name, node)
            return self.loop_stack[-1]
        for entry in reversed(self.loop_stack):
            if entry[0] == label:
                return entry
        raise MirUnsupported(f"unknown loop label {label!r} in {what}", self.name, node)

    def _target_local(self, target, node) -> int:
        if not isinstance(target, Var):
            raise MirUnsupported(f"assignment target {type(target).__name__}", self.name, node)
        decl = self.tf.resolved.get(target.node_id)
        lid = self.decl_local.get(decl)
        if lid is None:
            raise MirUnsupported(f"unbound variable {target.name!r}", self.name, node)
        return lid

    def _lower_if_stmt(self, s: IfStmt) -> None:
        test = self.lower_expr(s.test)
        if test is None or self._local_type(test) != "bool":
            raise MirUnsupported("if condition is not bool", self.name, s)
        then_label = self._new_block("then")
        else_label = self._new_block("else")
        join_label = self._new_block("if_end")
        self._terminate(Branch(test, then_label, else_label))
        self._switch(then_label)
        self._lower_stmts(s.then_body)
        if not self.terminated:
            self._terminate(Jump(join_label))
        self._switch(else_label)
        self._lower_stmts(s.else_body or ())
        if not self.terminated:
            self._terminate(Jump(join_label))
        self._switch(join_label)

    def _lower_while(self, s: WhileStmt) -> None:
        cond_label = self._new_block("while_cond")
        body_label = self._new_block("while_body")
        exit_label = self._new_block("while_end")
        self._terminate(Jump(cond_label))
        self._switch(cond_label)
        test = self.lower_expr(s.test)
        if test is None or self._local_type(test) != "bool":
            raise MirUnsupported("while condition is not bool", self.name, s)
        self._terminate(Branch(test, body_label, exit_label))
        self._switch(body_label)
        self.loop_stack.append((s.label, exit_label, cond_label))
        self._lower_stmts(s.body)
        self.loop_stack.pop()
        if not self.terminated:
            self._terminate(Jump(cond_label))
        self._switch(exit_label)

    def _lower_for(self, s: ForStmt) -> None:
        if s.second is not None or s.pair or s.inout or s.mutable:
            raise MirUnsupported("for-loop form", self.name, s)
        it = s.iterable
        if not isinstance(it, RangeExpr):
            raise MirUnsupported("non-range for loop", self.name, s)
        typ = self.tf.loop_var_types.get(s.node_id, self.tf.expr_types.get(it.start.node_id))
        _require_scalar(typ, self.name, s)
        if typ not in INT_TYPES:
            raise MirUnsupported(f"range loop variable type {typ}", self.name, s)
        if self.tf.expr_types.get(it.start.node_id) != typ or self.tf.expr_types.get(it.end.node_id) != typ:
            raise MirUnsupported("range bound type mismatch", self.name, s)
        start = self.lower_expr(it.start)
        end = self.lower_expr(it.end)
        if start is None or end is None:
            raise MirUnsupported("range bound", self.name, s)
        # The loop advances its own induction local; source code still treats it as immutable.
        loop_local = self._new_local(s.var, typ, True, "let", s.node_id)
        self._emit(Copy(loop_local, start))
        self.decl_local[s.node_id] = loop_local
        cond_label = self._new_block("for_cond")
        step_label = self._new_block("for_step")
        body_label = self._new_block("for_body")
        exit_label = self._new_block("for_end")
        self._terminate(Jump(cond_label))
        self._switch(cond_label)
        cmp = self._temp("bool", "_for_cmp")
        self._emit(MirCompare(cmp, "<=" if it.inclusive else "<", loop_local, end, typ))
        self._terminate(Branch(cmp, body_label, exit_label))
        self._switch(step_label)
        if it.inclusive:
            done = self._temp("bool", "_for_done")
            self._emit(MirCompare(done, "==", loop_local, end, typ))
            advance_label = self._new_block("for_advance")
            self._terminate(Branch(done, exit_label, advance_label))
            self._switch(advance_label)
        one = self._const(1, typ, s)
        step = self._temp(typ, "_for_step")
        self._emit(MirBinary(step, "+", loop_local, one, typ))
        self._emit(Copy(loop_local, step))
        self._terminate(Jump(cond_label))
        self._switch(body_label)
        self.loop_stack.append((s.label, exit_label, step_label))
        self._lower_stmts(s.body)
        self.loop_stack.pop()
        if not self.terminated:
            self._terminate(Jump(step_label))
        self._switch(exit_label)

    # ---- expressions ----

    def _lower_match(self, e: Match, typ: str | None) -> int | None:
        info = self.tf.match_info.get(e.node_id)
        if not info or info.get("mode") != "scalar":
            raise MirUnsupported("non-scalar Match", self.name, e)
        scr_t = info.get("scrutinee_type")
        if scr_t not in SCALAR_TYPES:
            raise MirUnsupported(f"Match scrutinee type {scr_t!r}", self.name, e)
        declared = info.get("result_type")
        result_t = None if declared in (None, "void") else declared
        if result_t is not None and result_t not in SCALAR_TYPES:
            raise MirUnsupported(f"Match result type {result_t!r}", self.name, e)
        if not e.arms:
            raise MirUnsupported("Match without arms", self.name, e)
        scrutinee = self.lower_expr(e.scrutinee)
        if scrutinee is None or self._local_type(scrutinee) != scr_t:
            raise MirUnsupported("Match scrutinee type mismatch", self.name, e)
        meta = info.get("arms") or ()
        if len(meta) != len(e.arms):
            raise MirUnsupported("Match arm metadata", self.name, e)
        current_test = self.cur
        end_label = self._new_block("match_end")
        no_match = self._new_block("match_none")
        self._switch(no_match)
        self._terminate(Unreachable())
        out = None
        for index, (arm, ai) in enumerate(zip(e.arms, meta)):
            self._switch(current_test)
            if self.terminated:
                raise MirUnsupported("control flow before Match arm", self.name, arm)
            next_test = self._new_block("match_next") if index + 1 < len(e.arms) else no_match
            prepare = self._new_block("match_arm")
            kind = ai.get("kind")
            if kind in ("wildcard", "bind"):
                self._terminate(Jump(prepare))
            elif kind == "lit":
                value = ai.get("lit_value")
                if scr_t == "bool":
                    if type(value) is not bool:
                        raise MirUnsupported("Match bool literal", self.name, arm.pattern)
                elif type(value) is not int:
                    raise MirUnsupported("Match integer literal", self.name, arm.pattern)
                literal = self._const(value, scr_t, arm.pattern)
                condition = self._temp("bool", "_match_lit")
                self._emit(MirCompare(condition, "==", scrutinee, literal, scr_t))
                self._terminate(Branch(condition, prepare, next_test))
            elif kind == "range":
                if scr_t not in INT_TYPES:
                    raise MirUnsupported(f"Match range on {scr_t}", self.name, arm.pattern)
                low, high = ai.get("range_lo"), ai.get("range_hi")
                if type(low) is not int or type(high) is not int:
                    raise MirUnsupported("Match range bounds", self.name, arm.pattern)
                low_c = self._const(low, scr_t, arm.pattern)
                high_c = self._const(high, scr_t, arm.pattern)
                lower_ok = self._temp("bool", "_match_lo")
                self._emit(MirCompare(lower_ok, ">=", scrutinee, low_c, scr_t))
                second = self._new_block("match_range")
                self._terminate(Branch(lower_ok, second, next_test))
                self._switch(second)
                upper_ok = self._temp("bool", "_match_hi")
                self._emit(MirCompare(upper_ok, "<=", scrutinee, high_c, scr_t))
                self._terminate(Branch(upper_ok, prepare, next_test))
            else:
                raise MirUnsupported(f"Match pattern {kind!r}", self.name, arm.pattern)
            self._switch(prepare)
            bind_id = ai.get("bind_id")
            if kind == "bind":
                if bind_id is None:
                    raise MirUnsupported("Match binding without id", self.name, arm.pattern)
                local = self._new_local(ai.get("bind_name") or "_", scr_t, False, "let", arm.pattern.node_id)
                self.decl_local[bind_id] = local
                self._emit(Copy(local, scrutinee))
            guard = arm.pattern.guard
            if guard is not None:
                condition = self.lower_expr(guard)
                if condition is None or self.terminated or self._local_type(condition) != "bool":
                    raise MirUnsupported("Match guard", self.name, guard)
                body_label = self._new_block("match_body")
                self._terminate(Branch(condition, body_label, next_test))
                self._switch(body_label)
            if arm.body_kind == "expr":
                value = self.lower_expr(arm.body)
                if value is None or self.terminated:
                    raise MirUnsupported("Match arm value", self.name, arm)
                if result_t is None:
                    raise MirUnsupported("Match arm value without result type", self.name, arm)
                if self._local_type(value) != result_t:
                    raise MirUnsupported("Match arm result type", self.name, arm)
                if out is None:
                    out = self._temp(result_t, "_match")
                self._emit(Copy(out, value))
                self._terminate(Jump(end_label))
            else:
                self._lower_stmts(arm.body)
                if not self.terminated:
                    if result_t is not None:
                        raise MirUnsupported("Match arm without value", self.name, arm)
                    self._terminate(Jump(end_label))
            current_test = next_test
        self._switch(end_label)
        if result_t is not None and out is None:
            out = self._temp(result_t, "_match_dead")
            zero = False if result_t == "bool" else 0.0 if result_t in FLOAT_TYPES else 0
            self._emit(Const(out, zero, result_t))
        return out

    def lower_expr(self, e) -> int | None:
        typ = self.tf.expr_types.get(e.node_id)
        if isinstance(e, Match):
            return self._lower_match(e, typ)
        if typ == "void":
            if isinstance(e, Call):
                return self._lower_call(e)
            raise MirUnsupported(f"void expression {type(e).__name__}", self.name, e)
        _require_scalar(typ, self.name, e)

        if isinstance(e, Lit):
            if typ == "bool":
                if type(e.value) is not bool:
                    raise MirUnsupported("non-bool literal with bool type", self.name, e)
                value = e.value
            elif typ in INT_TYPES:
                if type(e.value) is not int:
                    raise MirUnsupported("non-integer literal with integer type", self.name, e)
                value = e.value
            elif typ in FLOAT_TYPES:
                if isinstance(e.value, bool) or type(e.value) not in (int, float):
                    raise MirUnsupported("non-numeric literal with float type", self.name, e)
                value = to_f32(e.value) if typ == "f32" else float(e.value)
            else:
                raise MirUnsupported(f"literal type {typ}", self.name, e)
            dst = self._temp(typ, "_lit")
            self._emit(Const(dst, value, typ))
            return dst

        if isinstance(e, Var):
            bi = self.tf.builtin_calls.get(e.node_id, {})
            if bi.get("kind") == "constant":
                value = bi.get("value")
                if typ == "bool" and type(value) is bool or typ in INT_TYPES and type(value) is int:
                    dst = self._temp(typ, "_const_var")
                    self._emit(Const(dst, value, typ))
                    return dst
                if typ in FLOAT_TYPES and not isinstance(value, bool) and type(value) in (int, float):
                    value = to_f32(value) if typ == "f32" else float(value)
                    dst = self._temp(typ, "_const_var")
                    self._emit(Const(dst, value, typ))
                    return dst
                raise MirUnsupported("non-scalar constant variable", self.name, e)
            decl = self.tf.resolved.get(e.node_id)
            lid = self.decl_local.get(decl)
            if lid is None:
                raise MirUnsupported(f"unbound variable {e.name!r}", self.name, e)
            if self._local_type(lid) != typ:
                raise MirUnsupported("variable type mismatch", self.name, e)
            dst = self._temp(typ, f"_{e.name}")
            self._emit(Copy(dst, lid))
            return dst

        if isinstance(e, Unary):
            if e.op == "-" and isinstance(e.operand, Lit) and typ in INT_TYPES \
                    and type(e.operand.value) is int and not e.operand.char:
                target = -e.operand.value
                lo, hi = int_range(typ)
                if lo <= target <= hi:
                    dst = self._temp(typ, "_neg_lit")
                    self._emit(Const(dst, target, typ))
                    return dst
            operand = self.lower_expr(e.operand)
            if operand is None or self._local_type(operand) != typ:
                raise MirUnsupported("unary operand type mismatch", self.name, e)
            if e.op == "not":
                if typ != "bool":
                    raise MirUnsupported("not on non-bool", self.name, e)
            elif e.op == "-":
                if typ not in NUMERIC_TYPES:
                    raise MirUnsupported(f"unary '-' on {typ}", self.name, e)
            elif e.op == "~":
                if typ not in INT_TYPES:
                    raise MirUnsupported(f"unary '~' on {typ}", self.name, e)
            else:
                raise MirUnsupported(f"unary operator {e.op!r}", self.name, e)
            dst = self._temp(typ, "_unary")
            self._emit(MirUnary(dst, e.op, operand, typ))
            return dst

        if isinstance(e, Binary):
            if typ in FLOAT_TYPES:
                if e.op not in FLOAT_BINARY_OPS:
                    raise MirUnsupported(f"binary {e.op!r} on {typ}", self.name, e)
            elif typ not in INT_TYPES or e.op not in INT_BINARY_OPS:
                raise MirUnsupported(f"binary {e.op!r} on {typ}", self.name, e)
            left = self.lower_expr(e.left)
            right = self.lower_expr(e.right)
            if left is None or right is None or self._local_type(left) != typ or self._local_type(right) != typ:
                raise MirUnsupported("binary operand type mismatch", self.name, e)
            dst = self._temp(typ, "_bin")
            self._emit(MirBinary(dst, e.op, left, right, typ))
            return dst

        if isinstance(e, Compare):
            operand_typ = self.tf.expr_types.get(e.left.node_id)
            if e.op not in COMPARE_OPS or operand_typ not in SCALAR_TYPES:
                raise MirUnsupported("comparison operation", self.name, e)
            left = self.lower_expr(e.left)
            right = self.lower_expr(e.right)
            if left is None or right is None or self._local_type(left) != operand_typ or self._local_type(right) != operand_typ:
                raise MirUnsupported("comparison operand type mismatch", self.name, e)
            dst = self._temp("bool", "_cmp")
            self._emit(MirCompare(dst, e.op, left, right, operand_typ))
            return dst

        if isinstance(e, Cast):
            from_typ = self.tf.expr_types.get(e.expr.node_id)
            to_typ = typ
            if from_typ not in NUMERIC_TYPES or to_typ not in NUMERIC_TYPES:
                raise MirUnsupported(f"cast {from_typ} -> {to_typ}", self.name, e)
            src = self.lower_expr(e.expr)
            if src is None or self._local_type(src) != from_typ:
                raise MirUnsupported("cast operand type mismatch", self.name, e)
            dst = self._temp(to_typ, "_cast")
            self._emit(MirCast(dst, src, from_typ, to_typ, e.checked))
            return dst

        if isinstance(e, BoolOp):
            if e.op not in ("and", "or") or typ != "bool":
                raise MirUnsupported("boolean operator", self.name, e)
            left = self.lower_expr(e.left)
            if left is None or self._local_type(left) != "bool":
                raise MirUnsupported("boolean operand type", self.name, e)
            out = self._temp("bool", "_bool")
            self._emit(Copy(out, left))
            right_label = self._new_block("bool_rhs")
            join_label = self._new_block("bool_end")
            if e.op == "and":
                self._terminate(Branch(left, right_label, join_label))
            else:
                self._terminate(Branch(left, join_label, right_label))
            self._switch(right_label)
            right = self.lower_expr(e.right)
            if right is None or self._local_type(right) != "bool":
                raise MirUnsupported("boolean operand type", self.name, e)
            if self.terminated:
                raise MirUnsupported("control flow in boolean operand", self.name, e)
            self._emit(Copy(out, right))
            self._terminate(Jump(join_label))
            self._switch(join_label)
            return out

        if isinstance(e, Implies):
            if typ != "bool":
                raise MirUnsupported("implies result type", self.name, e)
            left = self.lower_expr(e.left)
            if left is None or self._local_type(left) != "bool":
                raise MirUnsupported("implies left operand", self.name, e)
            out = self._temp("bool", "_implies")
            self._emit(Const(out, True, "bool"))
            right_label = self._new_block("implies_rhs")
            join_label = self._new_block("implies_end")
            self._terminate(Branch(left, right_label, join_label))
            self._switch(right_label)
            right = self.lower_expr(e.right)
            if right is None or self._local_type(right) != "bool":
                raise MirUnsupported("implies right operand", self.name, e)
            if self.terminated:
                raise MirUnsupported("control flow in implies operand", self.name, e)
            self._emit(Copy(out, right))
            self._terminate(Jump(join_label))
            self._switch(join_label)
            return out

        if isinstance(e, IfExpr):
            if isinstance(e.test, Lit) and e.test.value is True and e.else_expr is None and not e.else_stmts:
                # `{ stmts; value }` as a match arm's value: an `if true` without an else branch.
                self._lower_stmts(e.then_stmts)
                if self.terminated:
                    raise MirUnsupported("control flow in block expression", self.name, e)
                if e.then_expr is None:
                    return None
                value = self.lower_expr(e.then_expr)
                if value is None or self._local_type(value) != typ:
                    raise MirUnsupported("block expression value type", self.name, e)
                return value
            test = self.lower_expr(e.test)
            if test is None or self._local_type(test) != "bool":
                raise MirUnsupported("if expression condition", self.name, e)
            out = self._temp(typ, "_if")
            then_label = self._new_block("if_then")
            else_label = self._new_block("if_else")
            join_label = self._new_block("if_end")
            self._terminate(Branch(test, then_label, else_label))
            for label, stmts, tail in ((then_label, e.then_stmts, e.then_expr),
                                       (else_label, e.else_stmts, e.else_expr)):
                self._switch(label)
                self._lower_stmts(stmts)
                if self.terminated:
                    continue
                if tail is None:
                    raise MirUnsupported("if expression branch without value", self.name, e)
                value = self.lower_expr(tail)
                if value is None or self._local_type(value) != typ:
                    raise MirUnsupported("if expression branch type", self.name, e)
                if self.terminated:
                    raise MirUnsupported("control flow in if expression branch", self.name, e)
                self._emit(Copy(out, value))
                self._terminate(Jump(join_label))
            self._switch(join_label)
            return out

        if isinstance(e, BlockExpr):
            self._lower_stmts(e.statements)
            if self.terminated:
                raise MirUnsupported("return inside block expression", self.name, e)
            if e.tail is None:
                return None
            return self.lower_expr(e.tail)

        if isinstance(e, Call):
            return self._lower_call(e)

        raise MirUnsupported(type(e).__name__, self.name, e)

    def _lower_call(self, e: Call) -> int | None:
        if any(isinstance(a, InOutArg) for a in e.args):
            raise MirUnsupported("inout call argument", self.name, e)
        callee = self.tf.call_targets.get(e.node_id)
        if callee is None or callee not in self.owner.typed.functions:
            raise MirUnsupported(f"call to {e.name!r}", self.name, e)
        args = []
        for a in e.args:
            v = self.lower_expr(a)
            if v is None:
                raise MirUnsupported("void call argument", self.name, a)
            args.append(v)
        ret = self.tf.expr_types.get(e.node_id)
        if ret == "void":
            ret = None
        elif ret is not None:
            _require_scalar(ret, self.name, e)
        dest = None if ret is None else self._temp(ret, "_call")
        self._emit(MirCall(dest, callee, tuple(args), ret))
        self.pending.add(callee)
        return dest

    def build(self) -> MirFunction:
        self._lower_stmts(self.tf.ast.body)
        if not self.terminated:
            if self.ret is None:
                self._terminate(Return(None))
            else:
                self._terminate(Unreachable())
        blocks = tuple(Block(label, tuple(self.blocks[label][0]), self.blocks[label][1]) for label in self.order)
        for block in blocks:
            if block.terminator is None:
                raise MirUnsupported("unterminated block", self.name)
        params = tuple(self.decl_local[p.node_id] for p in self.tf.ast.params)
        return MirFunction(self.name, params, self.ret, tuple(self.locals), blocks, "entry", self.tf.ast.node_id)


class _Lowerer:
    def __init__(self, typed):
        self.typed = typed
        self.result: dict[str, MirFunction] = {}
        self.in_progress: set[str] = set()

    def ensure(self, name: str) -> None:
        if name in self.result:
            return
        if name in self.in_progress:
            raise MirUnsupported("recursive function lowering", name)
        tf = self.typed.functions.get(name)
        if tf is None:
            raise MirUnsupported("unknown function", name)
        if tf.before is not None:
            raise MirUnsupported("cached function without body", name, tf.ast)
        if tf.is_method:
            raise MirUnsupported("method receiver", name, tf.ast)
        if tf.ast.requires or tf.ast.ensures:
            raise MirUnsupported("contract clauses", name, tf.ast)
        if _return_type(tf) not in (None, *SCALAR_TYPES):
            raise MirUnsupported(f"return type {tf.ast.return_type!r}", name, tf.ast)
        self.in_progress.add(name)
        builder = _Builder(self, name, tf)
        fn = builder.build()
        self.result[name] = fn
        self.in_progress.discard(name)
        for callee in sorted(builder.pending):
            self.ensure(callee)


def lower_program(typed, entries: str | Iterable[str]) -> MirProgram:
    """Lower one or more entry functions and all their reachable direct callees; verify the result."""
    names = (entries,) if isinstance(entries, str) else tuple(entries)
    if not names:
        raise MirUnsupported("no entry function")
    lowerer = _Lowerer(typed)
    for name in names:
        lowerer.ensure(name)
    program = MirProgram(tuple(lowerer.result.values()))
    verify_program(program)
    return program


def lower_function(typed, name: str) -> MirFunction:
    """Convenience for a single entry: lower and return that function (callees remain in program)."""
    return lower_program(typed, name).function(name)
