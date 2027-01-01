"""Lower typed Kaelo functions to Kaelo MIR.

The supported subset is intentionally explicit: integer, floating-point and boolean scalars;
text values with basic literal/copy/equality/length; structs, enums (including Option/Result) and
tuples; constructors, fields, tuple indexes, destructuring, one-level enum matches (nested patterns
are rewritten by sema), `??` and `?`; local mutation of fields/tuple indexes; value copies and
explicit ownership moves/drops (including user `drop` methods on structs); direct calls, scalar
inout parameters, contracts, `defer`/`unsafe`, loops, numeric methods and scalar matches.
Collections, borrowed views, closures, interfaces, threads, FFI and other builtins raise
`MirUnsupported` instead of being approximated.
"""
from __future__ import annotations

from typing import Iterable

from dataclasses import dataclass, field

from core.layout import FLOAT_TYPES, INT_TYPES
from core.tree import (
    AssignStmt, Binary, BlockExpr, BoolOp, BreakStmt, Call, Cast, Compare, CompoundAssignStmt,
    ContinueStmt, DeferStmt, EnumInit, ExprStmt, Field, ForStmt, IfExpr, IfStmt, Implies,
    InOutArg, LetStmt, Lit, Match, MethodCall, OldExpr, Quantifier, RangeExpr, ReturnStmt,
    StructLit, TupleIndex, TupleLetStmt, TupleLit, Unary, UnsafeStmt, Var, WhileStmt,
)
from sema.common import int_range
from mir.aggregates import TypeTable
from mir.ir import (
    Binary as MirBinary, Block, Branch, Call as MirCall, Cast as MirCast, Compare as MirCompare,
    Const, Copy, Drop, EnumDef, EnumTest, Forget, GetField, GetTuple, GetVariantField,
    Intrinsic as MirIntrinsic, Jump, Local, MakeEnum, MakeStruct, MakeTuple, MirFunction, MirProgram,
    MirUnsupported, Move, ReleaseVariant, Return, SCALAR_TYPES, StructDef, TEXT_TYPES, TextConvert,
    TextEqual, TextLength, Trap, Unary as MirUnary, Unreachable,
)
from mir.scalars import COMPARE_OPS, FLOAT_BINARY_OPS, INT_BINARY_OPS, method_result, to_f32
from mir.verify import verify_program

NUMERIC_TYPES = INT_TYPES | FLOAT_TYPES


@dataclass
class _Scope:
    defers: list = field(default_factory=list)
    owned: list[int] = field(default_factory=list)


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
        self.types: TypeTable = owner.types
        self.name = name
        self.tf = tf
        self.ret = _return_type(tf)
        if self.ret is not None:
            self._require_type(self.ret, tf.ast)
        self.locals: list[Local] = []
        self.locals_by_id: dict[int, Local] = {}
        self.decl_local: dict[int, int] = {}
        self.blocks: dict[str, list] = {}
        self.order: list[str] = []
        self.counter = 0
        self.cur = ""
        self.terminated = False
        self.loop_stack: list[tuple[str | None, str, str, int]] = []  # label, break target, continue target, scope depth
        self.pending: set[str] = set()
        self.old_locals: dict[int, int] = {}
        self.in_old = 0
        self.ensure_label: str | None = None
        self.result_local: int | None = None
        self.scopes: list[_Scope] = []
        self.param_owned: list[int] = []
        self.param_modes: list[str] = []
        self._switch(self._new_block("entry"))
        self._declare_params()

    def _require_type(self, typ: str | None, node) -> str:
        if typ is None or not self.types.is_supported(typ):
            raise MirUnsupported(f"type {typ!r}", self.name, node)
        return typ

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

    def _new_local(self, name: str, typ: str, mutable: bool, kind: str, source_node=None,
                   *, owned: bool = False) -> int:
        self._require_type(typ, source_node or self.tf.ast)
        if owned and not self.types.is_owned(typ):
            raise MirUnsupported(f"owned local of non-owned type {typ!r}", self.name, source_node or self.tf.ast)
        lid = len(self.locals)
        loc = Local(lid, name, typ, mutable, kind, source_node, owned)
        self.locals.append(loc)
        self.locals_by_id[lid] = loc
        return lid

    def _temp(self, typ: str, stem: str = "_t", *, mutable: bool = False, owned: bool = False) -> int:
        lid = self._new_local(stem, typ, mutable, "temp", owned=owned)
        if owned and self.scopes:
            self.scopes[-1].owned.append(lid)
        return lid

    def _owned_temp(self, typ: str, stem: str = "_t", *, mutable: bool = False) -> int:
        return self._temp(typ, stem, mutable=mutable, owned=True)

    def _local_type(self, lid: int) -> str:
        return self.locals_by_id[lid].typ

    def _is_owned(self, lid: int) -> bool:
        return self.locals_by_id[lid].owned

    def _declare_params(self) -> None:
        for p in self.tf.ast.params:
            typ = self.tf.param_types.get(p.node_id, p.type)
            self._require_type(typ, p)
            if p.mode not in ("", "read", "inout"):
                raise MirUnsupported(f"parameter mode {p.mode!r}", self.name, p)
            owned_by_value = self.types.is_owned(typ) and p.mode not in ("read", "inout")
            lid = self._new_local(p.name, typ, p.mode == "inout", "param", p.node_id,
                                  owned=owned_by_value)
            self.decl_local[p.node_id] = lid
            if owned_by_value:
                self.param_owned.append(lid)
            self.param_modes.append(p.mode or "")

    def _push_scope(self) -> None:
        self.scopes.append(_Scope())

    def _pop_scope(self) -> None:
        self.scopes.pop()

    def _emit_defer_bodies(self, bodies) -> bool:
        """Emit deferred bodies in reverse order; True if one trapped and ended the path."""
        for body in reversed(bodies):
            self._push_scope()
            try:
                self._lower_stmts(body)
                if self.terminated:
                    term = self.blocks[self.cur][1]
                    if isinstance(term, Trap):
                        return True
                    raise MirUnsupported("exit inside defer block", self.name)
                if self._emit_one_scope(self.scopes[-1]):
                    return True
            finally:
                self._pop_scope()
        return False

    def _emit_one_scope(self, scope: _Scope) -> bool:
        if self.terminated:
            return isinstance(self.blocks[self.cur][1], Trap)
        if scope.defers and self._emit_defer_bodies(scope.defers):
            return True
        for lid in reversed(scope.owned):
            if self.terminated:
                return isinstance(self.blocks[self.cur][1], Trap)
            self._emit(Drop(lid))
        return False

    def _emit_scope_cleanup(self, first_scope: int) -> bool:
        snapshot = tuple(self.scopes[first_scope:])
        for scope in reversed(snapshot):
            if self._emit_one_scope(scope):
                return True
        return False

    def _emit_param_cleanup(self) -> None:
        for lid in reversed(self.param_owned):
            if self.terminated:
                break
            self._emit(Drop(lid))

    def _emit_return_cleanup(self) -> bool:
        if self._emit_scope_cleanup(0):
            return True
        self._emit_param_cleanup()
        return self.terminated

    def _lower_scope(self, stmts) -> None:
        self._push_scope()
        try:
            self._lower_stmts(stmts)
            if not self.terminated:
                self._emit_one_scope(self.scopes[-1])
        finally:
            self._pop_scope()

    def _const(self, value, typ: str, node=None) -> int:
        dst = self._temp(typ, "_const")
        self._emit(Const(dst, value, typ))
        return dst

    def _emit_default(self, dest: int, typ: str, node) -> None:
        """Write a well-typed zero/default value into `dest` (used only for dead ensure results)."""
        if typ in SCALAR_TYPES or typ in TEXT_TYPES:
            value = "" if typ in TEXT_TYPES else False if typ == "bool" else 0.0 if typ in FLOAT_TYPES else 0
            self._emit(Const(dest, value, typ))
            return
        parts = self.types.tuple_types(typ)
        if parts is not None:
            items = []
            for et in parts:
                lid = self._temp(et, "_dflt", owned=self.types.is_owned(et))
                self._emit_default(lid, et, node)
                items.append(lid)
            self._emit(MakeTuple(dest, typ, tuple(items)))
            return
        if typ in self.types.structs:
            fields = []
            for _name, ft in self.types.struct_fields(typ):
                lid = self._temp(ft, "_dflt", owned=self.types.is_owned(ft))
                self._emit_default(lid, ft, node)
                fields.append(lid)
            self._emit(MakeStruct(dest, typ, tuple(fields)))
            return
        if typ in self.types.enums:
            variants = self.types.enum_variants(typ)
            variant = next((i for i, (_n, payload) in enumerate(variants) if not payload), 0)
            payload = variants[variant][1]
            fields = []
            for pt in payload:
                lid = self._temp(pt, "_dflt", owned=self.types.is_owned(pt))
                self._emit_default(lid, pt, node)
                fields.append(lid)
            self._emit(MakeEnum(dest, typ, variant, tuple(fields)))
            return
        raise MirUnsupported(f"default value of type {typ!r}", self.name, node)

    def _transfer(self, dest: int, source: int) -> None:
        if dest == source:
            return
        if self.locals_by_id[source].owned:
            self._emit(Move(dest, source))
        else:
            self._emit(Copy(dest, source))

    def _finish_return(self, value_local: int | None) -> None:
        if self.ensure_label is None:
            if value_local is None:
                if self._emit_return_cleanup():
                    return
                self._terminate(Return(None))
                return
            typ = self._local_type(value_local)
            slot = self._new_local("_ret", typ, False, "temp", None, owned=self.types.is_owned(typ))
            self._transfer(slot, value_local)
            if self._emit_return_cleanup():
                return
            self._terminate(Return(slot))
            return
        if self.result_local is not None:
            if value_local is None:
                raise MirUnsupported("return without a value in a function with ensure", self.name)
            self._transfer(self.result_local, value_local)
        elif value_local is not None:
            raise MirUnsupported("return with a value in a void function with ensure", self.name)
        if self._emit_return_cleanup():
            return
        self._terminate(Jump(self.ensure_label))

    def _lower_clauses(self, clauses, texts, kind: str) -> None:
        for clause, text in zip(clauses, texts, strict=True):
            value = self.lower_expr(clause)
            if value is None or self.terminated or self._local_type(value) != "bool":
                raise MirUnsupported(f"{kind} clause", self.name, clause)
            ok = self._new_block(f"{kind}_ok")
            failed = self._new_block(f"{kind}_fail")
            self._terminate(Branch(value, ok, failed))
            self._switch(failed)
            self._terminate(Trap(f"'{kind} {text}' does not hold in '{self.tf.ast.name}'"))
            self._switch(ok)

    def _setup_contracts(self) -> None:
        requires, ensures = self.tf.ast.requires, self.tf.ast.ensures
        if not requires and not ensures:
            return
        if ensures:
            self.ensure_label = self._new_block("ensure")
            if self.ret is not None:
                rid = self.tf.result_decl_id
                if rid is None:
                    raise MirUnsupported("ensure without result local", self.name, self.tf.ast)
                self.result_local = self._new_local("result", self.ret, True, "let", self.tf.ast.node_id,
                                                    owned=self.types.is_owned(self.ret))
                self.decl_local[rid] = self.result_local
                self._emit_default(self.result_local, self.ret, self.tf.ast)
            for p in self.tf.ast.params:
                parameter = self.decl_local[p.node_id]
                snapshot = self._new_local(f"_old_{p.name}", self._local_type(parameter), False, "temp", p.node_id)
                self._emit(Copy(snapshot, parameter))
                self.old_locals[p.node_id] = snapshot
        self._lower_clauses(requires, self.tf.requires, "require")

    def _lower_ensures(self) -> None:
        if self.ensure_label is None:
            raise MirUnsupported("ensure without block", self.name, self.tf.ast)
        self._switch(self.ensure_label)
        self._lower_clauses(self.tf.ast.ensures, self.tf.ensures, "ensure")
        if self.ret is None:
            self._terminate(Return(None))
        else:
            self._terminate(Return(self.result_local))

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
            self._require_type(typ, s)
            value = self.lower_expr(s.value)
            if value is None:
                raise MirUnsupported("let of a void expression", self.name, s)
            if self._local_type(value) != typ:
                raise MirUnsupported("let binding type mismatch", self.name, s)
            owned = self.types.is_owned(typ)
            lid = self._new_local(s.name, typ, s.mutable, "let", s.node_id, owned=owned)
            if owned:
                self.scopes[-1].owned.append(lid)
            self._transfer(lid, value)
            self.decl_local[s.node_id] = lid
            return
        if isinstance(s, AssignStmt):
            value = self.lower_expr(s.value)
            if value is None:
                raise MirUnsupported("assignment of a void expression", self.name, s)
            self._write_place(s.target, value, s)
            return
        if isinstance(s, CompoundAssignStmt):
            root, _steps = self._place(s.target, s)
            if not self.locals_by_id[root].mutable:
                raise MirUnsupported("compound assignment to an immutable local", self.name, s)
            typ = self._local_type(root) if not _steps else _steps[-1][2]
            if typ in FLOAT_TYPES:
                if s.op not in FLOAT_BINARY_OPS:
                    raise MirUnsupported(f"compound assignment {s.op!r} on {typ}", self.name, s)
            elif typ not in INT_TYPES or s.op not in INT_BINARY_OPS:
                raise MirUnsupported(f"compound assignment {s.op!r} on {typ}", self.name, s)
            old = self._read_place(s.target, s)
            rhs = self.lower_expr(s.value)
            if rhs is None or self._local_type(rhs) != typ:
                raise MirUnsupported("compound assignment operand type mismatch", self.name, s)
            dst = self._temp(typ, "_compound")
            self._emit(MirBinary(dst, s.op, old, rhs, typ))
            self._write_place(s.target, dst, s)
            return
        if isinstance(s, TupleLetStmt):
            self._lower_tuple_let(s)
            return
        if isinstance(s, ExprStmt):
            value = self.lower_expr(s.expr)
            if value is not None and self.locals_by_id[value].owned:
                self._emit(Drop(value))
            return
        if isinstance(s, DeferStmt):
            if not self.scopes:
                raise MirUnsupported("defer outside block", self.name, s)
            self.scopes[-1].defers.append(s.body)
            return
        if isinstance(s, UnsafeStmt):
            self._lower_scope(s.body)
            return
        if isinstance(s, ReturnStmt):
            if s.value is None:
                if self.ret is not None:
                    raise MirUnsupported("return without value in non-void function", self.name, s)
                self._finish_return(None)
                return
            if self.ret is None:
                raise MirUnsupported("return with value in void function", self.name, s)
            value = self.lower_expr(s.value)
            if value is None or self._local_type(value) != self.ret:
                raise MirUnsupported("return value type mismatch", self.name, s)
            self._finish_return(value)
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
            target = self._loop_target(s.label, "break", s)
            if not self._emit_scope_cleanup(target[3]):
                self._terminate(Jump(target[1]))
            return
        if isinstance(s, ContinueStmt):
            target = self._loop_target(s.label, "continue", s)
            if not self._emit_scope_cleanup(target[3]):
                self._terminate(Jump(target[2]))
            return
        raise MirUnsupported(type(s).__name__, self.name, s)

    def _lower_tuple_let(self, s: TupleLetStmt) -> None:
        info = self.tf.tuple_lets.get(s.node_id)
        if info is None or info.get("kind") != "tuple_unpack":
            raise MirUnsupported("tuple binding form", self.name, s)
        typ = self.tf.expr_types.get(s.value.node_id)
        parts = self.types.tuple_types(typ)
        if parts is None:
            raise MirUnsupported(f"tuple binding of non-tuple {typ!r}", self.name, s)
        value = self.lower_expr(s.value)
        if value is None or self._local_type(value) != typ:
            raise MirUnsupported("tuple binding value type", self.name, s)
        source_owned = self.locals_by_id[value].owned
        decls = info.get("decls") or ()
        if len(decls) != len(parts):
            raise MirUnsupported("tuple binding metadata", self.name, s)
        for index, ((did, name, et), pt) in enumerate(zip(decls, parts)):
            if et != pt:
                raise MirUnsupported("tuple binding element type", self.name, s)
            field = self._temp(et, "_tuple_part", owned=(source_owned and self.types.is_owned(et)))
            self._emit(GetTuple(field, value, index))
            if did is None:
                if self.locals_by_id[field].owned:
                    self._emit(Drop(field))
                continue
            owned = self.types.is_owned(et)
            lid = self._new_local(name, et, s.mutable, "let", did, owned=owned)
            if owned:
                self.scopes[-1].owned.append(lid)
            if owned and not self._is_owned(field):
                # A borrowed source part copied into an owning binding.
                if not source_owned:
                    copied = self._temp(et, "_tuple_copy", owned=True)
                    self._emit(Copy(copied, field))
                    field = copied
                else:
                    raise MirUnsupported("tuple binding moves an unowned part", self.name, s)
            self._transfer(lid, field)
            self.decl_local[did] = lid
        if source_owned:
            self._emit(Forget(value))

    def _loop_target(self, label, what: str, node) -> tuple[str | None, str, str, int]:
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

    def _place(self, target, node):
        """(root local, steps) for a variable, struct field or tuple index place."""
        if isinstance(target, Var):
            return self._target_local(target, node), []
        if isinstance(target, Field):
            root, steps = self._place(target.obj, node)
            base = self._place_type(root, steps)
            if base not in self.types.structs:
                raise MirUnsupported(f"field {target.name!r} on {base}", self.name, node)
            try:
                index = self.types.field_index(base, target.name)
            except KeyError:
                raise MirUnsupported(f"unknown field {target.name!r} on {base}", self.name, node) from None
            return root, steps + [("field", index, self.types.field_types(base)[index])]
        if isinstance(target, TupleIndex):
            root, steps = self._place(target.obj, node)
            base = self._place_type(root, steps)
            parts = self.types.tuple_types(base)
            if parts is None or not 0 <= target.index < len(parts):
                raise MirUnsupported(f"tuple index .{target.index} on {base}", self.name, node)
            return root, steps + [("tuple", target.index, parts[target.index])]
        if type(target).__name__ == "Index":
            raise MirUnsupported("index assignment", self.name, node)
        raise MirUnsupported(f"assignment target {type(target).__name__}", self.name, node)

    def _place_type(self, root: int, steps) -> str:
        return steps[-1][2] if steps else self._local_type(root)

    def _read_place(self, target, node) -> int:
        root, steps = self._place(target, node)
        cur = root
        cur_typ = self._local_type(root)
        for kind, index, res_typ in steps:
            nxt = self._temp(res_typ, "_place_read")
            if kind == "field":
                self._emit(GetField(nxt, cur, cur_typ, index))
            else:
                self._emit(GetTuple(nxt, cur, index))
            cur, cur_typ = nxt, res_typ
        snap = self._temp(cur_typ, "_place_old")
        self._emit(Copy(snap, cur))
        return snap

    def _as_owned_arg(self, lid: int, typ: str) -> int:
        if self.types.is_owned(typ) and not self.locals_by_id[lid].owned:
            tmp = self._temp(typ, "_own_copy", owned=True)
            self._emit(Copy(tmp, lid))
            return tmp
        return lid

    def _update_place(self, src: int, src_typ: str, steps, level: int, value: int) -> int:
        kind, index, res_typ = steps[level]
        leaf = level + 1 == len(steps)
        if leaf:
            if self.types.is_owned(res_typ):
                old = self._temp(res_typ, "_old_part", owned=True)
                if kind == "field":
                    self._emit(GetField(old, src, src_typ, index))
                else:
                    self._emit(GetTuple(old, src, index))
                self._emit(Drop(old))
            new_child = self._as_owned_arg(value, res_typ)
        else:
            old_child = self._temp(res_typ, "_old_child")
            if kind == "field":
                self._emit(GetField(old_child, src, src_typ, index))
            else:
                self._emit(GetTuple(old_child, src, index))
            new_child = self._update_place(old_child, res_typ, steps, level + 1, value)
        if kind == "field":
            ftypes = self.types.field_types(src_typ)
            args = []
            for j, ft in enumerate(ftypes):
                if j == index:
                    args.append(self._as_owned_arg(new_child, ft))
                else:
                    t = self._temp(ft, "_keep_field", owned=self.types.is_owned(ft))
                    self._emit(GetField(t, src, src_typ, j))
                    args.append(t)
            out = self._temp(src_typ, "_new_struct", owned=self.types.is_owned(src_typ))
            self._emit(MakeStruct(out, src_typ, tuple(args)))
            return out
        parts = self.types.tuple_types(src_typ)
        args = []
        for j, pt in enumerate(parts or ()):
            if j == index:
                args.append(self._as_owned_arg(new_child, pt))
            else:
                t = self._temp(pt, "_keep_part", owned=self.types.is_owned(pt))
                self._emit(GetTuple(t, src, j))
                args.append(t)
        out = self._temp(src_typ, "_new_tuple", owned=self.types.is_owned(src_typ))
        self._emit(MakeTuple(out, src_typ, tuple(args)))
        return out

    def _write_place(self, target, value: int, node) -> None:
        root, steps = self._place(target, node)
        lic = self.locals_by_id[root]
        if not lic.mutable:
            raise MirUnsupported("assignment to an immutable local", self.name, node)
        root_typ = lic.typ
        if not steps:
            if self._local_type(value) != root_typ:
                raise MirUnsupported("assignment type mismatch", self.name, node)
            if self.types.is_owned(root_typ):
                if not lic.owned:
                    raise MirUnsupported("assignment to a borrowed owned value", self.name, node)
                self._emit(Drop(root))
                value = self._as_owned_arg(value, root_typ)
                self._transfer(root, value)
            else:
                self._emit(Copy(root, value))
            return
        if self._local_type(value) != steps[-1][2]:
            raise MirUnsupported("assignment type mismatch", self.name, node)
        if self.types.is_owned(root_typ) and not lic.owned:
            raise MirUnsupported("assignment into a borrowed owned aggregate", self.name, node)
        new_root = self._update_place(root, root_typ, steps, 0, value)
        if self.types.is_owned(root_typ):
            new_root = self._as_owned_arg(new_root, root_typ)
            self._emit(Move(root, new_root))
        else:
            self._emit(Copy(root, new_root))

    def _lower_if_stmt(self, s: IfStmt) -> None:
        test = self.lower_expr(s.test)
        if test is None or self._local_type(test) != "bool":
            raise MirUnsupported("if condition is not bool", self.name, s)
        then_label = self._new_block("then")
        else_label = self._new_block("else")
        join_label = self._new_block("if_end")
        self._terminate(Branch(test, then_label, else_label))
        self._switch(then_label)
        self._lower_scope(s.then_body)
        if not self.terminated:
            self._terminate(Jump(join_label))
        self._switch(else_label)
        self._lower_scope(s.else_body or ())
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
        self.loop_stack.append((s.label, exit_label, cond_label, len(self.scopes)))
        self._lower_scope(s.body)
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
        self.loop_stack.append((s.label, exit_label, step_label, len(self.scopes)))
        self._lower_scope(s.body)
        self.loop_stack.pop()
        if not self.terminated:
            self._terminate(Jump(step_label))
        self._switch(exit_label)

    # ---- expressions ----

    def _lower_quantifier(self, e: Quantifier, typ: str | None) -> int:
        if e.kind not in ("forall", "exists") or typ != "bool":
            raise MirUnsupported("Quantifier", self.name, e)
        if not isinstance(e.iterable, RangeExpr):
            raise MirUnsupported("Quantifier over a non-range iterable", self.name, e)
        it = e.iterable
        elem_t = self.tf.expr_types.get(it.start.node_id)
        _require_scalar(elem_t, self.name, e)
        if elem_t not in INT_TYPES:
            raise MirUnsupported(f"Quantifier range type {elem_t}", self.name, e)
        if self.tf.expr_types.get(it.end.node_id) != elem_t:
            raise MirUnsupported("Quantifier bound type mismatch", self.name, e)
        start = self.lower_expr(it.start)
        end = self.lower_expr(it.end)
        if start is None or end is None:
            raise MirUnsupported("Quantifier bound", self.name, e)
        loop_local = self._new_local(e.var, elem_t, True, "let", e.node_id)
        self._emit(Copy(loop_local, start))
        self.decl_local[e.node_id] = loop_local
        out = self._temp("bool", "_quant", mutable=True)
        self._emit(Const(out, e.kind == "forall", "bool"))
        cond_label = self._new_block("quant_cond")
        step_label = self._new_block("quant_step")
        body_label = self._new_block("quant_body")
        exit_label = self._new_block("quant_end")
        self._terminate(Jump(cond_label))
        self._switch(cond_label)
        cmp = self._temp("bool", "_quant_cmp")
        self._emit(MirCompare(cmp, "<=" if it.inclusive else "<", loop_local, end, elem_t))
        self._terminate(Branch(cmp, body_label, exit_label))
        self._switch(step_label)
        if it.inclusive:
            done = self._temp("bool", "_quant_done")
            self._emit(MirCompare(done, "==", loop_local, end, elem_t))
            advance_label = self._new_block("quant_advance")
            self._terminate(Branch(done, exit_label, advance_label))
            self._switch(advance_label)
        one = self._const(1, elem_t, e)
        step = self._temp(elem_t, "_quant_step")
        self._emit(MirBinary(step, "+", loop_local, one, elem_t))
        self._emit(Copy(loop_local, step))
        self._terminate(Jump(cond_label))
        self._switch(body_label)
        value = self.lower_expr(e.body)
        if value is None or self.terminated or self._local_type(value) != "bool":
            raise MirUnsupported("Quantifier body", self.name, e.body)
        early = self._new_block("quant_stop")
        if e.kind == "forall":
            self._terminate(Branch(value, step_label, early))
            self._switch(early)
            false = self._const(False, "bool")
            self._emit(Copy(out, false))
        else:
            self._terminate(Branch(value, early, step_label))
            self._switch(early)
            true = self._const(True, "bool")
            self._emit(Copy(out, true))
        self._terminate(Jump(exit_label))
        self._switch(exit_label)
        return out

    def _assign_match_out(self, out: int, value: int, result_t: str, node) -> None:
        if self.types.is_owned(result_t):
            value = self._as_owned_arg(value, result_t)
            if self._is_owned(value):
                self._emit(Move(out, value))
            else:
                self._emit(Copy(out, value))
        else:
            self._emit(Copy(out, value))

    def _lower_match(self, e: Match, typ: str | None) -> int | None:
        info = self.tf.match_info.get(e.node_id)
        if not info:
            raise MirUnsupported("Match without metadata", self.name, e)
        if info.get("mode") == "scalar":
            return self._lower_scalar_match(e, typ, info)
        if "enum" in info:
            return self._lower_enum_match(e, typ, info)
        raise MirUnsupported("Match", self.name, e)

    def _lower_scalar_match(self, e: Match, typ: str | None, info) -> int | None:
        scr_t = info.get("scrutinee_type")
        if scr_t not in SCALAR_TYPES:
            raise MirUnsupported(f"Match scrutinee type {scr_t!r}", self.name, e)
        declared = info.get("result_type")
        result_t = None if declared in (None, "void") else declared
        if result_t is not None:
            self._require_type(result_t, e)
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
        self._terminate(Trap("no match arm matched value"))
        out = None if result_t is None else self._temp(
            result_t, "_match", mutable=True, owned=self.types.is_owned(result_t))
        out_written = False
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
                self._assign_match_out(out, value, result_t, arm)
                out_written = True
                self._terminate(Jump(end_label))
            else:
                self._lower_scope(arm.body)
                if not self.terminated:
                    if result_t is not None:
                        raise MirUnsupported("Match arm without value", self.name, arm)
                    self._terminate(Jump(end_label))
            current_test = next_test
        self._switch(end_label)
        if result_t is not None and not out_written:
            self._emit_default(out, result_t, e)
        return out

    def _lower_enum_match(self, e: Match, typ: str | None, info) -> int | None:
        scr_t = info.get("enum")
        self._require_type(scr_t, e)
        if scr_t not in self.types.enums:
            raise MirUnsupported(f"Match scrutinee type {scr_t!r}", self.name, e)
        declared = info.get("result_type")
        result_t = None if declared in (None, "void") else declared
        if result_t is not None:
            self._require_type(result_t, e)
        if not e.arms:
            raise MirUnsupported("Match without arms", self.name, e)
        scrutinee = self.lower_expr(e.scrutinee)
        if scrutinee is None or self._local_type(scrutinee) != scr_t:
            raise MirUnsupported("Match scrutinee type mismatch", self.name, e)
        meta = info.get("arms") or ()
        if len(meta) != len(e.arms):
            raise MirUnsupported("Match arm metadata", self.name, e)
        borrow = bool(info.get("borrow", False))
        current_test = self.cur
        end_label = self._new_block("match_end")
        no_match = self._new_block("match_none")
        self._switch(no_match)
        self._terminate(Trap("no match arm matched value"))
        out = None if result_t is None else self._temp(
            result_t, "_match", mutable=True, owned=self.types.is_owned(result_t))
        out_written = False
        for index, (arm, ai) in enumerate(zip(e.arms, meta)):
            self._switch(current_test)
            if self.terminated:
                raise MirUnsupported("control flow before Match arm", self.name, arm)
            next_test = self._new_block("match_next") if index + 1 < len(e.arms) else no_match
            prepare = self._new_block("match_arm")
            variant_name = None if ai.get("wildcard") else ai.get("variant")
            wildcard = ai.get("wildcard", False) or variant_name is None
            variant_idx = None
            if wildcard:
                self._terminate(Jump(prepare))
            else:
                try:
                    variant_idx = self.types.variant_index(scr_t, variant_name)
                except KeyError:
                    raise MirUnsupported(f"unknown variant {variant_name!r} of {scr_t}", self.name, arm.pattern) from None
                if ai.get("variant_index") is not None and ai.get("variant_index") != variant_idx:
                    raise MirUnsupported("Match variant metadata", self.name, arm.pattern)
                test = self._temp("bool", "_variant_test")
                self._emit(EnumTest(test, scrutinee, scr_t, variant_idx))
                self._terminate(Branch(test, prepare, next_test))
            self._switch(prepare)
            pat_bindings = () if wildcard else tuple(arm.pattern.bindings or ())
            payload = () if wildcard else self.types.variant_types(scr_t, variant_idx)
            if not wildcard and len(pat_bindings) != len(payload):
                raise MirUnsupported("Match binding metadata", self.name, arm.pattern)
            guard = arm.pattern.guard
            if guard is not None:
                if not wildcard:
                    for bidx, bind in enumerate(pat_bindings):
                        if bind.name == "_":
                            continue
                        gl = self._new_local(bind.name, payload[bidx], False, "let", bind.node_id)
                        self.decl_local[bind.node_id] = gl
                        self._emit(GetVariantField(gl, scrutinee, scr_t, variant_idx, bidx))
                condition = self.lower_expr(guard)
                if condition is None or self.terminated or self._local_type(condition) != "bool":
                    raise MirUnsupported("Match guard", self.name, guard)
                body_label = self._new_block("match_body")
                self._terminate(Branch(condition, body_label, next_test))
                self._switch(body_label)
            self._push_scope()
            try:
                if wildcard:
                    if not borrow and self._is_owned(scrutinee):
                        self._emit(Drop(scrutinee))
                else:
                    named = []
                    owned_bindings = []
                    for bidx, bind in enumerate(pat_bindings):
                        if bind.name == "_":
                            continue
                        named.append(bidx)
                        ptype = payload[bidx]
                        owns_binding = (not borrow) and self.types.is_owned(ptype)
                        bl = self._new_local(bind.name, ptype, False, "let", bind.node_id,
                                             owned=owns_binding)
                        if owns_binding:
                            owned_bindings.append(bl)
                        self.decl_local[bind.node_id] = bl
                        self._emit(GetVariantField(bl, scrutinee, scr_t, variant_idx, bidx))
                    # The AST destroys match bindings in pattern order; scope cleanup is reversed.
                    for bl in reversed(owned_bindings):
                        self.scopes[-1].owned.append(bl)
                    if not borrow and self._is_owned(scrutinee):
                        self._emit(ReleaseVariant(scrutinee, scr_t, variant_idx, tuple(named)))
                if arm.body_kind == "expr":
                    value = self.lower_expr(arm.body)
                    if value is None or self.terminated:
                        raise MirUnsupported("Match arm value", self.name, arm)
                    if result_t is None:
                        raise MirUnsupported("Match arm value without result type", self.name, arm)
                    if self._local_type(value) != result_t:
                        raise MirUnsupported("Match arm result type", self.name, arm)
                    self._assign_match_out(out, value, result_t, arm)
                    out_written = True
                    if self._emit_one_scope(self.scopes[-1]):
                        pass
                    else:
                        self._terminate(Jump(end_label))
                else:
                    self._lower_scope(arm.body)
                    if not self.terminated:
                        if result_t is not None:
                            raise MirUnsupported("Match arm without value", self.name, arm)
                        if not self._emit_one_scope(self.scopes[-1]):
                            self._terminate(Jump(end_label))
            finally:
                self._pop_scope()
            current_test = next_test
        self._switch(end_label)
        if result_t is not None and not out_written:
            self._emit_default(out, result_t, e)
        return out

    def lower_expr(self, e) -> int | None:
        typ = self.tf.expr_types.get(e.node_id)
        if isinstance(e, Match):
            return self._lower_match(e, typ)
        if isinstance(e, Quantifier):
            return self._lower_quantifier(e, typ)
        if isinstance(e, OldExpr):
            self.in_old += 1
            try:
                return self.lower_expr(e.expr)
            finally:
                self.in_old -= 1
        if isinstance(e, MethodCall):
            return self._lower_method_call(e, typ)
        if isinstance(e, EnumInit):
            return self._lower_enum_construct(e, typ, self.tf.enum_inits.get(e.node_id))
        if isinstance(e, StructLit):
            return self._lower_struct_lit(e, typ)
        if isinstance(e, TupleLit):
            return self._lower_tuple_lit(e, typ)
        if isinstance(e, TupleIndex):
            return self._lower_tuple_index(e, typ)
        if isinstance(e, Field):
            return self._lower_field(e, typ)
        if isinstance(e, Call):
            if e.node_id in self.tf.enum_inits:
                return self._lower_enum_construct(e, typ, self.tf.enum_inits[e.node_id])
            bi = self.tf.builtin_calls.get(e.node_id)
            if bi:
                return self._lower_builtin_call(e, typ, bi)
            if typ == "void":
                return self._lower_call(e)
            self._require_type(typ, e)
            return self._lower_call(e)
        if typ == "void":
            raise MirUnsupported(f"void expression {type(e).__name__}", self.name, e)
        self._require_type(typ, e)

        if isinstance(e, Lit):
            if typ in TEXT_TYPES:
                if not isinstance(e.value, str):
                    raise MirUnsupported("non-text literal with text type", self.name, e)
                dst = self._temp(typ, "_lit", owned=self.types.is_owned(typ))
                self._emit(Const(dst, e.value, typ))
                return dst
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
                if typ in TEXT_TYPES and isinstance(value, str):
                    dst = self._temp(typ, "_const_var", owned=self.types.is_owned(typ))
                    self._emit(Const(dst, value, typ))
                    return dst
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
            lid = self.old_locals.get(decl) if self.in_old else None
            if lid is None:
                lid = self.decl_local.get(decl)
            if lid is None:
                raise MirUnsupported(f"unbound variable {e.name!r}", self.name, e)
            if self._local_type(lid) != typ:
                raise MirUnsupported("variable type mismatch", self.name, e)
            copying = bi.get("kind") == "lib_copy"
            if self.types.is_owned(typ) and e.node_id in self.tf.given_away and not self.in_old and not copying:
                dst = self._temp(typ, f"_{e.name}", owned=True)
                self._emit(Move(dst, lid))
                return dst
            dst = self._temp(typ, f"_{e.name}")
            self._emit(Copy(dst, lid))
            if copying and self.types.is_owned(typ):
                owned = self._temp(typ, f"_{e.name}_copy", owned=True)
                self._emit(Copy(owned, dst))
                return owned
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
            out = self._temp("bool", "_bool", mutable=True)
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
            out = self._temp("bool", "_implies", mutable=True)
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
                self._push_scope()
                try:
                    self._lower_stmts(e.then_stmts)
                    if self.terminated:
                        raise MirUnsupported("control flow in block expression", self.name, e)
                    value = None
                    if e.then_expr is not None:
                        value = self.lower_expr(e.then_expr)
                        if value is None or self._local_type(value) != typ:
                            raise MirUnsupported("block expression value type", self.name, e)
                    slot = None
                    if value is not None:
                        slot = self._new_local("_block_value", typ, False, "temp", None,
                                               owned=self.types.is_owned(typ))
                        self._transfer(slot, value)
                    self._emit_one_scope(self.scopes[-1])
                    if self.terminated:
                        self._switch(self._new_block("dead_after_defer"))
                    return slot
                finally:
                    self._pop_scope()
            test = self.lower_expr(e.test)
            if test is None or self._local_type(test) != "bool":
                raise MirUnsupported("if expression condition", self.name, e)
            if typ is None or typ == "void":
                raise MirUnsupported("void if expression", self.name, e)
            out = self._temp(typ, "_if", mutable=True, owned=self.types.is_owned(typ))
            wrote = False
            then_label = self._new_block("if_then")
            else_label = self._new_block("if_else")
            join_label = self._new_block("if_end")
            self._terminate(Branch(test, then_label, else_label))
            for label, stmts, tail in ((then_label, e.then_stmts, e.then_expr),
                                       (else_label, e.else_stmts, e.else_expr)):
                self._push_scope()
                try:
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
                    if self.types.is_owned(typ):
                        value = self._as_owned_arg(value, typ)
                        if self._is_owned(value):
                            self._emit(Move(out, value))
                        else:
                            self._emit(Copy(out, value))
                    else:
                        self._emit(Copy(out, value))
                    wrote = True
                    if not self._emit_one_scope(self.scopes[-1]):
                        self._terminate(Jump(join_label))
                finally:
                    self._pop_scope()
            self._switch(join_label)
            if not wrote:
                self._emit_default(out, typ, e)
            return out

        if isinstance(e, BlockExpr):
            self._push_scope()
            try:
                self._lower_stmts(e.statements)
                if self.terminated:
                    raise MirUnsupported("return inside block expression", self.name, e)
                value = None
                if e.tail is not None:
                    value = self.lower_expr(e.tail)
                    if value is None or self._local_type(value) != typ:
                        raise MirUnsupported("block expression value type", self.name, e)
                slot = None
                if value is not None:
                    slot = self._new_local("_block_value", typ, False, "temp", None,
                                           owned=self.types.is_owned(typ))
                    self._transfer(slot, value)
                self._emit_one_scope(self.scopes[-1])
                if self.terminated:
                    self._switch(self._new_block("dead_after_defer"))
                return slot
            finally:
                self._pop_scope()

        raise MirUnsupported(type(e).__name__, self.name, e)

    def _lower_struct_lit(self, e: StructLit, typ: str | None) -> int:
        self._require_type(typ, e)
        if typ not in self.types.structs:
            raise MirUnsupported(f"struct literal {typ!r}", self.name, e)
        values: dict[str, int] = {}
        for fi in e.fields:
            value = self.lower_expr(fi.value)
            if value is None:
                raise MirUnsupported("void struct field", self.name, fi)
            values[fi.name] = value
        args = []
        for fname, ftype in self.types.struct_fields(typ):
            if fname not in values:
                raise MirUnsupported(f"missing field {fname!r} of {typ}", self.name, e)
            value = values[fname]
            if self._local_type(value) != ftype:
                raise MirUnsupported(f"field {fname!r} type mismatch", self.name, e)
            if self.types.is_owned(ftype):
                value = self._as_owned_arg(value, ftype)
            args.append(value)
        if len(values) != len(args):
            raise MirUnsupported("extra struct field", self.name, e)
        dest = self._temp(typ, "_struct", owned=self.types.is_owned(typ))
        self._emit(MakeStruct(dest, typ, tuple(args)))
        return dest

    def _lower_enum_construct(self, e, typ: str | None, info) -> int:
        self._require_type(typ, e)
        if typ not in self.types.enums:
            raise MirUnsupported(f"enum constructor {typ!r}", self.name, e)
        info = info or {}
        raw_name = info.get("variant") or getattr(e, "variant", None)
        if raw_name is None:
            raise MirUnsupported("enum constructor without variant", self.name, e)
        try:
            variant = self.types.variant_index(typ, raw_name)
        except KeyError:
            raise MirUnsupported(f"unknown variant {raw_name!r} of {typ}", self.name, e) from None
        if info.get("variant_index") is not None and info.get("variant_index") != variant:
            raise MirUnsupported("enum variant metadata", self.name, e)
        payload = self.types.variant_types(typ, variant)
        args = getattr(e, "args", ()) or ()
        if len(args) != len(payload):
            raise MirUnsupported("enum payload arity", self.name, e)
        values = []
        for arg, ptype in zip(args, payload):
            value = self.lower_expr(arg)
            if value is None or self._local_type(value) != ptype:
                raise MirUnsupported("enum payload type", self.name, arg)
            if self.types.is_owned(ptype):
                value = self._as_owned_arg(value, ptype)
            values.append(value)
        dest = self._temp(typ, "_enum", owned=self.types.is_owned(typ))
        self._emit(MakeEnum(dest, typ, variant, tuple(values)))
        return dest

    def _lower_tuple_lit(self, e: TupleLit, typ: str | None) -> int:
        self._require_type(typ, e)
        parts = self.types.tuple_types(typ)
        if parts is None or len(parts) != len(e.items):
            raise MirUnsupported("tuple literal type", self.name, e)
        values = []
        for item, et in zip(e.items, parts):
            value = self.lower_expr(item)
            if value is None or self._local_type(value) != et:
                raise MirUnsupported("tuple item type", self.name, item)
            if self.types.is_owned(et):
                value = self._as_owned_arg(value, et)
            values.append(value)
        dest = self._temp(typ, "_tuple", owned=self.types.is_owned(typ))
        self._emit(MakeTuple(dest, typ, tuple(values)))
        return dest

    def _lower_tuple_index(self, e: TupleIndex, typ: str | None) -> int:
        obj_t = self.tf.expr_types.get(e.obj.node_id)
        self._require_type(typ, e)
        parts = self.types.tuple_types(obj_t)
        if parts is None or not 0 <= e.index < len(parts) or parts[e.index] != typ:
            raise MirUnsupported("tuple index type", self.name, e)
        obj = self.lower_expr(e.obj)
        if obj is None or self._local_type(obj) != obj_t:
            raise MirUnsupported("tuple index operand type", self.name, e)
        dst = self._temp(typ, "_tuple_idx")
        self._emit(GetTuple(dst, obj, e.index))
        bi = self.tf.builtin_calls.get(e.node_id, {})
        if bi.get("kind") == "lib_copy" and self.types.is_owned(typ):
            owned = self._temp(typ, "_tuple_copy", owned=True)
            self._emit(Copy(owned, dst))
            return owned
        return dst

    def _lower_field(self, e: Field, typ: str | None) -> int:
        obj_t = self.tf.expr_types.get(e.obj.node_id)
        bi = self.tf.builtin_calls.get(e.node_id, {})
        if obj_t in TEXT_TYPES and e.name == "len":
            obj = self.lower_expr(e.obj)
            if obj is None or self._local_type(obj) != obj_t:
                raise MirUnsupported("text length operand", self.name, e)
            if typ != "usize":
                raise MirUnsupported(f"text length type {typ!r}", self.name, e)
            dst = self._temp("usize", "_text_len")
            self._emit(TextLength(dst, obj, obj_t))
            return dst
        if obj_t not in self.types.structs:
            raise MirUnsupported(f"field {e.name!r} on {obj_t}", self.name, e)
        try:
            index = self.types.field_index(obj_t, e.name)
        except KeyError:
            raise MirUnsupported(f"unknown field {e.name!r} on {obj_t}", self.name, e) from None
        ftype = self.types.field_types(obj_t)[index]
        if typ != ftype:
            raise MirUnsupported("field type mismatch", self.name, e)
        obj = self.lower_expr(e.obj)
        if obj is None or self._local_type(obj) != obj_t:
            raise MirUnsupported("field operand type", self.name, e)
        raw = self._temp(ftype, "_field")
        self._emit(GetField(raw, obj, obj_t, index))
        if bi.get("kind") == "lib_copy" and self.types.is_owned(ftype):
            owned = self._temp(ftype, "_field_copy", owned=True)
            self._emit(Copy(owned, raw))
            return owned
        return raw

    def _lower_variant_test(self, obj_expr, result_type: str, variant_name: str) -> int:
        obj_t = self.tf.expr_types.get(obj_expr.node_id)
        self._require_type(obj_t, obj_expr)
        if obj_t not in self.types.enums:
            raise MirUnsupported(f"enum test on {obj_t!r}", self.name, obj_expr)
        try:
            variant = self.types.variant_index(obj_t, variant_name)
        except KeyError:
            raise MirUnsupported(f"unknown variant {variant_name!r} of {obj_t}", self.name, obj_expr) from None
        obj = self.lower_expr(obj_expr)
        if obj is None or self._local_type(obj) != obj_t:
            raise MirUnsupported("enum test operand type", self.name, obj_expr)
        if result_type != "bool":
            raise MirUnsupported("enum test result type", self.name, obj_expr)
        dst = self._temp("bool", "_variant_test")
        self._emit(EnumTest(dst, obj, obj_t, variant))
        return dst

    def _lower_method_call(self, e: MethodCall, typ: str | None) -> int | None:
        if getattr(e, "receiver_inout", False):
            raise MirUnsupported(f"MethodCall .{e.name}", self.name, e)
        bi = self.tf.builtin_calls.get(e.node_id)
        if bi is not None:
            kind = bi.get("kind")
            if kind in ("lib_eq", "lib_as_str", "lib_str_clone", "lib_len", "lib_copy", "deep_clone",
                        "lib_opt_is_some", "lib_opt_is_none", "lib_res_is_ok", "lib_res_is_err",
                        "lib_unwrap_or"):
                return self._lower_method_builtin(e, typ, bi)
            raise MirUnsupported(f"builtin {kind!r}", self.name, e)
        obj_t = self.tf.expr_types.get(e.obj.node_id)
        if obj_t in NUMERIC_TYPES:
            return self._lower_number_method(e, typ)
        raise MirUnsupported(f"MethodCall .{e.name}", self.name, e)

    def _lower_method_builtin(self, e: MethodCall, typ: str | None, bi) -> int | None:
        kind = bi.get("kind")
        if kind == "lib_eq":
            if len(e.args) != 1 or typ != "bool":
                raise MirUnsupported("text equality", self.name, e)
            left_t = self.tf.expr_types.get(e.obj.node_id)
            right_t = self.tf.expr_types.get(e.args[0].node_id)
            left = self.lower_expr(e.obj)
            right = self.lower_expr(e.args[0])
            if left is None or right is None or left_t not in TEXT_TYPES or right_t not in TEXT_TYPES:
                raise MirUnsupported("text equality operand", self.name, e)
            dst = self._temp("bool", "_text_eq")
            self._emit(TextEqual(dst, left, right))
            return dst
        if kind == "lib_as_str":
            if len(e.args) != 0 or typ != "Str":
                raise MirUnsupported("text as_str", self.name, e)
            obj_t = self.tf.expr_types.get(e.obj.node_id)
            obj = self.lower_expr(e.obj)
            if obj is None or obj_t not in TEXT_TYPES:
                raise MirUnsupported("text as_str operand", self.name, e)
            dst = self._temp("Str", "_as_str")
            if obj_t == "Str":
                self._emit(Copy(dst, obj))
            else:
                self._emit(TextConvert(dst, obj, obj_t, "Str"))
            return dst
        if kind in ("lib_str_clone", "lib_copy", "deep_clone"):
            if e.args:
                raise MirUnsupported("clone with arguments", self.name, e)
            self._require_type(typ, e)
            obj_t = self.tf.expr_types.get(e.obj.node_id)
            obj = self.lower_expr(e.obj)
            if obj is None or self._local_type(obj) != obj_t:
                raise MirUnsupported("clone operand", self.name, e)
            if typ in TEXT_TYPES and obj_t in TEXT_TYPES:
                dst = self._temp(typ, "_clone", owned=self.types.is_owned(typ))
                self._emit(TextConvert(dst, obj, obj_t, typ))
                return dst
            dst = self._temp(typ, "_clone", owned=self.types.is_owned(typ))
            self._emit(Copy(dst, obj))
            return dst
        if kind == "lib_len":
            if e.args or typ != "usize":
                raise MirUnsupported("text length", self.name, e)
            obj_t = self.tf.expr_types.get(e.obj.node_id)
            if obj_t not in TEXT_TYPES:
                raise MirUnsupported("text length operand", self.name, e)
            obj = self.lower_expr(e.obj)
            if obj is None or self._local_type(obj) != obj_t:
                raise MirUnsupported("text length operand", self.name, e)
            dst = self._temp("usize", "_text_len")
            self._emit(TextLength(dst, obj, obj_t))
            return dst
        if kind in ("lib_opt_is_some", "lib_opt_is_none", "lib_res_is_ok", "lib_res_is_err"):
            if e.args:
                raise MirUnsupported("variant test arguments", self.name, e)
            name = {"lib_opt_is_some": "Some", "lib_opt_is_none": "None",
                    "lib_res_is_ok": "Ok", "lib_res_is_err": "Err"}[kind]
            return self._lower_variant_test(e.obj, typ, name)
        if kind == "lib_unwrap_or":
            return self._lower_unwrap_or(e, typ)
        raise MirUnsupported(f"builtin {kind!r}", self.name, e)

    def _lower_unwrap_or(self, e: MethodCall, typ: str | None) -> int:
        if len(e.args) != 1:
            raise MirUnsupported("unwrap_or arguments", self.name, e)
        obj_t = self.tf.expr_types.get(e.obj.node_id)
        self._require_type(obj_t, e)
        if obj_t not in self.types.enums:
            raise MirUnsupported("unwrap_or receiver", self.name, e)
        names = [n for n, _ in self.types.enum_variants(obj_t)]
        if "Some" in names and "None" in names:
            good_name, bad_name = "Some", "None"
        elif "Ok" in names and "Err" in names:
            good_name, bad_name = "Ok", "Err"
        else:
            raise MirUnsupported("unwrap_or receiver", self.name, e)
        good_idx = self.types.variant_index(obj_t, good_name)
        bad_idx = self.types.variant_index(obj_t, bad_name)
        good_payload = self.types.variant_types(obj_t, good_idx)
        if len(good_payload) != 1 or good_payload[0] != typ:
            raise MirUnsupported("unwrap_or result type", self.name, e)
        self._require_type(typ, e)
        obj = self.lower_expr(e.obj)
        arg = self.lower_expr(e.args[0])
        if obj is None or arg is None or self._local_type(obj) != obj_t or self._local_type(arg) != typ:
            raise MirUnsupported("unwrap_or operand", self.name, e)
        owned_obj = self._is_owned(obj)
        out = self._temp(typ, "_unwrap", mutable=True, owned=self.types.is_owned(typ))
        test = self._temp("bool", "_unwrap_test")
        self._emit(EnumTest(test, obj, obj_t, good_idx))
        good_label = self._new_block("unwrap_good")
        bad_label = self._new_block("unwrap_bad")
        join_label = self._new_block("unwrap_end")
        self._terminate(Branch(test, good_label, bad_label))
        self._switch(good_label)
        if owned_obj:
            got = self._temp(typ, "_unwrap_got", owned=self.types.is_owned(typ))
            self._emit(GetVariantField(got, obj, obj_t, good_idx, 0))
            self._emit(ReleaseVariant(obj, obj_t, good_idx, (0,)))
        else:
            got = self._temp(typ, "_unwrap_got")
            self._emit(GetVariantField(got, obj, obj_t, good_idx, 0))
        if self._is_owned(got) and self.types.is_owned(typ):
            self._emit(Move(out, got))
        elif self.types.is_owned(typ):
            copied = self._as_owned_arg(got, typ)
            self._emit(Move(out, copied))
        else:
            self._emit(Copy(out, got))
        if self._is_owned(arg):
            self._emit(Drop(arg))
        self._terminate(Jump(join_label))
        self._switch(bad_label)
        if owned_obj:
            self._emit(ReleaseVariant(obj, obj_t, bad_idx, ()))
        if self.types.is_owned(typ):
            value = self._as_owned_arg(arg, typ)
            if self._is_owned(value):
                self._emit(Move(out, value))
            else:
                self._emit(Copy(out, value))
        else:
            self._emit(Copy(out, arg))
        self._terminate(Jump(join_label))
        self._switch(join_label)
        return out

    def _lower_builtin_call(self, e: Call, typ: str | None, bi) -> int | None:
        kind = bi.get("kind")
        if kind == "lib_panic":
            return self._lower_panic(e)
        if kind == "lib_from_str":
            if len(e.args) != 1 or typ != "String":
                raise MirUnsupported("String::from_str", self.name, e)
            src_t = self.tf.expr_types.get(e.args[0].node_id)
            src = self.lower_expr(e.args[0])
            if src is None or src_t not in TEXT_TYPES:
                raise MirUnsupported("String::from_str operand", self.name, e)
            dest = self._temp("String", "_string", owned=True)
            self._emit(TextConvert(dest, src, src_t, "String"))
            return dest
        if kind == "lib_new":
            if typ != "String" or e.args:
                raise MirUnsupported("text new", self.name, e)
            dest = self._temp("String", "_string", owned=True)
            self._emit(Const(dest, "", "String"))
            return dest
        if kind == "lib_str_clone":
            if typ != "String" or len(e.args) != 1:
                raise MirUnsupported("text clone", self.name, e)
            src_t = self.tf.expr_types.get(e.args[0].node_id)
            src = self.lower_expr(e.args[0])
            if src is None or src_t not in TEXT_TYPES:
                raise MirUnsupported("text clone", self.name, e)
            dest = self._temp("String", "_clone", owned=True)
            self._emit(TextConvert(dest, src, src_t, "String"))
            return dest
        if kind == "lib_try":
            return self._lower_try(e, typ, bi)
        if kind == "lib_copy":
            raise MirUnsupported("copy of call result", self.name, e)
        raise MirUnsupported(f"builtin {kind!r}", self.name, e)

    def _lower_try(self, e: Call, typ: str | None, bi) -> int:
        if len(e.args) != 1 or typ is None:
            raise MirUnsupported("try expression", self.name, e)
        src_t = bi.get("receiver") or self.tf.expr_types.get(e.args[0].node_id)
        self._require_type(src_t, e)
        if src_t not in self.types.enums:
            raise MirUnsupported("try operand", self.name, e)
        res = self.lower_expr(e.args[0])
        if res is None or self._local_type(res) != src_t:
            raise MirUnsupported("try operand type", self.name, e)
        is_option = bool(bi.get("is_option"))
        ok_name = "Some" if is_option else "Ok"
        bad_name = "None" if is_option else "Err"
        try:
            ok_idx = self.types.variant_index(src_t, ok_name)
            bad_idx = self.types.variant_index(src_t, bad_name)
        except KeyError:
            raise MirUnsupported(f"try operand type {src_t!r}", self.name, e) from None
        if self.ret is None:
            raise MirUnsupported("try outside value-returning function", self.name, e)
        self._require_type(self.ret, e)
        if self.ret not in self.types.enums:
            raise MirUnsupported(f"try return type {self.ret!r}", self.name, e)
        try:
            dst_bad = self.types.variant_index(self.ret, bad_name)
        except KeyError:
            raise MirUnsupported(f"try return type {self.ret!r}", self.name, e) from None
        test = self._temp("bool", "_try_test")
        self._emit(EnumTest(test, res, src_t, ok_idx))
        ok_label = self._new_block("try_ok")
        fail_label = self._new_block("try_fail")
        self._terminate(Branch(test, ok_label, fail_label))
        self._switch(fail_label)
        owned_res = self._is_owned(res)
        if is_option:
            if owned_res:
                self._emit(Drop(res))
            fail_val = self._temp(self.ret, "_try_fail", owned=self.types.is_owned(self.ret))
            self._emit(MakeEnum(fail_val, self.ret, dst_bad, ()))
        else:
            src_payload = self.types.variant_types(src_t, bad_idx)
            dst_payload = self.types.variant_types(self.ret, dst_bad)
            if len(src_payload) != len(dst_payload):
                raise MirUnsupported("try error payload", self.name, e)
            args = []
            for j, (st, dt) in enumerate(zip(src_payload, dst_payload)):
                if st != dt:
                    raise MirUnsupported("try error payload type", self.name, e)
                val = self._temp(st, "_try_err", owned=owned_res and self.types.is_owned(st))
                self._emit(GetVariantField(val, res, src_t, bad_idx, j))
                if self.types.is_owned(dt):
                    val = self._as_owned_arg(val, dt)
                args.append(val)
            if owned_res:
                self._emit(ReleaseVariant(res, src_t, bad_idx, tuple(range(len(src_payload)))))
            fail_val = self._temp(self.ret, "_try_fail", owned=self.types.is_owned(self.ret))
            self._emit(MakeEnum(fail_val, self.ret, dst_bad, tuple(args)))
        self._finish_return(fail_val)
        if not self.terminated:
            raise MirUnsupported("try failure path did not leave", self.name, e)
        self._switch(ok_label)
        ok_payload = self.types.variant_types(src_t, ok_idx)
        if len(ok_payload) != 1 or ok_payload[0] != typ:
            raise MirUnsupported("try success type", self.name, e)
        owned_value = owned_res and self.types.is_owned(typ)
        value = self._temp(typ, "_try_ok", owned=owned_value)
        self._emit(GetVariantField(value, res, src_t, ok_idx, 0))
        if owned_res:
            self._emit(ReleaseVariant(res, src_t, ok_idx, (0,)))
        if self.types.is_owned(typ) and not self._is_owned(value):
            value = self._as_owned_arg(value, typ)
        return value

    def _lower_panic(self, e: Call) -> None:
        if len(e.args) != 1 or not isinstance(e.args[0], Lit) or type(e.args[0].value) is not str:
            raise MirUnsupported("panic with a non-literal text", self.name, e)
        self._terminate(Trap(f"panic: {e.args[0].value}"))
        return None

    def _lower_number_method(self, e: MethodCall, typ: str) -> int:
        if getattr(e, "receiver_inout", False):
            raise MirUnsupported(f"MethodCall .{e.name}", self.name, e)
        obj_t = self.tf.expr_types.get(e.obj.node_id)
        if obj_t not in NUMERIC_TYPES:
            raise MirUnsupported(f"MethodCall .{e.name}", self.name, e)
        expected = method_result(e.name, obj_t, 1 + len(e.args))
        if expected is None or typ != expected:
            raise MirUnsupported(f"MethodCall .{e.name}", self.name, e)
        obj = self.lower_expr(e.obj)
        if obj is None or self._local_type(obj) != obj_t:
            raise MirUnsupported(f"MethodCall .{e.name} receiver type", self.name, e)
        args = []
        for a in e.args:
            value = self.lower_expr(a)
            if value is None or self._local_type(value) != obj_t:
                raise MirUnsupported(f"MethodCall .{e.name} argument type", self.name, e)
            args.append(value)
        dest = self._temp(typ, "_method")
        self._emit(MirIntrinsic(dest, e.name, (obj, *args), obj_t, typ))
        return dest

    def _lower_call(self, e: Call) -> int | None:
        callee = self.tf.call_targets.get(e.node_id)
        if callee is None or callee not in self.owner.typed.functions:
            raise MirUnsupported(f"call to {e.name!r}", self.name, e)
        args: list[int | None] = []
        pending: list[tuple[int, int]] = []
        for index, a in enumerate(e.args):
            if isinstance(a, InOutArg):
                if not isinstance(a.expr, Var):
                    raise MirUnsupported(f"inout call target {type(a.expr).__name__}", self.name, a)
                target = self._target_local(a.expr, a)
                if not self.locals_by_id[target].mutable:
                    raise MirUnsupported("inout argument is not mutable", self.name, a)
                if self.types.is_owned(self._local_type(target)):
                    raise MirUnsupported("aggregate inout argument", self.name, a)
                args.append(None)
                pending.append((index, target))
            else:
                value = self.lower_expr(a)
                if value is None:
                    raise MirUnsupported("void call argument", self.name, a)
                args.append(value)
        # Scalar inout arguments are read only after every other argument expression has run.
        for index, target in pending:
            temp = self._temp(self._local_type(target), "_inout")
            self._emit(Copy(temp, target))
            args[index] = temp
        resolved_args = [value for value in args if value is not None]
        if len(resolved_args) != len(e.args):
            raise MirUnsupported("call argument count", self.name, e)
        ret = self.tf.expr_types.get(e.node_id)
        if ret == "void":
            ret = None
        elif ret is not None:
            self._require_type(ret, e)
        dest = None if ret is None else self._temp(
            ret, "_call", owned=self.types.is_owned(ret))
        inout = tuple(pending)
        self._emit(MirCall(dest, callee, tuple(resolved_args), ret, inout))
        self.pending.add(callee)
        return dest

    def build(self) -> MirFunction:
        self._setup_contracts()
        self._push_scope()
        try:
            self._lower_stmts(self.tf.ast.body)
            if not self.terminated:
                self._emit_one_scope(self.scopes[-1])
        finally:
            self._pop_scope()
        if self.ensure_label is not None:
            if not self.terminated:
                self._emit_param_cleanup()
                if not self.terminated:
                    self._terminate(Jump(self.ensure_label))
            self._lower_ensures()
        elif not self.terminated:
            self._emit_param_cleanup()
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
        return MirFunction(self.name, params, self.ret, tuple(self.locals), blocks, "entry",
                           self.tf.ast.node_id, tuple(self.param_modes))


class _Lowerer:
    def __init__(self, typed):
        self.typed = typed
        self.result: dict[str, MirFunction] = {}
        self.in_progress: set[str] = set()
        self.structs = tuple(
            StructDef(name, tuple((str(fn), str(ft)) for fn, ft in fields), typed.ends.get(name))
            for name, fields in typed.structs.items()
        )
        self.enums = tuple(
            EnumDef(name, tuple((str(vn), tuple(str(pt) for pt in payload)) for vn, payload in variants))
            for name, variants in typed.enums.items()
        )
        self.owning = frozenset(typed.owning_structs) | frozenset(typed.ends)
        self.types = TypeTable(self.structs, self.enums, self.owning)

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
        ret = _return_type(tf)
        if ret is not None and not self.types.is_supported(ret):
            raise MirUnsupported(f"return type {tf.ast.return_type!r}", name, tf.ast)
        self.in_progress.add(name)
        builder = _Builder(self, name, tf)
        fn = builder.build()
        self.result[name] = fn
        self.in_progress.discard(name)
        pending = set(builder.pending)
        drops: set[str] = set()
        local_types = builder.locals_by_id
        for block in fn.blocks:
            for instr in block.instructions:
                if isinstance(instr, (Drop, ReleaseVariant)):
                    self.types.collect_drops(local_types[instr.local].typ, drops)
        pending.update(drops)
        for callee in sorted(pending):
            self.ensure(callee)


def lower_program(typed, entries: str | Iterable[str]) -> MirProgram:
    """Lower one or more entry functions and all their reachable direct callees; verify the result."""
    names = (entries,) if isinstance(entries, str) else tuple(entries)
    if not names:
        raise MirUnsupported("no entry function")
    lowerer = _Lowerer(typed)
    for name in names:
        lowerer.ensure(name)
    program = MirProgram(tuple(lowerer.result.values()), lowerer.structs, lowerer.enums, lowerer.owning)
    verify_program(program)
    return program


def lower_function(typed, name: str) -> MirFunction:
    """Convenience for a single entry: lower and return that function (callees remain in program)."""
    return lower_program(typed, name).function(name)
