"""Lower typed Kaelo functions to Kaelo MIR.

The supported subset is intentionally explicit: integer, floating-point and boolean scalars;
text values with basic literal/copy/equality/length; structs, enums (including Option/Result) and
tuples; constructors, fields, tuple indexes, destructuring, one-level enum matches (nested patterns
are rewritten by sema), `??` and `?`; local mutation of fields/tuple indexes; value copies and
explicit ownership moves/drops (including user `drop` methods on structs); direct calls, scalar
inout parameters, contracts, `defer`/`unsafe`, loops, numeric methods and scalar matches,
collections/text/closures/function pointers, and sequential reference lowering of parallel loops,
parallel scopes, `Mutex`/`lock`, atomics and `@gpu` functions.  Interfaces, channels, arenas, FFI
pointers/extern calls and host libraries raise `MirUnsupported` instead of being approximated.
"""
from __future__ import annotations

from typing import Iterable
from types import SimpleNamespace
from collections import ChainMap

from dataclasses import dataclass, field, replace

from core.layout import FLOAT_TYPES, INT_TYPES
from core.types import is_shared
from core.tree import (
    AssignStmt, Binary, BlockExpr, BoolOp, BreakStmt, Call, Cast, ClosureExpr, Compare,
    CompoundAssignStmt, ContinueStmt, DeferStmt, EnumInit, ExprStmt, Field, ForStmt, Function,
    IfExpr, IfStmt, Implies, InOutArg, Index, LetStmt, Lit, LockStmt, Match, MethodCall, OldExpr,
    Param, ParallelForStmt, ParallelScopeStmt, Quantifier, RangeExpr, ReturnStmt, StructLit,
    TupleIndex, TupleLetStmt, TupleLit, Unary, UnsafeStmt, Var, WhileStmt, walk,
)
from core.decisions import ensure_id, require_id, structural_slots
from core.ops import mir_move_operands, mir_required_moved
from sema.common import int_range
from mir.aggregates import TypeTable
from mir.bounds_proof import filter_proven_evidence, static_guard_evidence
from mir.builtins import DESTRUCTIVE_KINDS, SUPPORTED_KINDS as BUILTIN_KINDS
from mir.ir import (
    Alias, Binary as MirBinary, Block, Branch, Builtin, Call as MirCall, Cast as MirCast,
    Compare as MirCompare, Const, Copy, Drop, EnumDef, EnumTest, Forget, FnRef, GetField, GetTuple,
    GetVariantField,
    Intrinsic as MirIntrinsic, Invoke, Jump, Local, MakeEnum, MakeStruct, MakeTuple, MirFunction, MirProgram,
    MirSignature, MirUnsupported, MirVerifyError, Move, ReleaseVariant, Return, SCALAR_TYPES, StructDef, TEXT_TYPES, TextConvert,
    TextEqual, TextLength, Trap, TrapText, Unary as MirUnary, Unreachable,
)
from mir.scalars import COMPARE_OPS, FLOAT_BINARY_OPS, INT_BINARY_OPS, method_result, to_f32
from mir.verify import verify_function, verify_program

NUMERIC_TYPES = INT_TYPES | FLOAT_TYPES


@dataclass
class _Scope:
    defers: list = field(default_factory=list)
    owned: list[int] = field(default_factory=list)
    finish: list = field(default_factory=list)  # lock write-backs run after defers and drops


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
        self.block_returns: list[tuple[int, int, str, str]] = []  # block scope depth, out local, type, join label
        self.boxed_captures: dict[int, str] = {}  # capture decl -> value type; decl_local holds a Vec box
        self.check_evidence: dict[int, tuple[tuple[str, object], ...]] = {}
        self.pending: set[str] = set()
        self.old_locals: dict[int, int] = {}
        self.contract_snapshots: list[int] = []
        self.site: int | None = None  # enclosing statement node id for Copy/Move sites
        self.in_old = 0
        self.ensure_label: str | None = None
        self.result_local: int | None = None
        self.scopes: list[_Scope] = []
        self.param_owned: list[int] = []
        self.param_modes: list[str] = []
        self._contract_slots: dict[int, str] | None = None
        policy = getattr(owner, "contract_policy", None) or {}
        fn_policy = policy.get(name) or {}
        self.require_indices = self._selected_clauses(self.tf.ast.requires,
                                                       fn_policy.get("requires"))
        self.ensure_indices = self._selected_clauses(self.tf.ast.ensures,
                                                     fn_policy.get("ensures"))
        self._switch(self._new_block("entry"))
        self._declare_params()

    @staticmethod
    def _selected_clauses(clauses, allowed) -> tuple[int, ...]:
        """Contract indices emitted by this lowering; None means all clauses."""
        if allowed is None:
            return tuple(range(len(clauses)))
        chosen = set(allowed)
        return tuple(i for i in range(len(clauses)) if i in chosen)

    def _obligation_slots(self) -> dict[int, str]:
        if self._contract_slots is None:
            self._contract_slots = structural_slots(self.tf)
        return self._contract_slots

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
        if self.site is not None and isinstance(instr, (Copy, Move)) and instr.site is None:
            instr = (Copy(instr.dest, instr.source, self.site) if isinstance(instr, Copy)
                     else Move(instr.dest, instr.source, self.site))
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
                    if isinstance(term, (Trap, TrapText)):
                        return True
                    raise MirUnsupported("exit inside defer block", self.name)
                if self._emit_one_scope(self.scopes[-1]):
                    return True
            finally:
                self._pop_scope()
        return False

    def _emit_one_scope(self, scope: _Scope) -> bool:
        if self.terminated:
            return isinstance(self.blocks[self.cur][1], (Trap, TrapText))
        if scope.defers and self._emit_defer_bodies(scope.defers):
            return True
        for lid in reversed(scope.owned):
            if self.terminated:
                return isinstance(self.blocks[self.cur][1], (Trap, TrapText))
            self._emit(Drop(lid))
        for action in reversed(scope.finish):
            if self.terminated:
                return isinstance(self.blocks[self.cur][1], (Trap, TrapText))
            action(self)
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

    def _index_evidence(self, node_id: int) -> tuple[tuple[str, object], ...]:
        found = self.check_evidence.get(node_id)
        if found is not None:
            return found
        if node_id in getattr(self.tf, "bounds_proven", ()):
            raw = getattr(self.tf, "bounds_evidence", {}).get(node_id, {})
            facts = {"status": "proven_sema", "rule": "loop_range_bounds"}
            facts.update({str(k): v for k, v in raw.items()})
        else:
            facts = {"status": "unproven", "rule": "none", "reason": "no_sema_bounds_rule"}
        pairs = tuple((key, facts[key]) for key in sorted(facts))
        self.check_evidence[node_id] = pairs
        return pairs

    def _index_meta(self, step) -> tuple[tuple[str, object], ...]:
        node_id = step[4] if len(step) > 4 else None
        if node_id is None:
            return (("internal", True),)
        self._index_evidence(node_id)
        return (("check_site", node_id),)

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
        if self.types.vec_elem(typ) is not None:
            self._emit(Builtin(dest, "vec_new", (), typ, False, (), (("has_capacity", False),)))
            return
        if (ap := self.types.array_parts(typ)) is not None:
            items = []
            for _ in range(ap[1]):
                lid = self._temp(ap[0], "_dflt", owned=self.types.is_owned(ap[0]))
                self._emit_default(lid, ap[0], node)
                items.append(lid)
            args = tuple(items)
            self._emit(Builtin(dest, "array_of", args, typ, False,
                               self._required_moved("array_of", args),
                               (("elem", ap[0]), ("len", ap[1]))))
            return
        if self.types.map_parts(typ) is not None:
            self._emit(Builtin(dest, "lib_map_new", (), typ, False, (), ()))
            return
        if self.types.set_elem(typ) is not None:
            self._emit(Builtin(dest, "lib_set_new", (), typ, False, (), ()))
            return
        if typ in ("AtomicI64", "AtomicBool"):
            init = self._temp(typ, "_dflt")
            self._emit(Const(init, 0 if typ == "AtomicI64" else False, "i64" if typ == "AtomicI64" else "bool"))
            self._emit(Builtin(dest, "lib_atomic_new", (init,), typ, False, (), ()))
            return
        if (inner := self.types.mutex_inner(typ)) is not None:
            init = self._temp(inner, "_dflt", owned=self.types.is_owned(inner))
            self._emit_default(init, inner, node)
            args = (init,)
            self._emit(Builtin(dest, "lib_mutex_new", args, typ, False,
                               self._required_moved("lib_mutex_new", args), ()))
            return
        raise MirUnsupported(f"default value of type {typ!r}", self.name, node)

    def _transfer(self, dest: int, source: int) -> None:
        if dest == source:
            return
        if self.locals_by_id[source].owned:
            self._emit(Move(dest, source))
        else:
            self._emit(Copy(dest, source))

    def _meta_of(self, bi, extra: dict | None = None) -> tuple[tuple[str, object], ...]:
        out: dict[str, object] = {}
        for key, value in (bi or {}).items():
            if key in ("kind", "receiver", "params", "lent_key"):
                continue
            if value is None or isinstance(value, (str, int, bool)):
                out[key] = value
            elif isinstance(value, tuple) and all(isinstance(x, (str, int, bool)) for x in value):
                out[key] = value
        for key, value in (extra or {}).items():
            if value is not None:
                out[key] = value
        return tuple(sorted(out.items()))

    def _clone_local(self, source: int, typ: str, stem: str = "_clone") -> int:
        dest = self._temp(typ, stem, owned=self.types.is_owned(typ))
        self._emit(Builtin(dest, "__clone", (source,), typ, True, (), ()))
        return dest

    def _required_moved(self, kind: str, args) -> tuple[int, ...]:
        """The exact `moved` metadata for locals already prepared for `kind`, from core.ops."""
        return mir_required_moved(kind, tuple(self.types.is_owned(self._local_type(a)) for a in args))

    def _builtin_moved(self, kind: str, has_receiver: bool, full_args: list[int],
                       arg_types: list[str], bi) -> list[int]:
        rel = mir_move_operands(kind, len(full_args))
        for index in rel:
            if not 0 <= index < len(full_args):
                continue
            if not self.types.is_owned(arg_types[index]):
                continue
            arg = full_args[index]
            if not self._is_owned(arg):
                cloned = self._clone_local(arg, arg_types[index], "_moved")
                full_args[index] = cloned
        return list(self._required_moved(kind, full_args))

    def _emit_generic_builtin(self, kind: str, receiver, arg_exprs, result_typ: str | None,
                              bi=None, *, has_receiver: bool | None = None,
                              meta_extra: dict | None = None, moved_override=None,
                              result_owned: bool | None = None) -> int | None:
        if kind not in BUILTIN_KINDS:
            raise MirUnsupported(f"builtin {kind!r}", self.name, receiver)
        if has_receiver is None:
            has_receiver = receiver is not None
        full_args: list[int] = []
        arg_types: list[str] = []
        if has_receiver:
            if receiver is None:
                raise MirUnsupported(f"builtin {kind!r} needs a receiver", self.name, receiver)
            recv = self.lower_expr(receiver) if self.in_old else self._lower_alias(receiver)
            if recv is None:
                raise MirUnsupported(f"void receiver for builtin {kind!r}", self.name, receiver)
            full_args.append(recv)
            arg_types.append(self._local_type(recv))
        for arg in arg_exprs or ():
            if isinstance(arg, InOutArg):
                raise MirUnsupported(f"inout argument to builtin {kind!r}", self.name, arg)
            value = self.lower_expr(arg)
            if value is None:
                raise MirUnsupported(f"void argument to builtin {kind!r}", self.name, arg)
            full_args.append(value)
            arg_types.append(self._local_type(value))
        moved = (self._builtin_moved(kind, has_receiver, full_args, arg_types, bi)
                 if moved_override is None else list(moved_override))
        if result_typ == "void":
            result_typ = None
        if result_typ is not None:
            self._require_type(result_typ, receiver)
        if result_typ is None:
            dest = None
        else:
            owned = self.types.is_owned(result_typ) if result_owned is None else result_owned
            dest = self._temp(result_typ, "_builtin", owned=owned)
        self._emit(Builtin(dest, kind, tuple(full_args), result_typ, has_receiver,
                           tuple(moved), self._meta_of(bi, meta_extra)))
        return dest

    def _finish_return(self, value_local: int | None, site: int | None = None) -> None:
        if self.ensure_label is None:
            if value_local is None:
                if self._emit_return_cleanup():
                    return
                self._terminate(Return(None, site))
                return
            typ = self._local_type(value_local)
            slot = self._new_local("_ret", typ, False, "temp", None, owned=self.types.is_owned(typ))
            self._transfer(slot, value_local)
            if self._emit_return_cleanup():
                return
            self._terminate(Return(slot, site))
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

    def _lower_clauses(self, kind: str) -> None:
        clauses = self.tf.ast.requires if kind == "require" else self.tf.ast.ensures
        texts = self.tf.requires if kind == "require" else self.tf.ensures
        indices = self.require_indices if kind == "require" else self.ensure_indices
        slots = self._obligation_slots()
        canonical = self.tf.canonical_name or self.tf.ast.name
        for idx in indices:
            clause = clauses[idx]
            text = texts[idx]
            value = self.lower_expr(clause)
            if value is None or self.terminated or self._local_type(value) != "bool":
                raise MirUnsupported(f"{kind} clause", self.name, clause)
            ok = self._new_block(f"{kind}_ok")
            failed = self._new_block(f"{kind}_fail")
            self._terminate(Branch(value, ok, failed))
            self._switch(failed)
            slot = slots.get(clause.node_id, f"{kind}s/[{idx}]")
            if kind == "require":
                oid = require_id(canonical, idx, text, slot)
            else:
                all_texts = self.tf.ensures
                occurrence = sum(1 for t in all_texts[:idx] if t == text)
                oid = ensure_id(canonical, occurrence, text)
            self._terminate(Trap(f"'{kind} {text}' does not hold in '{self.tf.ast.name}'",
                                 site=clause.node_id, obligation_id=oid))
            self._switch(ok)

    def _setup_contracts(self) -> None:
        if not self.require_indices and not self.ensure_indices:
            return
        if self.ensure_indices:
            self.ensure_label = self._new_block("ensure")
            if self.ret is not None:
                rid = self.tf.result_decl_id
                if rid is None:
                    raise MirUnsupported("ensure without result local", self.name, self.tf.ast)
                self.result_local = self._new_local("result", self.ret, True, "let", self.tf.ast.node_id,
                                                    owned=self.types.is_owned(self.ret))
                self.decl_local[rid] = self.result_local
                self._emit_default(self.result_local, self.ret, self.tf.ast)
        self._lower_clauses("require")
        if self.ensure_indices:
            from sema.owners.snapshots import plan_contract_snapshots
            clauses = tuple(self.tf.ast.ensures[i] for i in self.ensure_indices)
            plan = plan_contract_snapshots(self.tf, clauses)
            params = {p.node_id: p for p in self.tf.ast.params}
            for decl in plan.roots:
                p = params[decl]
                parameter = self.decl_local[decl]
                ptype = self._local_type(parameter)
                elem = self.types.slice_elem(ptype)
                owned = self.types.is_owned(ptype)
                if elem is not None:
                    snapshot = self._new_local(f"_old_{p.name}", ptype, False, "temp", p.node_id)
                    vec_typ = f"Vec[{elem}]"
                    buf = self._new_local(f"_old_{p.name}_buf", vec_typ, False, "temp", p.node_id, owned=True)
                    self._emit(Builtin(buf, "vec_new", (), vec_typ, False, (), (("has_capacity", False),)))
                    self._emit(Builtin(None, "vec_extend_from_slice", (buf, parameter), None, True, (), ()))
                    self._emit(Builtin(snapshot, "slice_view", (buf,), ptype, True, (), (("full", True), ("elem", elem))))
                    self.contract_snapshots.append(buf)
                elif owned and not is_shared(ptype) and ptype != "Arena":
                    # Deep snapshot: old() must not see later in-place changes of containers/structs.
                    snapshot = self._new_local(f"_old_{p.name}", ptype, False, "temp", p.node_id, owned=True)
                    self._emit(Builtin(snapshot, "__clone", (parameter,), ptype, True, (), ()))
                    self.contract_snapshots.append(snapshot)
                else:
                    snapshot = self._new_local(f"_old_{p.name}", ptype, False, "temp", p.node_id)
                    self._emit(Copy(snapshot, parameter))
                self.old_locals[p.node_id] = snapshot

    def _lower_ensures(self) -> None:
        if self.ensure_label is None:
            raise MirUnsupported("ensure without block", self.name, self.tf.ast)
        self._switch(self.ensure_label)
        self._lower_clauses("ensure")
        for lid in reversed(self.contract_snapshots):
            if self.terminated:
                break
            self._emit(Drop(lid))
        if self.terminated:
            return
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
        before = self.site
        self.site = s.node_id
        try:
            self._lower_stmt_body(s)
        finally:
            self.site = before

    def _lower_stmt_body(self, s) -> None:
        if isinstance(s, LetStmt):
            typ = self.tf.decl_types.get(s.node_id, self.tf.expr_types.get(s.value.node_id))
            self._require_type(typ, s)
            value = self.lower_expr(s.value)
            if value is None:
                raise MirUnsupported("let of a void expression", self.name, s)
            if self._local_type(value) != typ:
                raise MirUnsupported("let binding type mismatch", self.name, s)
            owned = self.types.is_owned(typ) and not s.lent
            lid = self._new_local(s.name, typ, s.mutable, "let", s.node_id, owned=owned)
            if owned:
                self.scopes[-1].owned.append(lid)
            if s.lent:
                self._emit(Copy(lid, value))
            else:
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
            root, steps = self._place(s.target, s)
            if not self.locals_by_id[root].mutable:
                raise MirUnsupported("compound assignment to an immutable local", self.name, s)
            typ = self._place_type(root, steps)
            if typ in FLOAT_TYPES:
                if s.op not in FLOAT_BINARY_OPS:
                    raise MirUnsupported(f"compound assignment {s.op!r} on {typ}", self.name, s)
            elif typ not in INT_TYPES or s.op not in INT_BINARY_OPS:
                raise MirUnsupported(f"compound assignment {s.op!r} on {typ}", self.name, s)
            old_value, old_type = self._read_steps(root, steps)
            old = self._temp(old_type, "_compound_old")
            self._emit(Copy(old, old_value))
            rhs = self.lower_expr(s.value)
            if rhs is None or self._local_type(rhs) != typ:
                raise MirUnsupported("compound assignment operand type mismatch", self.name, s)
            dst = self._temp(typ, "_compound")
            self._emit(MirBinary(dst, s.op, old, rhs, typ, s.node_id))
            self._write_steps(root, steps, dst, s)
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
        if isinstance(s, LockStmt):
            self._lower_lock(s)
            return
        if isinstance(s, ParallelForStmt):
            self._lower_parallel_for(s)
            return
        if isinstance(s, ParallelScopeStmt):
            self._lower_parallel_scope(s)
            return
        if isinstance(s, ReturnStmt):
            if self.block_returns:
                block_scope, out, out_t, join = self.block_returns[-1]
                if s.value is None:
                    raise MirUnsupported("bare return inside a value block expression", self.name, s)
                value = self.lower_expr(s.value)
                if value is None or self._local_type(value) != out_t:
                    raise MirUnsupported("block return type mismatch", self.name, s)
                self._assign_block_out(out, value, out_t)
                if not self._emit_scope_cleanup(block_scope):
                    self._terminate(Jump(join))
                self._switch(self._new_block("dead_after_block_return"))
                return
            if s.value is None:
                if self.ret is not None:
                    raise MirUnsupported("return without value in non-void function", self.name, s)
                self._finish_return(None, s.node_id)
                return
            if self.ret is None:
                raise MirUnsupported("return with value in void function", self.name, s)
            value = self.lower_expr(s.value)
            if value is None or self._local_type(value) != self.ret:
                raise MirUnsupported("return value type mismatch", self.name, s)
            self._finish_return(value, s.node_id)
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
        if info is not None and info.get("kind") == "split_at":
            self._lower_split_at(s, info)
            return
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

    def _lower_split_at(self, s: TupleLetStmt, info) -> None:
        rhs = s.value
        if not isinstance(rhs, Call) or len(rhs.args) != 2:
            raise MirUnsupported("split_at call", self.name, s)
        base_arg, mid_arg = rhs.args
        base_expr = base_arg.expr if isinstance(base_arg, InOutArg) else base_arg
        base = self._lower_alias(base_expr)
        if base is None:
            raise MirUnsupported("split_at base", self.name, s)
        base_type = self._local_type(base)
        mid = self.lower_expr(mid_arg)
        if mid is None or self._local_type(mid) not in INT_TYPES:
            raise MirUnsupported("split_at position", self.name, s)
        size = self._temp("usize", "_split_len")
        self._emit(Builtin(size, "lib_len", (base,), "usize", True, (), ()))
        zero = self._const(0, "usize", s)
        elem = info.get("elem") or self.types.slice_elem(base_type) or self.types.list_elem(base_type) or "u8"
        slice_type = f"Slice[{elem}]"
        self._require_type(slice_type, s)
        left = self._new_local(s.names[0], slice_type, True, "let", info.get("left_decl"),
                               owned=False)
        right = self._new_local(s.names[1] if len(s.names) > 1 else "_", slice_type, True, "let",
                                info.get("right_decl"), owned=False)
        self._emit(Builtin(left, "slice_view", (base, zero, mid), slice_type, True, (), (("full", False),)))
        self._emit(Builtin(right, "slice_view", (base, mid, size), slice_type, True, (), (("full", False),)))
        if info.get("left_decl") is not None:
            self.decl_local[info["left_decl"]] = left
        if info.get("right_decl") is not None:
            self.decl_local[info["right_decl"]] = right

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

    def _index_result_type(self, base_typ: str, index_typ: str, node) -> str:
        if (elem := self.types.vec_elem(base_typ)) is not None or (elem := self.types.slice_elem(base_typ)) is not None:
            if index_typ not in INT_TYPES:
                raise MirUnsupported(f"index type {index_typ} for {base_typ}", self.name, node)
            return elem
        if (parts := self.types.array_parts(base_typ)) is not None:
            if index_typ not in INT_TYPES:
                raise MirUnsupported(f"index type {index_typ} for {base_typ}", self.name, node)
            return parts[0]
        if (mp := self.types.map_parts(base_typ)) is not None:
            return mp[1]
        if base_typ in TEXT_TYPES:
            if index_typ not in INT_TYPES:
                raise MirUnsupported(f"index type {index_typ} for {base_typ}", self.name, node)
            return "u8"
        raise MirUnsupported(f"indexing a value of type {base_typ}", self.name, node)

    def _place(self, target, node):
        """(root local, steps) for a variable, field, tuple index or collection index place."""
        if isinstance(target, Var):
            decl = self.tf.resolved.get(target.node_id)
            if decl in self.boxed_captures:
                box = self._target_local(target, node)
                zero = self._const(0, "usize", node)
                return box, [("index", zero, self.boxed_captures[decl], self._local_type(box))]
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
        if isinstance(target, Index):
            root, steps = self._place(target.obj, node)
            base = self._place_type(root, steps)
            self._require_type(base, target)
            idx = self.lower_expr(target.index)
            if idx is None:
                raise MirUnsupported("void index expression", self.name, target)
            idx_t = self._local_type(idx)
            res = self._index_result_type(base, idx_t, target)
            declared = self.tf.expr_types.get(target.node_id)
            if declared is not None and declared != res:
                raise MirUnsupported(f"index result type {declared!r} differs from {res!r}", self.name, target)
            bi = self.tf.builtin_calls.get(target.node_id, {})
            slot = bi.get("kind") == "map_slot" and self.types.map_parts(base) is not None
            return root, steps + [("slot" if slot else "index", idx, res, base, target.node_id)]
        raise MirUnsupported(f"assignment target {type(target).__name__}", self.name, node)

    def _place_type(self, root: int, steps) -> str:
        return steps[-1][2] if steps else self._local_type(root)

    def _read_steps(self, root: int, steps):
        cur = root
        cur_typ = self._local_type(root)
        for step in steps:
            kind = step[0]
            if kind in ("field", "tuple"):
                res_typ = step[2]
                nxt = self._temp(res_typ, "_place_read")
                if kind == "field":
                    self._emit(GetField(nxt, cur, cur_typ, step[1]))
                else:
                    self._emit(GetTuple(nxt, cur, step[1]))
            else:
                idx, res_typ = step[1], step[2]
                nxt = self._temp(res_typ, "_place_read")
                read_kind = "map_slot" if kind == "slot" else "__getitem"
                meta = self._index_meta(step) if kind == "index" else ()
                self._emit(Builtin(nxt, read_kind, (cur, idx), res_typ, True, (), meta))
            cur, cur_typ = nxt, res_typ
        return cur, cur_typ

    def _read_place(self, target, node) -> int:
        root, steps = self._place(target, node)
        cur, cur_typ = self._read_steps(root, steps)
        snap = self._temp(cur_typ, "_place_old")
        self._emit(Copy(snap, cur))
        return snap

    def _as_owned_arg(self, lid: int, typ: str) -> int:
        if self.types.is_owned(typ) and not self.locals_by_id[lid].owned:
            return self._clone_local(lid, typ, "_own_copy")
        return lid

    def _update_steps(self, src: int, src_typ: str, steps, level: int, value: int,
                      destroy_leaf: bool = True) -> int:
        step = steps[level]
        kind = step[0]
        leaf = level + 1 == len(steps)
        if kind in ("index", "slot"):
            idx = step[1]
            res_typ = step[2]
            read_kind = "map_slot" if kind == "slot" else "__getitem"
            meta = self._index_meta(step) if kind == "index" else ()
            if leaf:
                if destroy_leaf and self.types.is_owned(res_typ):
                    old = self._temp(res_typ, "_old_elem", owned=True)
                    self._emit(Builtin(old, read_kind, (src, idx), res_typ, True, (), meta))
                    self._emit(Drop(old))
                new_child = self._as_owned_arg(value, res_typ)
            else:
                old_child = self._temp(res_typ, "_old_child")
                self._emit(Builtin(old_child, read_kind, (src, idx), res_typ, True, (), meta))
                new_child = self._update_steps(old_child, res_typ, steps, level + 1, value,
                                               destroy_leaf)
            if self.types.is_owned(res_typ):
                new_child = self._as_owned_arg(new_child, res_typ)
            args = (src, idx, new_child)
            moved = self._required_moved("__setitem", args)
            if self.types.slice_elem(src_typ) is not None:
                # A slice is a view: writing through it changes the backer, not the slice local.
                self._emit(Builtin(None, "__setitem", args, None, True, moved, meta))
                return None
            out = self._temp(src_typ, "_set_elem", owned=self.types.is_owned(src_typ))
            self._emit(Builtin(out, "__setitem", args, src_typ, True, moved, meta))
            return out
        index = step[1]
        res_typ = step[2]
        if leaf:
            if destroy_leaf and self.types.is_owned(res_typ):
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
            new_child = self._update_steps(old_child, res_typ, steps, level + 1, value,
                                           destroy_leaf)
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

    def _write_steps(self, root: int, steps, value: int, node, destroy_leaf: bool = True) -> None:
        lic = self.locals_by_id[root]
        root_typ = lic.typ
        slice_view = bool(steps) and self.types.slice_elem(root_typ) is not None
        if not lic.mutable and not slice_view:
            raise MirUnsupported("assignment to an immutable local", self.name, node)
        if not steps:
            if self._local_type(value) != root_typ:
                raise MirUnsupported("assignment type mismatch", self.name, node)
            if self.types.is_owned(root_typ):
                if lic.owned:
                    self._emit(Drop(root))
                elif lic.kind == "param" and lic.mutable:
                    old = self._temp(root_typ, "_old_param", owned=True)
                    self._emit(Move(old, root))
                    self._emit(Drop(old))
                value = self._as_owned_arg(value, root_typ)
                self._transfer(root, value)
            else:
                self._emit(Copy(root, value))
            return
        if self._local_type(value) != steps[-1][2]:
            raise MirUnsupported("assignment type mismatch", self.name, node)
        new_root = self._update_steps(root, root_typ, steps, 0, value, destroy_leaf)
        if slice_view:
            return
        if self.types.is_owned(root_typ):
            new_root = self._as_owned_arg(new_root, root_typ)
            self._emit(Move(root, new_root))
        else:
            self._emit(Copy(root, new_root))

    def _write_place(self, target, value: int, node) -> None:
        root, steps = self._place(target, node)
        self._write_steps(root, steps, value, node)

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

    def _lower_collection_for(self, s: ForStmt, it) -> None:
        if s.second is not None or s.pair or s.inout:
            raise MirUnsupported("for-loop form", self.name, s)
        iter_t = self.tf.expr_types.get(it.node_id)
        self._require_type(iter_t, s)
        if not (iter_t in TEXT_TYPES or self.types.vec_elem(iter_t) is not None
                or self.types.slice_elem(iter_t) is not None
                or self.types.array_parts(iter_t) is not None
                or self.types.map_parts(iter_t) is not None
                or self.types.set_elem(iter_t) is not None):
            raise MirUnsupported(f"for loop over {iter_t}", self.name, s)
        elem_t = self.tf.loop_var_types.get(s.node_id, self.tf.decl_types.get(s.node_id))
        self._require_type(elem_t, s)
        iterable = self.lower_expr(it)
        if iterable is None or self._local_type(iterable) != iter_t:
            raise MirUnsupported("for iterable type", self.name, s)
        length = self._temp("usize", "_iter_len")
        self._emit(Builtin(length, "lib_len", (iterable,), "usize", True, (), ()))
        index = self._new_local("_iter_i", "usize", True, "temp", s.node_id)
        self._emit(Const(index, 0, "usize"))
        loop_local = self._new_local(s.var, elem_t, True, "let", s.node_id, owned=False)
        self.decl_local[s.node_id] = loop_local
        cond_label = self._new_block("for_cond")
        step_label = self._new_block("for_step")
        body_label = self._new_block("for_body")
        exit_label = self._new_block("for_end")
        self._terminate(Jump(cond_label))
        self._switch(cond_label)
        cmp = self._temp("bool", "_for_cmp")
        self._emit(MirCompare(cmp, "<", index, length, "usize"))
        self._terminate(Branch(cmp, body_label, exit_label))
        self._switch(step_label)
        one = self._const(1, "usize", s)
        step = self._temp("usize", "_for_step")
        self._emit(MirBinary(step, "+", index, one, "usize", s.node_id))
        self._emit(Copy(index, step))
        self._terminate(Jump(cond_label))
        self._switch(body_label)
        self._emit(Builtin(loop_local, "__iter_item", (iterable, index), elem_t, True, (), ()))
        self.loop_stack.append((s.label, exit_label, step_label, len(self.scopes)))
        self._lower_scope(s.body)
        self.loop_stack.pop()
        if not self.terminated:
            self._terminate(Jump(step_label))
        self._switch(exit_label)

    def _lower_for(self, s: ForStmt) -> None:
        it = s.iterable
        if not isinstance(it, RangeExpr):
            self._lower_collection_for(s, it)
            return
        if s.second is not None or s.pair or s.inout or s.mutable:
            raise MirUnsupported("for-loop form", self.name, s)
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
        self._emit(MirBinary(step, "+", loop_local, one, typ, s.node_id))
        self._emit(Copy(loop_local, step))
        self._terminate(Jump(cond_label))
        self._switch(body_label)
        self.loop_stack.append((s.label, exit_label, step_label, len(self.scopes)))
        self._lower_scope(s.body)
        self.loop_stack.pop()
        if not self.terminated:
            self._terminate(Jump(step_label))
        self._switch(exit_label)

    def _lower_lock(self, s: LockStmt) -> None:
        mt = self.tf.expr_types.get(s.mutex.node_id)
        if self.types.mutex_inner(mt) is None:
            raise MirUnsupported(f"lock on {mt!r}", self.name, s)
        inner_t = self.tf.decl_types.get(s.node_id) or self.types.mutex_inner(mt)
        self._require_type(inner_t, s)
        mutex_local = self.lower_expr(s.mutex)
        if mutex_local is None or self._local_type(mutex_local) != mt:
            raise MirUnsupported("lock mutex expression", self.name, s)
        x = self._new_local(s.name, inner_t, True, "let", s.node_id, owned=False)
        self._emit(Builtin(x, "mutex_get", (mutex_local,), inner_t, True, (), ()))
        self.decl_local[s.node_id] = x

        def finish(builder, local_mutex=mutex_local, local_x=x):
            builder._emit(Builtin(None, "mutex_set", (local_mutex, local_x), None, True, (), ()))

        self._push_scope()
        try:
            self.scopes[-1].finish.append(finish)
            self._lower_stmts(s.body)
            if not self.terminated:
                self._emit_one_scope(self.scopes[-1])
        finally:
            self._pop_scope()

    def _lower_parallel_for(self, s: ParallelForStmt) -> None:
        it = s.iterable
        if not isinstance(it, RangeExpr):
            raise MirUnsupported("parallel for over a non-range iterable", self.name, s)
        typ = self.tf.loop_var_types.get(s.node_id, "usize")
        _require_scalar(typ, self.name, s)
        if typ not in INT_TYPES:
            raise MirUnsupported(f"parallel range loop variable type {typ}", self.name, s)
        start = self.lower_expr(it.start)
        end = self.lower_expr(it.end)
        if start is None or end is None:
            raise MirUnsupported("parallel range bound", self.name, s)
        if self._local_type(start) != typ or self._local_type(end) != typ:
            raise MirUnsupported("parallel range bound type mismatch", self.name, s)
        if s.threads is not None:
            threads = self.lower_expr(s.threads)
            if threads is None or self._local_type(threads) != "usize":
                raise MirUnsupported("parallel for thread count", self.name, s)
            zero = self._const(0, "usize", s)
            bad = self._temp("bool", "_threads_zero")
            self._emit(MirCompare(bad, "==", threads, zero, "usize"))
            fail_label = self._new_block("threads_fail")
            ok_label = self._new_block("threads_ok")
            self._terminate(Branch(bad, fail_label, ok_label))
            self._switch(fail_label)
            self._terminate(Trap("the number of threads is 1 or more"))
            self._switch(ok_label)
        # Execution is sequential in the reference interpreter: sema guarantees no data races.
        loop_local = self._new_local(s.var, typ, True, "let", s.node_id)
        self._emit(Copy(loop_local, start))
        self.decl_local[s.node_id] = loop_local
        cond_label = self._new_block("par_cond")
        step_label = self._new_block("par_step")
        body_label = self._new_block("par_body")
        exit_label = self._new_block("par_end")
        self._terminate(Jump(cond_label))
        self._switch(cond_label)
        cmp = self._temp("bool", "_par_cmp")
        self._emit(MirCompare(cmp, "<=" if it.inclusive else "<", loop_local, end, typ))
        self._terminate(Branch(cmp, body_label, exit_label))
        self._switch(step_label)
        if it.inclusive:
            done = self._temp("bool", "_par_done")
            self._emit(MirCompare(done, "==", loop_local, end, typ))
            advance = self._new_block("par_advance")
            self._terminate(Branch(done, exit_label, advance))
            self._switch(advance)
        one = self._const(1, typ, s)
        step = self._temp(typ, "_par_step")
        self._emit(MirBinary(step, "+", loop_local, one, typ, s.node_id))
        self._emit(Copy(loop_local, step))
        self._terminate(Jump(cond_label))
        self._switch(body_label)
        self.loop_stack.append((None, exit_label, step_label, len(self.scopes)))
        self._lower_scope(s.body)
        self.loop_stack.pop()
        if not self.terminated:
            self._terminate(Jump(step_label))
        self._switch(exit_label)

    def _lower_parallel_scope(self, s: ParallelScopeStmt) -> None:
        # Sequential in the reference interpreter; sema rejects data races between branches.
        for branch in s.branches:
            if self.terminated:
                break
            self._lower_scope(branch.body)

    # ---- expressions ----

    def _lower_quantifier(self, e: Quantifier, typ: str | None) -> int:
        if e.kind not in ("forall", "exists") or typ != "bool":
            raise MirUnsupported("Quantifier", self.name, e)
        if not isinstance(e.iterable, RangeExpr):
            return self._lower_collection_quantifier(e)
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
        self._emit(MirBinary(step, "+", loop_local, one, elem_t, e.node_id))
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

    def _lower_collection_quantifier(self, e: Quantifier) -> int:
        it = e.iterable
        it_t = self.tf.expr_types.get(it.node_id)
        self._require_type(it_t, e)
        elem_t = (self.types.slice_elem(it_t) or self.types.vec_elem(it_t)
                  or (self.types.array_parts(it_t) or (None,))[0]
                  or (it_t if it_t in TEXT_TYPES else None))
        if elem_t is None:
            raise MirUnsupported(f"Quantifier over {it_t}", self.name, e)
        self._require_type(elem_t, e)
        iterable = self.lower_expr(it)
        if iterable is None or self._local_type(iterable) != it_t:
            raise MirUnsupported("Quantifier iterable type", self.name, e)
        length = self._temp("usize", "_quant_len")
        self._emit(Builtin(length, "lib_len", (iterable,), "usize", True, (), ()))
        index = self._new_local("_quant_i", "usize", True, "temp", e.node_id)
        self._emit(Const(index, 0, "usize"))
        loop_local = self._new_local(e.var, elem_t, True, "let", e.node_id, owned=False)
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
        self._emit(MirCompare(cmp, "<", index, length, "usize"))
        self._terminate(Branch(cmp, body_label, exit_label))
        self._switch(step_label)
        one = self._const(1, "usize", e)
        step = self._temp("usize", "_quant_step")
        self._emit(MirBinary(step, "+", index, one, "usize", e.node_id))
        self._emit(Copy(index, step))
        self._terminate(Jump(cond_label))
        self._switch(body_label)
        self._emit(Builtin(loop_local, "__iter_item", (iterable, index), elem_t, True, (), ()))
        value = self.lower_expr(e.body)
        if value is None or self.terminated or self._local_type(value) != "bool":
            raise MirUnsupported("Quantifier body", self.name, e.body)
        early = self._new_block("quant_stop")
        if e.kind == "forall":
            self._terminate(Branch(value, step_label, early))
            self._switch(early)
            self._emit(Copy(out, self._const(False, "bool")))
        else:
            self._terminate(Branch(value, early, step_label))
            self._switch(early)
            self._emit(Copy(out, self._const(True, "bool")))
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
                    self.scopes[-1].owned += owned_bindings  # the end of the scope takes the last one first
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
        if isinstance(e, (MethodCall, EnumInit, StructLit, TupleLit, TupleIndex, Index, Field, Call)):
            return self._lower_expr_apply(e, typ)
        if typ == "void":
            if isinstance(e, (IfExpr, BlockExpr)):
                self._lower_void_block_expr(e)
                return None
            raise MirUnsupported(f"void expression {type(e).__name__}", self.name, e)
        self._require_type(typ, e)
        if isinstance(e, (Lit, Var)):
            return self._lower_expr_leaf(e, typ)
        if isinstance(e, (Unary, Binary, Compare, Cast, BoolOp, Implies)):
            return self._lower_expr_ops(e, typ)
        if isinstance(e, (IfExpr, BlockExpr)):
            return self._lower_expr_control(e, typ)
        raise MirUnsupported(type(e).__name__, self.name, e)

    def _lower_expr_apply(self, e, typ: str | None) -> int | None:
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
        if isinstance(e, Index):
            return self._lower_index(e, typ)
        if isinstance(e, Field):
            return self._lower_field(e, typ)
        if isinstance(e, Call):
            if e.node_id in self.tf.enum_inits:
                return self._lower_enum_construct(e, typ, self.tf.enum_inits[e.node_id])
            bi = self.tf.builtin_calls.get(e.node_id)
            if bi:
                return self._lower_builtin_call(e, typ, bi)
            fpc = self.tf.fn_ptr_calls.get(e.node_id)
            if fpc is not None and fpc.get("kind") == "indirect":
                return self._lower_invoke(e, typ, fpc)
            if typ == "void":
                return self._lower_call(e)
            self._require_type(typ, e)
            return self._lower_call(e)

        raise MirUnsupported(type(e).__name__, self.name, e)

    def _lower_expr_leaf(self, e, typ: str) -> int:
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
            fpc = self.tf.fn_ptr_calls.get(e.node_id)
            if fpc is not None and fpc.get("kind") == "fn_ref":
                callee = fpc.get("canonical")
                if callee is None or callee not in self.owner.typed.functions:
                    raise MirUnsupported(f"function reference to {callee!r}", self.name, e)
                dst = self._temp(typ, "_fnref")
                self._emit(FnRef(dst, callee, typ))
                self.pending.add(callee)
                return dst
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
                if isinstance(value, (tuple, list)):
                    return self._lower_const_seq(value, typ, e)
                raise MirUnsupported("non-scalar constant variable", self.name, e)
            decl = self.tf.resolved.get(e.node_id)
            if decl in self.boxed_captures:
                box = self.decl_local.get(decl)
                if box is None:
                    raise MirUnsupported(f"unbound captured variable {e.name!r}", self.name, e)
                zero = self._const(0, "usize", e)
                dst = self._temp(typ, f"_{e.name}")
                self._emit(Builtin(dst, "__getitem", (box, zero), typ, True, (),
                                   (("internal", True),)))
                return dst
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
                return self._clone_local(dst, typ, f"_{e.name}_copy")
            return dst

        raise MirUnsupported(type(e).__name__, self.name, e)

    def _lower_expr_ops(self, e, typ: str) -> int | None:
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
            self._emit(MirUnary(dst, e.op, operand, typ, e.node_id))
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
            self._emit(MirBinary(dst, e.op, left, right, typ, e.node_id))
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
            self._emit(MirCast(dst, src, from_typ, to_typ, e.checked, e.node_id))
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

        raise MirUnsupported(type(e).__name__, self.name, e)

    def _lower_expr_control(self, e, typ: str) -> int | None:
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
            out = self._new_local("_block_value", typ, True, "temp", None,
                                  owned=self.types.is_owned(typ))
            join = self._new_block("block_end")
            self._push_scope()
            block_scope = len(self.scopes) - 1
            self.block_returns.append((block_scope, out, typ, join))
            try:
                self._lower_stmts(e.statements)
                if self.terminated:
                    self._switch(self._new_block("dead_after_block"))
                else:
                    if e.tail is not None:
                        value = self.lower_expr(e.tail)
                        if value is None or self._local_type(value) != typ:
                            raise MirUnsupported("block expression value type", self.name, e)
                        if not self.terminated:
                            self._assign_block_out(out, value, typ)
                    if not self.terminated:
                        self._emit_one_scope(self.scopes[-1])
                    if self.terminated:
                        self._switch(self._new_block("dead_after_defer"))
                    else:
                        self._terminate(Jump(join))
            finally:
                self.block_returns.pop()
                self._pop_scope()
            self._switch(join)
            return out

        raise MirUnsupported(type(e).__name__, self.name, e)


    def _lower_void_block_expr(self, e) -> None:
        if isinstance(e, IfExpr):
            test = self.lower_expr(e.test)
            if test is None or self._local_type(test) != "bool":
                raise MirUnsupported("void if condition", self.name, e)
            then_label = self._new_block("if_then")
            else_label = self._new_block("if_else")
            join_label = self._new_block("if_end")
            self._terminate(Branch(test, then_label, else_label))
            for label, stmts, tail in ((then_label, e.then_stmts, e.then_expr),
                                       (else_label, e.else_stmts, e.else_expr)):
                self._switch(label)
                self._push_scope()
                try:
                    self._lower_stmts(stmts)
                    if not self.terminated and tail is not None:
                        value = self.lower_expr(tail)
                        if value is not None and self.locals_by_id[value].owned:
                            self._emit(Drop(value))
                    if not self.terminated:
                        self._emit_one_scope(self.scopes[-1])
                    if not self.terminated:
                        self._terminate(Jump(join_label))
                finally:
                    self._pop_scope()
            self._switch(join_label)
            return
        self._push_scope()
        try:
            self._lower_stmts(e.statements)
            if not self.terminated and e.tail is not None:
                value = self.lower_expr(e.tail)
                if value is not None and self.locals_by_id[value].owned:
                    self._emit(Drop(value))
            if not self.terminated:
                self._emit_one_scope(self.scopes[-1])
        finally:
            self._pop_scope()

    def _assign_block_out(self, out: int, value: int, typ: str) -> None:
        if self.types.is_owned(typ):
            value = self._as_owned_arg(value, typ)
            if self._is_owned(value):
                if value != out:
                    self._emit(Move(out, value))
            else:
                self._emit(Copy(out, value))
        elif value != out:
            self._emit(Copy(out, value))

    def _lower_const_scalar(self, value, typ: str, node) -> int:
        if typ == "bool" and type(value) is bool:
            dst = self._temp(typ, "_const_var")
            self._emit(Const(dst, value, typ))
            return dst
        if typ in INT_TYPES and type(value) is int:
            dst = self._temp(typ, "_const_var")
            self._emit(Const(dst, value, typ))
            return dst
        if typ in FLOAT_TYPES and not isinstance(value, bool) and type(value) in (int, float):
            v = to_f32(value) if typ == "f32" else float(value)
            dst = self._temp(typ, "_const_var")
            self._emit(Const(dst, v, typ))
            return dst
        raise MirUnsupported("constant element value", self.name, node)

    def _lower_const_seq(self, value, typ: str, node) -> int:
        if typ in TEXT_TYPES:
            dst = self._temp(typ, "_const_var", owned=self.types.is_owned(typ))
            self._emit(Const(dst, value, typ))
            return dst
        parts = self.types.tuple_types(typ)
        if parts is not None:
            if len(value) != len(parts):
                raise MirUnsupported("constant tuple arity", self.name, node)
            elems = [self._lower_const_seq(v, pt, node) for v, pt in zip(value, parts)]
            out = self._temp(typ, "_const_tuple", owned=self.types.is_owned(typ))
            self._emit(MakeTuple(out, typ, tuple(elems)))
            return out
        if (elem := self.types.vec_elem(typ)) is not None:
            kind = "vec"
        elif (elem := self.types.slice_elem(typ)) is not None:
            kind = "slice"
        elif (ap := self.types.array_parts(typ)) is not None:
            kind, elem = "array", ap[0]
            if len(value) != ap[1]:
                raise MirUnsupported("constant array arity", self.name, node)
        else:
            raise MirUnsupported("non-scalar constant variable", self.name, node)
        if typ in SCALAR_TYPES or elem is None:
            raise MirUnsupported("constant sequence element", self.name, node)
        elems = []
        for v in value:
            if elem in SCALAR_TYPES:
                elems.append(self._lower_const_scalar(v, elem, node))
            else:
                elems.append(self._lower_const_seq(v, elem, node))
        args = tuple(elems)
        out = self._temp(typ, "_const_seq", owned=self.types.is_owned(typ))
        self._emit(Builtin(out, "__const_seq", args, typ, False,
                           self._required_moved("__const_seq", args), ()))
        return out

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
            return self._clone_local(dst, typ, "_tuple_copy")
        return dst

    def _lower_index(self, e: Index, typ: str | None) -> int:
        if typ is None or typ == "void":
            raise MirUnsupported("void index expression", self.name, e)
        self._require_type(typ, e)
        bi = self.tf.builtin_calls.get(e.node_id, {})
        if bi.get("kind") == "map_slot":
            dest = self._emit_generic_builtin("map_slot", e.obj, [e.index], typ, bi=None,
                                              has_receiver=True, result_owned=False)
            return dest
        self._index_evidence(e.node_id)
        dest = self._emit_generic_builtin("__getitem", e.obj, [e.index], typ, bi=None,
                                          has_receiver=True, meta_extra={"check_site": e.node_id})
        if bi.get("kind") == "lib_copy":
            if self.types.is_owned(typ):
                return self._clone_local(dest, typ, "_index_copy")
            copied = self._temp(typ, "_index_copy")
            self._emit(Copy(copied, dest))
            return copied
        return dest

    def _alias_place_type(self, e) -> str | None:
        """Static type of `e` when it has a storage path, without emitting instructions."""
        if isinstance(e, Var):
            if self.tf.builtin_calls.get(e.node_id, {}).get("kind") == "constant" \
                    or self.tf.fn_ptr_calls.get(e.node_id) is not None:
                return None
            decl = self.tf.resolved.get(e.node_id)
            typ = self.tf.expr_types.get(e.node_id)
            if decl in self.boxed_captures:
                box = self.decl_local.get(decl)
                if box is None or self._local_type(box) != f"Vec[{self.boxed_captures[decl]}]":
                    return None
                return typ
            lid = self.decl_local.get(decl)
            if lid is None or self._local_type(lid) != typ:
                return None
            return typ
        if isinstance(e, Field):
            base = self._alias_place_type(e.obj)
            if base not in self.types.structs:
                return None
            try:
                index = self.types.field_index(base, e.name)
            except KeyError:
                return None
            return self.types.field_types(base)[index]
        if isinstance(e, TupleIndex):
            base = self._alias_place_type(e.obj)
            parts = self.types.tuple_types(base) if base is not None else None
            if parts is None or not 0 <= e.index < len(parts):
                return None
            return parts[e.index]
        if isinstance(e, Index):
            base = self._alias_place_type(e.obj)
            idx_t = self.tf.expr_types.get(e.index.node_id)
            if base is None or idx_t is None:
                return None
            try:
                result = self._index_result_type(base, idx_t, e)
            except MirUnsupported:
                return None
            declared = self.tf.expr_types.get(e.node_id)
            if declared is not None and declared != result:
                return None
            return result if declared not in (None, "void") else None
        return None

    def _lower_alias(self, e) -> int | None:
        """Evaluate a receiver/place as an alias to its storage, without value copies.

        All four place forms (Var/Field/TupleIndex/Index) use `_place`; only the final emitter
        differs between read value, alias creation and write-back.
        """
        if self.in_old:
            return self.lower_expr(e)
        # Decide before lowering indices whether this expression has a storage path, so the
        # fallback value evaluation cannot run a side-effecting index a second time.
        if self._alias_place_type(e) is None:
            return self.lower_expr(e)
        root, steps = self._place(e, e)
        if not steps:
            dst = self._temp(self._local_type(root), "_alias")
            self._emit(Alias(dst, root))
            return dst
        cur, cur_typ = root, self._local_type(root)
        for step in steps:
            kind, res_typ = step[0], step[2]
            dst = self._temp(res_typ, f"_{kind}_alias")
            if kind == "field":
                self._emit(GetField(dst, cur, cur_typ, step[1], True))
            elif kind == "tuple":
                self._emit(GetTuple(dst, cur, step[1], True))
            else:
                builtin = "map_slot" if kind == "slot" else "__getitem"
                meta = self._index_meta(step) if kind == "index" else ()
                if kind == "index":
                    meta = meta + (("alias", True),)
                self._emit(Builtin(dst, builtin, (cur, step[1]), res_typ, True, (), meta))
            cur, cur_typ = dst, res_typ
        return cur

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
        if e.name == "len" and (self.types.vec_elem(obj_t) is not None
                                or self.types.slice_elem(obj_t) is not None
                                or self.types.array_parts(obj_t) is not None
                                or self.types.map_parts(obj_t) is not None
                                or self.types.set_elem(obj_t) is not None):
            if typ != "usize":
                raise MirUnsupported(f"length field type {typ!r}", self.name, e)
            return self._emit_generic_builtin("lib_len", e.obj, [], "usize", bi=bi, has_receiver=True)
        if e.name == "cap" and self.types.vec_elem(obj_t) is not None:
            return self._emit_generic_builtin("vec_capacity", e.obj, [], typ, bi=bi, has_receiver=True)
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
            return self._clone_local(raw, ftype, "_field_copy")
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
        bi = self.tf.builtin_calls.get(e.node_id)
        if bi is not None:
            kind = bi.get("kind")
            if kind in ("lib_eq", "lib_as_str", "lib_str_clone", "lib_len", "lib_copy", "deep_clone",
                        "lib_opt_is_some", "lib_opt_is_none", "lib_res_is_ok", "lib_res_is_err",
                        "lib_unwrap_or"):
                return self._lower_method_builtin(e, typ, bi)
            if kind in BUILTIN_KINDS:
                extra = ({"site": e.node_id}
                         if kind in ("slice_fill", "slice_swap", "slice_copy_from_slice", "slice_view",
                                     "vec_push", "vec_pop", "vec_clear", "vec_reserve",
                                     "vec_capacity", "vec_truncate", "vec_swap",
                                     "vec_swap_remove", "vec_clone")
                         else None)
                return self._emit_generic_builtin(kind, e.obj, e.args, typ, bi=bi,
                                                  has_receiver=True, meta_extra=extra)
            raise MirUnsupported(f"builtin {kind!r}", self.name, e)
        obj_t = self.tf.expr_types.get(e.obj.node_id)
        if obj_t in NUMERIC_TYPES:
            return self._lower_number_method(e, typ)
        mc = self.tf.method_calls.get(e.node_id)
        if mc is not None:
            return self._lower_user_method(e, typ, mc)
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
            return self._clone_local(obj, typ, "_clone")
        if kind == "lib_len":
            if e.args or typ != "usize":
                raise MirUnsupported("text length", self.name, e)
            obj_t = self.tf.expr_types.get(e.obj.node_id)
            if obj_t not in TEXT_TYPES:
                return self._emit_generic_builtin("lib_len", e.obj, [], "usize", bi=bi, has_receiver=True)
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

    def _is_mutable_ref_type(self, typ: str) -> bool:
        return (typ in TEXT_TYPES and typ == "String") or self.types.vec_elem(typ) is not None \
            or self.types.slice_elem(typ) is not None or self.types.map_parts(typ) is not None \
            or self.types.set_elem(typ) is not None

    def _is_boxed(self, expr) -> bool:
        return isinstance(expr, Var) and self.tf.resolved.get(expr.node_id) in self.boxed_captures

    def _lower_user_method(self, e: MethodCall, typ: str | None, mc) -> int | None:
        callee = mc.get("callee")
        if callee is None or callee not in self.owner.typed.functions:
            raise MirUnsupported(f"method call to {e.name!r}", self.name, e)
        self._require_type(typ, e) if typ not in (None, "void") else None
        obj_t = self.tf.expr_types.get(e.obj.node_id)
        self_mode = mc.get("self_mode") or ""
        args: list[int | None] = []
        pending: list[tuple[int, int]] = []
        writeback = None
        writebacks: list[tuple[int, int, list, object]] = []
        if self_mode == "inout":
            if isinstance(e.obj, Var) and not self._is_boxed(e.obj):
                target = self._target_local(e.obj, e)
                if not self.locals_by_id[target].mutable:
                    raise MirUnsupported("mut method receiver is not mutable", self.name, e)
                temp = self._temp(self._local_type(target), "_self_inout")
                self._emit(Copy(temp, target))
                args.append(temp)
                pending.append((0, target))
            elif self._is_mutable_ref_type(obj_t):
                recv = self.lower_expr(e.obj)
                if recv is None or self._local_type(recv) != obj_t:
                    raise MirUnsupported("mut method receiver type", self.name, e)
                dummy = self._temp(obj_t, "_self_out", mutable=True)
                args.append(recv)
                pending.append((0, dummy))
            else:
                root, steps = self._place(e.obj, e)
                if not self.locals_by_id[root].mutable:
                    raise MirUnsupported("mut method receiver is not mutable", self.name, e)
                if steps:
                    temp, wb = self._inout_place_temp(e.obj, e)
                    args.append(temp)
                    pending.append((0, temp))
                    writebacks.append(wb)
                else:
                    recv = self._read_place(e.obj, e)
                    dummy = self._temp(obj_t, "_self_out", mutable=True)
                    args.append(recv)
                    pending.append((0, dummy))
                    writeback = (root, steps, dummy)
        else:
            recv = self.lower_expr(e.obj)
            if recv is None or self._local_type(recv) != obj_t:
                raise MirUnsupported("method receiver type", self.name, e)
            args.append(recv)
        for index, arg in enumerate(e.args, start=1):
            if isinstance(arg, InOutArg):
                if isinstance(arg.expr, Var) and not self._is_boxed(arg.expr):
                    target = self._target_local(arg.expr, arg)
                    if not self.locals_by_id[target].mutable:
                        raise MirUnsupported("inout argument is not mutable", self.name, arg)
                    temp = self._temp(self._local_type(target), "_inout")
                    self._emit(Copy(temp, target))
                    args.append(temp)
                    pending.append((index, target))
                elif isinstance(arg.expr, (Var, Field, TupleIndex, Index)):
                    temp, wb = self._inout_place_temp(arg.expr, arg)
                    args.append(temp)
                    pending.append((index, temp))
                    writebacks.append(wb)
                elif isinstance(arg.expr, MethodCall) and self.types.slice_elem(
                        self.tf.expr_types.get(arg.expr.node_id)) is not None:
                    value = self.lower_expr(arg.expr)
                    etyp = self.tf.expr_types.get(arg.expr.node_id)
                    if value is None or self._local_type(value) != etyp:
                        raise MirUnsupported("inout slice view", self.name, arg)
                    temp = self._new_local("_inout_view", etyp, True, "temp", arg.node_id, owned=False)
                    self._emit(Copy(temp, value))
                    args.append(temp)
                    pending.append((index, temp))
                else:
                    raise MirUnsupported(f"inout call target {type(arg.expr).__name__}", self.name, arg)
            else:
                value = self.lower_expr(arg)
                if value is None:
                    raise MirUnsupported("void method argument", self.name, arg)
                args.append(value)
        resolved = [value for value in args if value is not None]
        if len(resolved) != 1 + len(e.args):
            raise MirUnsupported("method argument count", self.name, e)
        ret = None if typ in (None, "void") else typ
        dest = None if ret is None else self._temp(ret, "_method_call", owned=self.types.is_owned(ret))
        self._emit(MirCall(dest, callee, tuple(resolved), ret, tuple(pending), e.node_id))
        self.pending.add(callee)
        if writeback is not None:
            root, steps, dummy = writeback
            self._write_steps(root, steps, dummy, e)
        for temp, root, steps, node in writebacks:
            self._write_steps(root, steps, temp, node)
        return dest

    def _lower_builtin_call(self, e: Call, typ: str | None, bi) -> int | None:
        kind = bi.get("kind")
        if kind == "lib_panic":
            return self._lower_panic(e)
        if kind == "lib_sort_by":
            self._lower_sort_by(e, bi)
            return None
        if kind == "lib_take":
            return self._lower_take(e, typ, bi)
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
        if kind in BUILTIN_KINDS:
            extra = {"site": e.node_id} if kind == "vec_new" else None
            return self._emit_generic_builtin(kind, None, e.args, typ, bi=bi, has_receiver=False,
                                              meta_extra=extra)
        raise MirUnsupported(f"builtin {kind!r}", self.name, e)

    def _lower_sort_by(self, e: Call, bi) -> None:
        if len(e.args) != 2 or not isinstance(e.args[1], ClosureExpr):
            raise MirUnsupported("sort_by closure", self.name, e)
        seq_expr = e.args[0].expr if isinstance(e.args[0], InOutArg) else e.args[0]
        seq = self._lower_alias(seq_expr)
        if seq is None:
            raise MirUnsupported("sort_by sequence", self.name, e)
        closure = e.args[1]
        params = tuple(bi.get("params") or ())
        if len(params) != len(closure.params):
            raise MirUnsupported("sort_by closure parameters", self.name, e)
        param_decls = {p[0] for p in params}
        captures: list[tuple[int, str, int]] = []
        seen: set[int] = set()
        for node in walk(closure):
            if not isinstance(node, Var):
                continue
            decl = self.tf.resolved.get(node.node_id)
            if decl is None or decl in param_decls or decl in seen:
                continue
            lid = self.decl_local.get(decl)
            if lid is None:
                continue
            seen.add(decl)
            captures.append((decl, self._local_type(lid), lid))
        ret_t = self.tf.expr_types.get(closure.body.node_id)
        if ret_t in (None, "void"):
            raise MirUnsupported("sort_by closure return type", self.name, e)
        self._require_type(ret_t, e)
        boxed: set[int] = set()
        capture_args: list[int] = []
        boxes: list[tuple[str, int, int, str]] = []
        for decl, ctyp, lid in captures:
            if self.locals_by_id[lid].mutable:
                boxed.add(decl)
                box_typ = f"Vec[{ctyp}]"
                owned_t = self.types.is_owned(ctyp)
                shared_box = owned_t and not self.locals_by_id[lid].owned
                box = self._new_local("_cap_box", box_typ, True, "temp", e.node_id,
                                      owned=not shared_box)
                if owned_t and self.locals_by_id[lid].owned:
                    self._emit(Builtin(box, "vec_new", (), box_typ, False, (), (("has_capacity", False),)))
                    self._emit(Builtin(None, "vec_push", (box, lid), None, True, (1,), ()))
                    boxes.append(("move", box, lid, ctyp))
                elif owned_t:
                    # Borrowed mutable owned variable: a shared box that does not consume ownership.
                    self._emit(Builtin(box, "__box_share", (lid,), box_typ, False, (), ()))
                    boxes.append(("shared", box, lid, ctyp))
                else:
                    self._emit(Builtin(box, "vec_new", (), box_typ, False, (), (("has_capacity", False),)))
                    self._emit(Builtin(None, "vec_push", (box, lid), None, True, (), ()))
                    boxes.append(("value", box, lid, ctyp))
                capture_args.append(box)
            else:
                capture_args.append(lid)
        closure_name = self.owner.lower_closure(self, closure, params, ret_t, captures, boxed)
        self.pending.add(closure_name)
        meta = self._meta_of(bi, {"closure": closure_name})
        args = [seq] + capture_args
        self._emit(Builtin(None, "lib_sort_by", tuple(args), None, True, (), meta))
        for mode, box, lid, ctyp in boxes:
            if mode == "shared":
                continue
            if mode == "move":
                val = self._temp(ctyp, "_cap_out", owned=True)
                self._emit(Builtin(val, "vec_pop", (box,), ctyp, True, (), ()))
                self._emit(Move(lid, val))
            else:
                zero = self._const(0, "usize", e)
                val = self._temp(ctyp, "_cap_out")
                self._emit(Builtin(val, "__getitem", (box, zero), ctyp, True, (),
                                   (("internal", True),)))
                self._write_steps(lid, [], val, e)
            self._emit(Drop(box))

    def _lower_take(self, e: Call, typ: str | None, bi) -> int:
        if len(e.args) != 1 or typ is None:
            raise MirUnsupported("__take arity", self.name, e)
        place = e.args[0]
        if not isinstance(place, (Var, Field, TupleIndex, Index)):
            raise MirUnsupported("__take place", self.name, e)
        if not self.types.is_owned(typ):
            value = self.lower_expr(place)
            if value is None or self._local_type(value) != typ:
                raise MirUnsupported("__take value", self.name, e)
            return value
        root, steps = self._place(place, e)
        if not steps:
            if not self.locals_by_id[root].mutable:
                raise MirUnsupported("__take immutable place", self.name, e)
            dest = self._temp(typ, "_take", owned=True)
            self._emit(Move(dest, root))
            placeholder = self._temp(typ, "_take_empty", owned=True)
            self._emit_default(placeholder, typ, e)
            self._emit(Move(root, placeholder))
            return dest
        cur, cur_typ = self._read_steps(root, steps)
        if cur_typ != typ:
            raise MirUnsupported("__take place type", self.name, e)
        dest = self._temp(typ, "_take", owned=True)
        self._emit(Copy(dest, cur))
        placeholder = self._temp(typ, "_take_empty", owned=True)
        self._emit_default(placeholder, typ, e)
        self._write_steps(root, steps, placeholder, e, destroy_leaf=False)
        return dest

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
        self._finish_return(fail_val, e.node_id)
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
        if len(e.args) != 1:
            raise MirUnsupported("panic arity", self.name, e)
        value = self.lower_expr(e.args[0])
        if value is None or self._local_type(value) not in TEXT_TYPES or self.terminated:
            raise MirUnsupported("panic message", self.name, e)
        self._terminate(TrapText(value, e.node_id))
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
        self._emit(MirIntrinsic(dest, e.name, (obj, *args), obj_t, typ, e.node_id))
        return dest

    def _lower_invoke(self, e: Call, typ: str | None, fpc) -> int | None:
        decl = fpc.get("decl")
        func = self.decl_local.get(decl) if decl is not None else None
        if func is None:
            raise MirUnsupported("indirect call without a function pointer local", self.name, e)
        expected = tuple(fpc.get("params") or ())
        args = []
        for index, arg in enumerate(e.args):
            if isinstance(arg, InOutArg):
                raise MirUnsupported("inout argument through a function pointer", self.name, arg)
            value = self.lower_expr(arg)
            if value is None:
                raise MirUnsupported("void function pointer argument", self.name, arg)
            if index < len(expected) and self._local_type(value) != expected[index]:
                raise MirUnsupported("function pointer argument type", self.name, arg)
            if self.types.is_owned(self._local_type(value)):
                value = self._as_owned_arg(value, self._local_type(value))
            args.append(value)
        ret = None if typ in (None, "void") else typ
        if ret is not None:
            self._require_type(ret, e)
        dest = None if ret is None else self._temp(ret, "_invoke", owned=self.types.is_owned(ret))
        self._emit(Invoke(dest, func, tuple(args), ret, e.node_id))
        return dest

    def _inout_place_temp(self, expr, node):
        """Copy an inout place in and return (temp, write-back record); owned values are taken out."""
        root, steps = self._place(expr, node)
        if not steps:
            raise MirUnsupported("inout call target Var", self.name, node)
        ctyp = self._place_type(root, steps)
        cur, cur_typ = self._read_steps(root, steps)
        if cur_typ != ctyp:
            raise MirUnsupported("inout place type", self.name, node)
        owned_t = self.types.is_owned(ctyp)
        temp = self._new_local("_inout_place", ctyp, True, "temp", node.node_id, owned=owned_t)
        if owned_t:
            self._emit(Move(temp, cur))
            ph = self._new_local("_inout_empty", ctyp, False, "temp", node.node_id, owned=True)
            self._emit_default(ph, ctyp, node)
            self._write_steps(root, steps, ph, node, destroy_leaf=False)
        else:
            self._emit(Copy(temp, cur))
        return temp, (temp, root, steps, node)

    def _lower_call(self, e: Call) -> int | None:
        callee = self.tf.call_targets.get(e.node_id)
        if callee is None or callee not in self.owner.typed.functions:
            raise MirUnsupported(f"call to {e.name!r}", self.name, e)
        args: list[int | None] = [None] * len(e.args)
        inout: list[tuple[int, int]] = []
        writebacks: list[tuple[int, int, list, object]] = []
        queued: list[tuple[int, InOutArg]] = []
        for index, a in enumerate(e.args):
            if isinstance(a, InOutArg):
                queued.append((index, a))
                continue
            value = self.lower_expr(a)
            if value is None:
                raise MirUnsupported("void call argument", self.name, a)
            args[index] = value
        # Inout arguments are read only after every other argument expression has run.
        for index, a in queued:
            expr = a.expr
            if isinstance(expr, Var) and not self._is_boxed(expr):
                target = self._target_local(expr, a)
                if not self.locals_by_id[target].mutable:
                    raise MirUnsupported("inout argument is not mutable", self.name, a)
                args[index] = target
                inout.append((index, target))
            elif isinstance(expr, (Var, Field, TupleIndex, Index)):
                temp, writeback = self._inout_place_temp(expr, e)
                args[index] = temp
                inout.append((index, temp))
                writebacks.append(writeback)
            elif isinstance(expr, MethodCall) and self.types.slice_elem(
                    self.tf.expr_types.get(expr.node_id)) is not None:
                value = self.lower_expr(expr)
                etyp = self.tf.expr_types.get(expr.node_id)
                if value is None or self._local_type(value) != etyp:
                    raise MirUnsupported("inout slice view", self.name, a)
                temp = self._new_local("_inout_view", etyp, True, "temp", a.node_id, owned=False)
                self._emit(Copy(temp, value))
                args[index] = temp
                inout.append((index, temp))
            else:
                raise MirUnsupported(f"inout call target {type(expr).__name__}", self.name, a)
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
        self._emit(MirCall(dest, callee, tuple(resolved_args), ret, tuple(inout), e.node_id))
        for temp, root, steps, a in writebacks:
            self._write_steps(root, steps, temp, a)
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
        evidence = tuple(sorted((node, tuple(pairs)) for node, pairs in self.check_evidence.items()))
        fn = MirFunction(self.name, params, self.ret, tuple(self.locals), blocks, "entry",
                         self.tf.ast.node_id, tuple(self.param_modes), evidence)
        static_ev = static_guard_evidence(fn)
        if static_ev:
            merged = {site: dict(pairs) for site, pairs in fn.check_evidence}
            changed = False
            for site, pairs in static_ev:
                facts = dict(pairs)
                old = merged.get(site)
                if old is None:
                    merged[site] = facts
                    changed = True
                elif old.get("status") == "unproven" and facts.get("rule") in ("const_slice_guard", "vec_literal_guard"):
                    merged[site] = facts
                    changed = True
            if changed:
                evidence = tuple(sorted((site, tuple((k, facts[k]) for k in sorted(facts)))
                                        for site, facts in merged.items()))
                fn = replace(fn, check_evidence=evidence)
        checked = filter_proven_evidence(fn)
        if checked != evidence:
            fn = replace(fn, check_evidence=checked)
        return fn


class _Lowerer:
    def __init__(self, typed, contract_policy=None):
        self.typed = typed
        self.contract_policy = {} if contract_policy is None else contract_policy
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
        self.closure_counter = 0
        self.eager = True
        self.dependencies: dict[str, tuple[str, ...]] = {}
        self.added_log: list[str] = []
        self._added_pos: dict[str, int] = {}
        self.unlowerable: set[str] = set()

    def signature(self, name: str, tf) -> MirSignature:
        locals_, params, modes = [], [], []
        for pid, p in enumerate(tf.ast.params):
            typ = tf.param_types.get(p.node_id, p.type)
            mode = p.mode or ""
            owned = self.types.is_owned(typ) and mode not in ("read", "inout")
            locals_.append(Local(pid, p.name, typ, mutable=(mode == "inout"), kind="param",
                                 source_node=p.node_id, owned=owned))
            params.append(pid)
            modes.append(mode)
        return MirSignature(name, tuple(params), _return_type(tf), tuple(locals_), tuple(modes))

    def _record_added(self, name: str) -> None:
        if name in self._added_pos:
            self._forget_added(name)
        self._added_pos[name] = len(self.added_log)
        self.added_log.append(name)

    def _forget_added(self, name: str) -> None:
        pos = self._added_pos.pop(name, None)
        if pos is None:
            return
        log = self.added_log
        del log[pos]
        for index in range(pos, len(log)):
            self._added_pos[log[index]] = index

    def _trim_added(self, marker: int) -> tuple[str, ...]:
        log = self.added_log
        removed = tuple(log[marker:])
        del log[marker:]
        for name in removed:
            self._added_pos.pop(name, None)
        return removed

    def _forget_added_many(self, names) -> None:
        wanted = set(names)
        if not wanted:
            return
        log = self.added_log
        if len(wanted) <= len(log) and set(log[len(log) - len(wanted):]) == wanted:
            self._trim_added(len(log) - len(wanted))
            return
        for name in wanted:
            self._forget_added(name)

    def _register_lowered(self, name: str, builder, fn) -> None:
        if name not in self.result:
            self._record_added(name)
        self.result[name] = fn
        self.unlowerable.discard(name)
        pending = set(builder.pending)
        drops: set[str] = set()
        local_types = builder.locals_by_id
        for block in fn.blocks:
            for instr in block.instructions:
                if isinstance(instr, (Drop, ReleaseVariant)):
                    self.types.collect_drops(local_types[instr.local].typ, drops)
                elif isinstance(instr, Builtin) and instr.kind in DESTRUCTIVE_KINDS \
                        and instr.has_receiver and instr.args:
                    self.types.collect_drops(local_types[instr.args[0]].typ, drops)
        pending.update(drops)
        self.dependencies[name] = tuple(sorted(pending))
        if self.eager:
            for callee in self.dependencies[name]:
                if callee not in self.result:
                    self.ensure(callee)

    def resolve_dependencies(self, name: str, *, skip_unsupported: bool = False) -> None:
        """Lower every callee and drop helper reachable from `name`, directly or through other helpers."""
        todo = [name]
        seen: set[str] = set()
        while todo:
            current = todo.pop()
            if current in seen:
                continue
            seen.add(current)
            for callee in self.dependencies.get(current, ()):
                if callee in self.result:
                    todo.append(callee)
                    continue
                if skip_unsupported and callee in self.unlowerable:
                    continue
                marker = len(self.added_log)
                try:
                    self.ensure(callee)
                except MirUnsupported:
                    if not skip_unsupported:
                        raise
                    for added in self._trim_added(marker):
                        self.result.pop(added, None)
                    self.in_progress.clear()
                    self.unlowerable.add(callee)
                    continue
                if callee in self.result:
                    todo.append(callee)

    def lower_closure(self, caller_builder, closure, params, ret_t, captures, boxed=()) -> str:
        self.closure_counter += 1
        synth_name = f"{caller_builder.name}__closure_{self.closure_counter}"
        boxed_set = set(boxed)
        param_nodes = [Param(span=closure.span, node_id=decl, mode="read", name=name, type=typ,
                             default=None) for decl, name, typ in params]
        for decl, typ, _lid in captures:
            if decl in boxed_set:
                param_nodes.append(Param(span=closure.span, node_id=decl, mode="inout",
                                         name=f"__capture_{decl}", type=f"Vec[{typ}]", default=None))
            else:
                param_nodes.append(Param(span=closure.span, node_id=decl, mode="read",
                                         name=f"__capture_{decl}", type=typ, default=None))
        body = (ReturnStmt(span=closure.span, node_id=0, value=closure.body),)
        ast = Function(span=closure.span, node_id=0, name=synth_name, params=tuple(param_nodes),
                       return_type=ret_t, requires=(), ensures=(), body=body)
        synth_tf = SimpleNamespace()
        for attr in ("builtin_calls", "call_targets", "decl_types", "ensures", "enum_inits",
                     "expr_types", "fn_ptr_calls", "given_away", "loop_var_types", "match_info",
                     "method_calls", "requires", "resolved", "tuple_lets"):
            setattr(synth_tf, attr, getattr(caller_builder.tf, attr))
        synth_tf.ast = ast
        synth_tf.result_decl_id = None
        param_types = {}
        for decl, _name, typ in params:
            param_types[decl] = typ
        for decl, typ, _lid in captures:
            param_types[decl] = f"Vec[{typ}]" if decl in boxed_set else typ
        synth_tf.param_types = param_types
        builder = _Builder(self, synth_name, synth_tf)
        builder.boxed_captures = {decl: typ for decl, typ, _lid in captures if decl in boxed_set}
        fn = builder.build()
        self._register_lowered(synth_name, builder, fn)
        return synth_name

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
        self.in_progress.discard(name)
        self._register_lowered(name, builder, fn)


class LoweringSession:
    """One lowerer shared across codegen pilot functions; each new MIR function is verified once."""

    def __init__(self, typed, contract_policy=None):
        self.typed = typed
        self.lowerer = _Lowerer(typed, contract_policy)
        self._verified: set[str] = set()
        self._pending: dict[str, None] = {}
        struct_names = [s.name for s in self.lowerer.structs]
        enum_names = [e.name for e in self.lowerer.enums]
        if len(set(struct_names)) != len(struct_names):
            raise MirVerifyError("duplicate MIR struct definition")
        if len(set(enum_names)) != len(enum_names):
            raise MirVerifyError("duplicate MIR enum definition")
        if set(struct_names) & set(enum_names):
            raise MirVerifyError("type is defined as both struct and enum")
        self.signatures = {name: self.lowerer.signature(name, tf)
                           for name, tf in typed.functions.items()}

    def _effective(self, name: str, entry):
        tf = self.typed.functions.get(name)
        if tf is None:
            return None
        def selected(clauses, allowed):
            if allowed is None:
                return tuple(range(len(clauses)))
            chosen = set(allowed)
            return tuple(i for i in range(len(clauses)) if i in chosen)
        if not entry:
            return selected(tf.ast.requires, None), selected(tf.ast.ensures, None)
        return (selected(tf.ast.requires, entry.get("requires")),
                selected(tf.ast.ensures, entry.get("ensures")))

    def _rollback_added(self, marker: int) -> None:
        for added in self.lowerer._trim_added(marker):
            self.lowerer.result.pop(added, None)
            self._verified.discard(added)

    def lower_unverified(self, name: str, contract_policy=None, *, dependencies: bool = True):
        """Lower `name` and its callees without verifying yet; call `verify_pending` or `discard_pending`.

        With `dependencies=False` only the function itself (and closures it creates) is lowered; callees are lowered by
        `verify_pending(resolve=True)` once a caller gate has accepted it.
        """
        entry = contract_policy.get(name) if contract_policy else None
        new_eff = self._effective(name, entry)
        prev_eff = self._effective(name, self.lowerer.contract_policy.get(name))
        if prev_eff != new_eff:
            self.lowerer.result.pop(name, None)
            self.lowerer._forget_added(name)
            self._verified.discard(name)
            self._pending.pop(name, None)
        marker = len(self.lowerer.added_log)
        if entry is None:
            self.lowerer.contract_policy.pop(name, None)
        else:
            self.lowerer.contract_policy[name] = entry
        self.lowerer.in_progress.discard(name)
        previous_eager = self.lowerer.eager
        if not dependencies:
            self.lowerer.eager = False
        try:
            self.lowerer.ensure(name)
        except Exception:
            self._rollback_added(marker)
            self._pending.clear()
            self.lowerer.in_progress.clear()
            raise
        finally:
            self.lowerer.eager = previous_eager
        for added in self.lowerer.added_log[marker:]:
            if added in self.lowerer.result and added not in self._verified:
                self._pending.setdefault(added, None)
        return self.lowerer.result[name]

    def discard_pending(self) -> None:
        """Roll back functions lowered but not verified yet (e.g. the pilot gate rejected the caller)."""
        remove = [n for n in self._pending if n not in self._verified]
        for n in remove:
            self.lowerer.result.pop(n, None)
        self.lowerer._forget_added_many(remove)
        self._pending.clear()

    def verify_pending(self, *, resolve: bool = False, skip_unsupported: bool = False) -> None:
        if resolve and self._pending:
            marker = len(self.lowerer.added_log)
            previous_eager = self.lowerer.eager
            self.lowerer.eager = False
            try:
                for root in sorted(self._pending):
                    self.lowerer.resolve_dependencies(root, skip_unsupported=skip_unsupported)
            except Exception:
                self._rollback_added(marker)
                self.lowerer.in_progress.clear()
                raise
            finally:
                self.lowerer.eager = previous_eager
            for added in self.lowerer.added_log[marker:]:
                if added in self.lowerer.result and added not in self._verified:
                    self._pending.setdefault(added, None)
        added = [n for n in self._pending if n not in self._verified]
        if not added:
            self._pending.clear()
            return
        functions = ChainMap(self.lowerer.result, self.signatures)
        try:
            for n in added:
                verify_function(self.lowerer.result[n], functions, self.lowerer.types)
        except Exception:
            for n in added:
                self.lowerer.result.pop(n, None)
                self._verified.discard(n)
            self.lowerer._forget_added_many(added)
            self._pending.clear()
            raise
        self._verified.update(added)
        self._pending.clear()

    def lower(self, name: str, contract_policy=None):
        fn = self.lower_unverified(name, contract_policy)
        self.verify_pending()
        return fn


def lower_program(typed, entries: str | Iterable[str], *, contract_policy=None) -> MirProgram:
    """Lower one or more entry functions and all their reachable direct callees; verify the result.

    ``contract_policy`` optionally maps a function name to
    ``{"requires": indices, "ensures": indices}``; omitted keys mean all
    clauses, which is the reference MIR interpreter semantics.
    """
    names = (entries,) if isinstance(entries, str) else tuple(entries)
    if not names:
        raise MirUnsupported("no entry function")
    lowerer = _Lowerer(typed, contract_policy)
    for name in names:
        lowerer.ensure(name)
    program = MirProgram(tuple(lowerer.result.values()), lowerer.structs, lowerer.enums, lowerer.owning)
    verify_program(program)
    return program


def lower_function(typed, name: str, *, contract_policy=None) -> MirFunction:
    """Convenience for a single entry: lower and return that function (callees remain in program)."""
    return lower_program(typed, name, contract_policy=contract_policy).function(name)
