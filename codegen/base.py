"""What writing a function needs everywhere: names, types, places, stops, and the frame of the function."""
from __future__ import annotations

import os
import struct
from dataclasses import dataclass, replace

from core.tree import (
    AssignStmt, Call, CompoundAssignStmt, DeferStmt, ExprStmt, Field, ForStmt, IfExpr, IfStmt, Implies, LetStmt, LockStmt, Match, OldExpr,
    ParallelForStmt, ParallelScopeStmt, Quantifier, RangeExpr, ReturnStmt, TupleLetStmt, UnsafeStmt, Var, WhileStmt, operands, render, walk,
)
from core.config import ContractPlan
from core.decisions import bounds_id, ensure_id, proof_state_from, raw_proof_reason, require_id, structural_slots
from core.diagnostics import Diagnostic, ErrorCode
from sema import TypedFunction, TypedProgram, int_bits
from core.c_abi import c_ext
from core.layout import public, round_float, type_size_align as _layout_size_align
from sema.names.prelude import UNIT, of_library
from sema.owners.places import before_call, field_path, owner, steps
from core.types import args_of, element, is_a, is_owned_type, list_elem, made, slice_elem, split_tuple_types, symbol, vec_elem
from core.ops import next_label, next_tmp

U64_MAX = (1 << 64) - 1
EMPTY = "zeroinitializer"
PLACE = "{ ptr, i64, i64 }"  # a file, a line and a column

class CodegenAbort(Exception):
    def __init__(self, diagnostic):
        super().__init__(str(diagnostic))
        self.diagnostic = diagnostic


def double_literal(value: float) -> str:
    bits = struct.unpack(">Q", struct.pack(">d", float(value)))[0]
    return "0x%016X" % bits


def float_literal(value: float) -> str:
    f32 = round_float(value, "f32")
    bits = struct.unpack(">Q", struct.pack(">d", f32))[0]
    return "0x%016X" % bits

def vec_ll_type(elem: str) -> str:
    return f"%vec.{symbol(elem)}"


def old_values(promised) -> list:
    return [x for clause, _ in promised for x in walk(clause) if isinstance(x, OldExpr)]


def heap_types(typed: TypedProgram, config=None, contract_plan: ContractPlan | None = None) -> dict:
    """Which lists and arenas the program uses."""
    plan = contract_plan or ContractPlan()
    vec_elems: set[str] = set()
    use_arena = False
    seen_types: set[str] = set()

    def scan_type(t):
        nonlocal use_arena
        if not t or t in seen_types:
            return
        seen_types.add(t)
        if t == "Arena":
            use_arena = True
        ve = vec_elem(t)
        if ve is not None:
            vec_elems.add(ve)
            scan_type(ve)
        for _, ft in typed.structs.get(t, ()):
            scan_type(ft)
        if is_a(t, "Mutex", "Channel", "HashSet", "HashMap"):
            for arg in args_of(t):
                scan_type(arg)
        scan_type(element(t, "Array"))
        if t in typed.enums:
            for _vn, payload in typed.enums[t]:
                for pt in payload:
                    scan_type(pt)
        tup = split_tuple_types(t)
        if tup is not None:
            for et in tup:
                scan_type(et)

    for t in (*typed.structs, *typed.enums):
        scan_type(t)
    cfg = config or typed.build
    for tf in typed.functions.values():
        copied = old_values(plan.promised(tf, cfg.profile))
        for t in tf.param_types.values():
            scan_type(made("Vec", slice_elem(t)) if copied and slice_elem(t) else t)
        for t in tf.decl_types.values():
            scan_type(t)
        for t in tf.expr_types.values():
            scan_type(t)
        if tf.ast.return_type:
            scan_type(tf.ast.return_type)
        for bi in tf.builtin_calls.values():
            kind = bi.get("kind", "")
            if kind.startswith("vec"):
                scan_type(made("Vec", bi.get('elem')))
            elif kind.startswith("arena"):
                scan_type("Arena")
    return {"lists": sorted(vec_elems), "arena": use_arena}


@dataclass
class VarLoc:
    kind: str          # "slot", "slice_slot", "ssa", "val", "ref"
    typ: str
    name: str = ""
    table: object = None  # for the key of a loop over a map: the map, and where the value of this item is
    value: str = ""

class BaseMixin:
    def owns(self, t):
        cache = self._owned_cache
        if t not in cache:
            cache[t] = is_owned_type(t, self.typed.owning_structs)
        return cache[t]

    # ---- values ----
    # The value of an expression is one LLVM register. A list of fixed length can be any size, so the value of a type that holds
    # one (`in_memory`) is an address instead, of memory that nobody changes any more. Only the functions here know the difference.
    def in_memory(self, t) -> bool:
        cache = self._memory_cache
        if t not in cache:
            cache[t] = self.typed.lies_in_memory(t)
        return cache[t]

    def register(self, t) -> str:
        """The LLVM type of a value of type `t` on its way: as an argument, a result, a captured variable."""
        return "ptr" if self.in_memory(t) else self.ll_type(t)

    def room(self, name, t) -> str:
        return f"{name} = alloca {self.ll_type(t)}, align {self.align_of(t)}"

    def scratch(self, t, value=None) -> str:
        """The address of new memory for a `t`."""
        slot = self.fresh_tmp("slot")
        self.add_entry_alloca(self.room(slot, t))
        if value is not None:
            self.put(t, value, slot)
        return slot

    def get(self, t, ptr, align=None) -> str:
        """The value of type `t` that lies at `ptr`."""
        if not self.in_memory(t):
            return self.load(self.ll_type(t), ptr, align or self.align_of(t))
        kept = self.scratch(t)
        self._copy_memory(t, kept, ptr, align)
        return kept

    def put(self, t, value, ptr, align=None):
        """Write a value of type `t` to `ptr`; EMPTY writes zeros."""
        if not self.in_memory(t):
            self.store(self.ll_type(t), value, ptr, align or self.align_of(t))
        elif value == EMPTY:
            self.emit(f"call void @llvm.memset.p0.i64(ptr {ptr}, i8 0, i64 {self.elem_size_align(t)[0]}, i1 false)")
        else:
            self._copy_memory(t, ptr, value, align)

    def _copy_memory(self, t, to, source, align):
        size, own = self.elem_size_align(t)
        self.emit(f"call void @llvm.memcpy.p0.p0.i64(ptr align {align or own} {to}, ptr align {align or own} {source}, i64 {size}, i1 false)")

    def at(self, t, value) -> str:
        """The address of a value that has none of its own."""
        return value if self.in_memory(t) else self.scratch(t, value)

    def part(self, t, value, i, part) -> str:
        """The value of the i-th field, of type `part`, of a value of type `t`."""
        if not self.in_memory(t):
            return self.let(f"extractvalue {self.ll_type(t)} {value}, {i}")
        ptr = self._gep_field(self.ll_type(t), value, i)
        return ptr if self.in_memory(part) else self.get(part, ptr)

    def whole(self, t, parts) -> str:
        """The value of type `t` that is made of these fields: (type, value) of each."""
        if self.in_memory(t):
            made = self.scratch(t)
            for i, (part, value) in enumerate(parts):
                self.put(part, value, self._gep_field(self.ll_type(t), made, i))
            return made
        made = EMPTY
        for i, (part, value) in enumerate(parts):
            made = self.let(f"insertvalue {self.ll_type(t)} {made}, {self.ll_type(part)} {value}, {i}")
        return made

    def list_value(self, t, data, length, capacity) -> str:
        """The value of a list that grows, or of an arena."""
        return self.whole(t, [("RawPtr", data), ("usize", length), ("usize", capacity)])

    def duplicate(self, ptr, t):
        """The value of a copy of what lies at `ptr`."""
        from .glue import glue
        value = self.get(t, ptr)
        if not self.owns(t):
            return value
        kept = self.at(t, value)
        self.emit(f"call void {glue(self, t, True)}(ptr {kept})")
        return value if self.in_memory(t) else self.get(t, kept)

    def __init__(self, tf: TypedFunction, typed: TypedProgram, config, result, contract_plan: ContractPlan):
        self.tf = tf
        self.fn = tf.ast
        self.typed = typed
        self.result = result
        self.contract_plan = contract_plan
        self.config = config or typed.build
        self.structs = typed.structs
        self.enums = typed.enums
        self.canonical = tf.canonical_name or tf.ast.name
        self.lines: list[str] = []
        self.allocas: list[str] = []
        self.terminated = False
        self.current_label = "entry"
        self.label_counter = 0
        self.tmp_counter = 0
        self.vars: dict[int, VarLoc] = {}
        self.promised: list = []  # each `ensure` that is checked here, where `old(x)` has become a name of its own, and its text
        self._allocated_bindings: set[int] = set()
        self._plain_nodes: set[int] = set()
        self.started = False
        self.loop_stack: list[dict] = []
        self.drop_scopes: list[list[tuple[int, str]]] = []
        self.defer_scopes: list[list[tuple]] = []
        self.block_return_stack: list[dict] = []
        self.extra_types: list[str] = []
        self.extra_functions: list[str] = []
        self.target = self.config.target
        self.profile = self.config.profile
        self.checked = self.config.checked  # + - * stop the program when the result does not fit
        self.debug_info = self.result.debug_info
        self._cur_sp_id: int | None = None
        self._cur_node = None
        self.caller = None  # in a function of the library: who called it, see is_told
        self.lends = False  # lists may be on the graphics card now: see codegen/stay.py
        self._decision_slots: dict[int, str] | None = None
        cache = getattr(result, "_type_cache", None)
        if cache is None:
            cache = ({}, {}, {}, {})
            result._type_cache = cache
        self._type_cache, self._layout_cache, self._memory_cache, self._owned_cache = cache

    divides_wide = False  # the processor asks the runtime to divide numbers of 128 bits

    def builtin_info(self, node) -> dict:
        """Builtin metadata for this node, or empty while an emitter-local `plain` scope suppresses it."""
        node_id = node.node_id if hasattr(node, "node_id") else node
        return {} if node_id in self._plain_nodes else self.tf.builtin_calls.get(node_id, {})

    # ---- types ----
    def ll_type(self, typ: str) -> str:
        cache = self._type_cache
        got = cache.get(typ)
        if got is None:
            from core.layout import ll_type
            got = cache[typ] = ll_type(typ, self.structs, self.enums)
        return got

    def align_of(self, typ: str) -> int:
        return self.elem_size_align(typ)[1]

    def elem_size_align(self, typ: str) -> tuple[int, int]:
        cache = self._layout_cache
        got = cache.get(typ)
        if got is None:
            got = cache[typ] = _layout_size_align(typ, self.structs, self.enums)
        return got

    def int_ll(self, typ: str) -> str:
        return "i"+str(int_bits(typ))

    def enum_variant(self, enum_name: str, variant: str):
        for idx, (vname, payload) in enumerate(self.enums.get(enum_name, ())):
            if vname == variant:
                return idx, payload
        return None, None

    def internal_symbol(self, name: str, needs_wrapper: bool) -> str:
        return f"@kaelo_{name}__impl" if needs_wrapper else f"@kaelo_{name}"

    def field_index(self, struct_name: str, field_name: str) -> int:
        return [name for name, _ in self.structs[struct_name]].index(field_name)

    # ---- low-level helpers ----
    def fresh_tmp(self, prefix: str = "t") -> str:
        return next_tmp(self, prefix)

    def let(self, expr: str, prefix: str = "t") -> str:
        """Emit `%new = expr` and return the new name."""
        self.tmp_counter += 1
        name = f"%{prefix}{self.tmp_counter}"
        self.emit(f"{name} = {expr}")
        return name

    def fresh_label(self, prefix: str) -> str:
        return next_label(self, prefix)

    def fail(self, message: str, node=None):
        sp = node.span if node is not None else None
        nid = node.node_id if node is not None else None
        raise CodegenAbort(Diagnostic(ErrorCode.E401_CODEGEN_UNSUPPORTED, message,
                                       span=sp, node_id=nid))

    def ensure_active(self):
        if not self.started:
            self.lines.append("entry:")
            self.lines.extend("  " + a for a in self.allocas)
            self.started = True
            self.current_label = "entry"
            self.terminated = False
            return
        if self.terminated:
            dead = self.fresh_label("dead")
            self.lines.append(dead + ":")
            self.current_label = dead
            self.terminated = False

    def _dbg_suffix(self) -> str:
        if self.debug_info is None or self._cur_sp_id is None:
            return ""
        sp = getattr(self._cur_node, "span", None) if self._cur_node is not None else getattr(self.fn, "span", None)
        lid = self.debug_info.location(self._cur_sp_id, sp)
        return f", !dbg !{lid}"

    def emit(self, instr: str):
        if not self.started or self.terminated:
            self.ensure_active()
        if self.debug_info is not None and self._cur_sp_id is not None:
            s = instr.lstrip()
            if " = phi " not in s and ", !dbg !" not in s:
                instr = instr + self._dbg_suffix()
        self.lines.append("  " + instr)

    def terminate(self, instr: str):
        if not self.started:
            self.ensure_active()
        if self.debug_info is not None and self._cur_sp_id is not None and ", !dbg !" not in instr:
            instr = instr + self._dbg_suffix()
        self.lines.append("  " + instr)
        self.terminated = True

    def start_block(self, label: str):
        if not self.started:
            self.ensure_active()
        self.lines.append(label + ":")
        self.current_label = label
        self.terminated = False

    def _cstr_const(self, text: str, prefix: str) -> str:
        data = (text + "\x00").encode("utf-8")
        name = f"@.{prefix}{len(self.result.literals)}"
        raw = "".join(f"\\{b:02X}" for b in data)
        self.result.literals.append(f'{name} = private constant [{len(data)} x i8] c"{raw}"')
        return name

    def is_told(self, tf) -> bool:
        """Does this function get one argument more, the place that called it? Those of the library do, to name it when they stop."""
        return self.config.debug_traps and tf.module_id == UNIT

    def caller_of(self, node) -> str:
        """That argument, for a call that stands at `node`: a pointer to a file, a line and a column."""
        if self.caller and of_library(node.span):
            return self.caller
        file, line, col = self._place(node)
        name = f"@.at{len(self.result.literals)}"
        self.result.literals.append(f"{name} = private unnamed_addr constant {PLACE} {{ ptr {file}, i64 {line}, i64 {col} }}")
        return name

    def _place(self, node):
        span = node.span or self.fn.span
        return self._cstr_const(os.path.basename(span.file or "<unknown>"), "tf"), span.line, span.col

    def place_of(self, node) -> str:
        """Where `node` stands, as the arguments of a function that may stop the program there."""
        if self.caller and of_library(node.span):
            file, line, col = (self.load(t, self._gep_field(PLACE, self.caller, i), 8) for i, t in enumerate(("ptr", "i64", "i64")))
        else:
            file, line, col = self._place(node)
        return f"ptr {file}, i64 {line}, i64 {col}"

    def emit_trap(self, reason: str | None = None, node=None):
        if self.config.debug_traps:
            place = self.place_of(node or self._cur_node or self.fn)
            self.emit(f"call void @stop_at(ptr {self._cstr_const(reason or 'guard', 'tr')}, {place})")
        self.emit("call void @llvm.trap()")
        self.terminate("unreachable")

    def runs(self, x) -> bool:
        """Is this statement, or last value of a block, ever reached? `sema/owners/ownership.py` knows, and has not looked at the others."""
        if x.node_id not in self.tf.never_runs:
            return True
        if not self.terminated:
            self.emit_trap("never_runs", x)
        return False

    def guard_fail_if(self, bad: str, reason: str = "guard", node=None):
        """Trap when i1 `bad` is true; continue in a fresh block otherwise."""
        ok = self.fresh_label("ok")
        if self.bail:
            self.terminate(f"br i1 {bad}, label %{self.bail}, label %{ok}")
            return self.start_block(ok)
        trap = self.fresh_label("trap")
        self.terminate(f"br i1 {bad}, label %{trap}, label %{ok}")
        self.start_block(trap)
        self.emit_trap(reason, node)
        self.start_block(ok)

    def guard_ok_if(self, ok_cond: str, reason: str = "guard", node=None):
        ok = self.fresh_label("ok")
        if self.bail:
            self.terminate(f"br i1 {ok_cond}, label %{ok}, label %{self.bail}")
            return self.start_block(ok)
        trap = self.fresh_label("trap")
        self.terminate(f"br i1 {ok_cond}, label %{ok}, label %{trap}")
        self.start_block(trap)
        self.emit_trap(reason, node)
        self.start_block(ok)

    def _remember_old(self):
        """Keep a copy of each parameter that `old(...)` reads, and let the names in there mean that copy."""
        from sema.owners.snapshots import ContractSnapshotPlan, plan_contract_snapshots
        self.promised = self.contract_plan.promised(self.tf, self.profile)
        if not self.promised:
            return
        plan = plan_contract_snapshots(self.tf, tuple(ens for ens, _ in self.promised))
        if not plan:
            return
        given = {p.node_id for p in self.fn.params}
        resolved = {}

        def kept(place):
            decl = self.tf.resolved.get(owner(place).node_id)
            if decl not in given:
                return place
            name = ContractSnapshotPlan.old_name(decl, field_path(place))
            if name not in self.vars:
                self._keep(name, place)
            resolved[place.node_id] = name
            return Var(span=place.span, node_id=place.node_id, name=name)
        self.promised = [(ens, written) for ens, (_, written) in zip(before_call(tuple(ens for ens, _ in self.promised), kept), self.promised)]
        self.tf = replace(self.tf, resolved={**self.tf.resolved, **resolved},
                          builtin_calls={n: b for n, b in self.tf.builtin_calls.items() if n not in resolved or b["kind"] == "lib_copy"})  # `v.len` was computed

    def _keep(self, name, place):
        """A variable with a copy of what the place holds now."""
        typ = self.tf.expr_types[place.node_id]
        elem = slice_elem(typ)
        if elem is not None:
            start, size = self.list_parts(place)
            typ = made("Vec", elem)
            slot = self.scratch(typ, self.duplicate(self.scratch(typ, self.list_value(typ, start, size, size)), typ))
            self.vars[name] = VarLoc("val", made("Slice", elem), self._join_slice((self.load("ptr", slot, 8), size)))
        else:
            stored = all(not isinstance(x, Field) or self.tf.expr_types[x.obj.node_id] in self.structs for x in steps(place))
            there = self.address(place) if stored else self.at(typ, self.lower_expr(place))  # `v.len` is computed
            slot = self.at(typ, self.duplicate(there, typ))
            self.vars[name] = VarLoc("slot", typ, slot)
        if self.owns(typ):
            self.drop_scopes[-1].append((slot, typ))

    def _lower_contract_bool(self, clause) -> str:
        if isinstance(clause, Quantifier):
            is_forall = (clause.kind == "forall")
            res_slot = self.fresh_tmp("qres")
            self.add_entry_alloca(f"{res_slot} = alloca i1, align 1")
            self.emit(f"store i1 {'true' if is_forall else 'false'}, ptr {res_slot}, align 1")
            it = clause.iterable
            is_range = isinstance(it, RangeExpr)
            if is_range:
                lo_v = self.lower_expr(it.start)
                hi_v = self.lower_expr(it.end)
                vty = self.tf.loop_var_types.get(clause.node_id, "usize")
            else:
                sptr, hi_v = self.list_parts(it)
                lo_v, vty = "0", "usize"
                elem_t = list_elem(self.tf.expr_types[it.node_id])
            l_latch, l_end = self.fresh_label("q_latch"), self.fresh_label("q_end")

            def body(idx):
                if is_range:
                    self.vars[clause.node_id] = VarLoc("ssa", vty, idx)
                else:
                    gep = self.let(f"getelementptr inbounds {self.ll_type(elem_t)}, ptr {sptr}, i64 {idx}", "qg")
                    ev = self.get(elem_t, gep)
                    self.vars[clause.node_id] = VarLoc("ssa", elem_t, ev)
                bv = self._lower_contract_bool(clause.body)
                self.vars.pop(clause.node_id, None)
                l_known = self.fresh_label("q_known")  # one element settles the answer
                self.terminate(f"br i1 {bv}, label %{l_latch if is_forall else l_known}, "
                               f"label %{l_known if is_forall else l_latch}")
                self.start_block(l_known)
                self.emit(f"store i1 {'false' if is_forall else 'true'}, ptr {res_slot}, align 1")
                self.terminate(f"br label %{l_end}")
            self.count(vty, lo_v, hi_v, is_range and it.inclusive, body, l_latch, l_end)
            return self.load("i1", res_slot, 1)
        if isinstance(clause, Implies):
            lv = self._lower_contract_bool(clause.left)
            l_rhs = self.fresh_label("imp_rhs")
            l_end = self.fresh_label("imp_end")
            pre = self.current_label
            self.terminate(f"br i1 {lv}, label %{l_rhs}, label %{l_end}")
            self.start_block(l_rhs)
            rv = self._lower_contract_bool(clause.right)
            rhs_end = self.current_label
            self.terminate(f"br label %{l_end}")
            self.start_block(l_end)
            r = self.let(f"phi i1 [ true, %{pre} ], [ {rv}, %{rhs_end} ]", "imp")
            return r
        return self.lower_expr(clause)

    def _decision_slot_map(self) -> dict[int, str]:
        if self._decision_slots is None:
            self._decision_slots = structural_slots(self.tf)
        return self._decision_slots

    def _note_require_decisions(self):
        """Record what this build does with each entry requirement, from the plan it was given."""
        log = getattr(self.result, "decision_log", None)
        if log is None or not self.fn.requires:
            return
        slots = self._decision_slot_map()
        checked = set(self.contract_plan.checked_requires(self.typed, self.tf, self.config))
        export_c = any(a.name == "export_c" for a in self.fn.attributes)
        for i, (clause, text) in enumerate(zip(self.fn.requires, self.tf.requires)):
            slot = slots.get(clause.node_id, f"requires/[{i}]")
            identity = require_id(self.canonical, i, text, slot)
            plan_reason, plan_evidence = self.contract_plan.require_decision(self.tf, i)
            evidence = {
                "profile": self.profile,
                "keep_contracts": self.config.keep_contracts,
                "check_entry_contracts": self.config.check_entry_contracts,
                "checked_build": self.checked,
            }
            for key, value in sorted(plan_evidence.items()):
                evidence[f"plan_{key}"] = value
            if i in checked:
                outcome = "kept"
                if self.profile == "debug":
                    reason = "debug_profile"
                elif export_c and self.config.check_entry_contracts and not self.config.keep_contracts:
                    reason = "export_c_entry_check"
                else:
                    reason = plan_reason or "kept_configured"
            else:
                outcome = "removed"
                if not self.config.keep_contracts:
                    reason = ("unchecked_entry_config" if export_c and not self.config.check_entry_contracts
                              else "release_profile_default")
                else:
                    reason = plan_reason or "no_unproven_callers"
            dependencies = [
                "rule:require-plan-v1",
                f"config:profile={self.profile}",
                f"config:keep_contracts={self.config.keep_contracts}",
                f"config:check_entry_contracts={self.config.check_entry_contracts}",
            ]
            if plan_reason:
                dependencies.append(f"plan:{plan_reason}")
            if plan_reason in ("proven_at_all_callers", "no_unproven_callers"):
                sema_proof = "proven"
            elif plan_reason in ("unproven_call_site", "address_taken_indirect_call",
                                 "entry_point_main", "library_export_public", "export_c_entry"):
                sema_proof = "unproven"
            else:
                sema_proof = "not_evaluated"
            log.record(identity, "require", self.canonical, clause.span.line, text,
                       outcome, reason, evidence=evidence, dependencies=tuple(dependencies),
                       sema_proof=sema_proof, mir_certificate="not_applicable", proof=sema_proof)

    def _note_ensure_decisions(self):
        """Record what this build does with each postcondition, keep or omit."""
        log = getattr(self.result, "decision_log", None)
        if log is None or not self.fn.ensures:
            return
        if self.profile == "debug":
            emitted = set(range(len(self.fn.ensures)))
        else:
            emitted = set(self.contract_plan.kept.get(self.canonical, ()))
        for i, (clause, text) in enumerate(zip(self.fn.ensures, self.tf.ensures)):
            occurrence = sum(1 for t in self.tf.ensures[:i] if t == text)
            identity = ensure_id(self.canonical, occurrence, text)
            plan_reason, plan_evidence = self.contract_plan.ensure_decision(self.tf, i)
            if plan_evidence:
                proven = bool(plan_evidence.get("proven"))
                proof_reason = plan_evidence.get("proof_reason") or raw_proof_reason(proven)
                proof_state = proof_state_from(proven, proof_reason)
                sema_proof = "proven" if proven else "unproven"
            else:
                proof_reason = "not_evaluated"
                proof_state = "not_evaluated"
                sema_proof = "not_evaluated"
            if i in emitted:
                outcome = "kept"
                if self.profile == "debug":
                    reason = "debug_profile"
                else:
                    reason = plan_reason or "kept_ensure"
            else:
                outcome = "removed"
                if self.profile == "debug":
                    reason = "debug_profile"
                else:
                    reason = plan_reason or (
                        "proven_postcondition" if self.config.keep_contracts else "release_profile_default")
            evidence = {"profile": self.profile, "checked_build": self.checked}
            for key, value in sorted(plan_evidence.items()):
                evidence[f"plan_{key}"] = value
            deps = ("rule:ensure-plan-v1", f"config:profile={self.profile}",
                    f"config:keep_contracts={self.config.keep_contracts}")
            log.record(identity, "ensure", self.canonical, clause.span.line, text,
                       outcome, reason,
                       evidence=evidence,
                       dependencies=deps, sema_proof=sema_proof,
                       mir_certificate="not_applicable", proof=proof_state,
                       proof_reason=proof_reason)

    def record_bounds_decision(self, e, outcome: str, reason: str, *, extra: dict | None = None,
                               deps: tuple[str, ...] = (), sema_proof: str | None = None,
                               mir_certificate: str | None = None, proof: str | None = None) -> None:
        """Record what this build does with one Index bounds check at the site that lowered it."""
        log = getattr(self.result, "decision_log", None)
        if log is None:
            return
        slots = self._decision_slot_map()
        slot = slots.get(e.node_id, f"body/index/{e.node_id}")
        text = render(e)
        identity = bounds_id(self.canonical, slot, text)
        evidence = {"profile": self.profile, "checked_build": self.checked}
        facts = {}
        ev_map = getattr(self.tf, "bounds_evidence", None)
        if ev_map is not None:
            raw = ev_map.get(e.node_id)
            if raw:
                facts = {str(k): v for k, v in raw.items()}
        for key in sorted(facts):
            evidence[f"sema_{key}"] = facts[key]
        if extra:
            evidence.update(extra)
        if sema_proof is None:
            sema_proof = "proven" if facts else "unproven"
        if mir_certificate is None:
            mir_certificate = "not_applicable"
        if proof is None:
            if mir_certificate == "certified":
                proof = "proven"
            elif mir_certificate == "not_certified":
                proof = "sema_only" if sema_proof == "proven" else "unproven"
            else:
                proof = "proven" if sema_proof == "proven" else "unproven"
        dependencies = ["rule:bounds-pilot-v1", f"config:profile={self.profile}",
                        f"config:checked={self.checked}", *deps]
        if mir_certificate != "not_applicable":
            dependencies.append(f"mir:certificate={mir_certificate}")
        dependencies += [f"sema:{key}={facts[key]}" for key in sorted(facts)]
        log.record(identity, "bounds", self.canonical, e.span.line, text,
                   outcome, reason, evidence=evidence, dependencies=tuple(dependencies),
                   sema_proof=sema_proof, mir_certificate=mir_certificate, proof=proof)

    def record_builtin_guard_decision(self, e, guard: str, *, mir_certificate: str | None = None) -> None:
        """Record the runtime bounds guard emitted by a builtin method."""
        reason = "debug_profile" if self.profile == "debug" else "kept_builtin_guard"
        self.record_bounds_decision(e, "kept", reason, extra={"guard_kind": guard},
                                    deps=(f"guard:{guard}",), mir_certificate=mir_certificate)

    def _emit_requires(self):
        for i in self.contract_plan.checked_requires(self.typed, self.tf, self.config):
            req, written = self.fn.requires[i], self.tf.requires[i]
            self._cur_node = req
            ok_v = self._lower_contract_bool(req)
            self.guard_ok_if(ok_v, f"'require {written}' does not hold in '{self.fn.name}'", req)

    def _check_promises(self, ret_val: str | None = None):
        if not self.promised:
            return
        res_id = self.tf.result_decl_id
        if ret_val is not None and self.fn.return_type is not None:
            self.vars[res_id] = VarLoc("ssa", self.fn.return_type, ret_val)
        try:
            for ens, written in self.promised:
                self._cur_node = ens
                ok_v = self._lower_contract_bool(ens)
                self.guard_ok_if(ok_v, f"'ensure {written}' does not hold in '{self.fn.name}'", ens)
        finally:
            self.vars.pop(res_id, None)

    def leave(self, value: str | None = None):
        """Return from the function: what was deferred runs, its variables end, and then its promises are checked."""
        self._emit_scope_exit_from(1)
        self._check_promises(value)
        self._end_variables(0)
        if value is not None and self.in_memory(self.fn.return_type):
            self.put(self.fn.return_type, value, "%result")
            value = None
        self.terminate("ret void" if value is None else f"ret {self.ll_type(self.fn.return_type)} {value}")

    def load(self, ty: str, ptr: str, align: int) -> str:
        return self.let(f"load {ty}, ptr {ptr}, align {align}")

    def store(self, ty: str, val: str, ptr: str, align: int):
        self.emit(f"store {ty} {val}, ptr {ptr}, align {align}")

    # ---- prologue / allocas ----
    def _collect_expr_allocas(self, e):
        from core.tree import BlockExpr
        if isinstance(e, BlockExpr):
            typ = self.tf.expr_types.get(e.node_id)
            if typ not in (None, "void"):
                self.allocas.append(self.room(f"%blk_res_{e.node_id}", typ))
            self._collect_stmt_allocas(e.statements)
            self._collect_expr_allocas(e.tail)
            return
        if e is None:
            return
        if isinstance(e, IfExpr):
            typ = self.tf.expr_types.get(e.node_id)
            if typ not in (None, "void"):
                self.allocas.append(self.room(f"%if_res_{e.node_id}", typ))
            self._collect_expr_allocas(e.test)
            self._collect_stmt_allocas(e.then_stmts)
            self._collect_expr_allocas(e.then_expr)
            self._collect_stmt_allocas(e.else_stmts)
            self._collect_expr_allocas(e.else_expr)
            return
        if isinstance(e, Match):
            info = self.tf.match_info.get(e.node_id)
            if info is not None:
                if info["result_type"] != "void":
                    typ = info["result_type"]
                    self.allocas.append(self.room(f"%match_res_{e.node_id}", typ))
                for arm_info in info.get("arms", []):
                    if info.get("mode") == "scalar":
                        bid = arm_info.get("bind_id")
                        if bid is not None and bid not in self._allocated_bindings:
                            self._allocated_bindings.add(bid)
                            st = info["scrutinee_type"]
                            self.allocas.append(self.room(f"%v_{bid}", st))
                        continue
                    for (bind_id, bname, btype, _slot) in arm_info.get("bindings", []):
                        if bname != "_" and bind_id not in self._allocated_bindings:
                            self._allocated_bindings.add(bind_id)
                            self.allocas.append(self.room(f"%v_{bind_id}", btype))
            self._collect_expr_allocas(e.scrutinee)
            for arm in e.arms:
                self._collect_expr_allocas(arm.pattern.guard)
                if arm.body_kind == "expr":
                    self._collect_expr_allocas(arm.body)
                else:
                    self._collect_stmt_allocas(arm.body)
            return
        if isinstance(e, Call):
            bi = self.builtin_info(e)
            if bi.get("kind") == "lib_sort_by":
                for pd, _pn, pt in bi.get("params", []):
                    if pd not in self._allocated_bindings:
                        self._allocated_bindings.add(pd)
                        self.allocas.append(self.room(f"%v_{pd}", pt))
        for ch in operands(e):
            self._collect_expr_allocas(ch)

    def _collect_stmt_allocas(self, stmts):
        for s in stmts:
            if isinstance(s, LetStmt):
                typ = self.tf.decl_types[s.node_id]
                if slice_elem(typ) is not None:
                    self.allocas.append(f"%sp_{s.node_id} = alloca ptr, align 8")
                    self.allocas.append(f"%sl_{s.node_id} = alloca i64, align 8")
                else:
                    self.allocas.append(self.room(f"%v_{s.node_id}", typ))
                self._collect_expr_allocas(s.value)
            elif isinstance(s, TupleLetStmt):
                tl = self.tf.tuple_lets.get(s.node_id, {})
                if tl.get("kind") == "tuple_unpack":
                    for idx_t, (did, _nm, et) in enumerate(tl.get("decls", [])):
                        if did is not None:
                            self.allocas.append(self.room(f"%v_{did}", et))
                        elif self.owns(et):
                            self.allocas.append(self.room(f"%v_disc_{s.node_id}_{idx_t}", et))
                else:
                    for did in (tl.get("left_decl"), tl.get("right_decl")):
                        if did is not None:
                            self.allocas.append(f"%sp_{did} = alloca ptr, align 8")
                            self.allocas.append(f"%sl_{did} = alloca i64, align 8")
                self._collect_expr_allocas(s.value)
            elif isinstance(s, (DeferStmt, LockStmt, UnsafeStmt)):
                self._collect_stmt_allocas(s.body)
            elif isinstance(s, ForStmt):
                self._collect_expr_allocas(s.iterable)
                self._collect_stmt_allocas(s.body)
            elif isinstance(s, ParallelForStmt):
                self._collect_expr_allocas(s.iterable)
                if s.threads is not None:
                    self._collect_expr_allocas(s.threads)
            elif isinstance(s, ParallelScopeStmt):
                pass
            elif isinstance(s, WhileStmt):
                self._collect_expr_allocas(s.test)
                self._collect_stmt_allocas(s.body)
            elif isinstance(s, IfStmt):
                self._collect_expr_allocas(s.test)
                self._collect_stmt_allocas(s.then_body)
                if s.else_body:
                    self._collect_stmt_allocas(s.else_body)
            elif isinstance(s, AssignStmt):
                self._collect_expr_allocas(s.target)
                self._collect_expr_allocas(s.value)
            elif isinstance(s, CompoundAssignStmt):
                self._collect_expr_allocas(s.target)
                self._collect_expr_allocas(s.value)
            elif isinstance(s, ReturnStmt):
                self._collect_expr_allocas(s.value)
            elif isinstance(s, ExprStmt):
                typ = self.tf.expr_types.get(s.expr.node_id, "")
                if self.owns(typ):
                    self.allocas.append(self.room(f"%v_{s.node_id}", typ))
                self._collect_expr_allocas(s.expr)

    def prepare_vars(self) -> list[str]:
        fn = self.fn
        params_ll: list[str] = []
        for p in fn.params:
            pt = self.tf.param_types.get(p.node_id, p.type)
            if slice_elem(pt) is not None:
                self.allocas.append(f"%sp_{p.node_id} = alloca ptr, align 8")
                self.allocas.append(f"%sl_{p.node_id} = alloca i64, align 8")
            elif p.mode != "inout" and not self.in_memory(pt):
                self.allocas.append(self.room(f"%v_{p.node_id}", pt))
        self._collect_stmt_allocas(fn.body)
        for clause in (*fn.requires, *fn.ensures):
            self._collect_expr_allocas(clause)
        for p in fn.params:
            pt = self.tf.param_types.get(p.node_id, p.type)
            if slice_elem(pt) is not None:
                attr = "noalias " if p.mode == "inout" else "readonly nocapture "
                params_ll.append(f"ptr {attr}%arg_{p.node_id}_ptr")
                params_ll.append(f"i64 %arg_{p.node_id}_len")
            elif p.mode == "inout":
                params_ll.append(f"ptr noalias %arg_{p.node_id}")
            else:
                params_ll.append(f"{self.register(pt)} {c_ext(pt)}%arg_{p.node_id}")
        if self.fn.return_type and self.in_memory(self.fn.return_type):
            params_ll.insert(0, "ptr noalias %result")
        if self.is_told(self.tf):
            self.caller = "%caller"
            params_ll.append(f"ptr {self.caller}")
        return params_ll

    def emit_param_stores(self):
        for p in self.fn.params:
            pt = self.tf.param_types.get(p.node_id, p.type)
            if slice_elem(pt) is not None:
                self.emit(f"store ptr %arg_{p.node_id}_ptr, ptr %sp_{p.node_id}, align 8")
                self.emit(f"store i64 %arg_{p.node_id}_len, ptr %sl_{p.node_id}, align 8")
                self.vars[p.node_id] = VarLoc("slice_slot", pt)
            elif p.mode == "inout":
                self.vars[p.node_id] = VarLoc("ref", pt, f"%arg_{p.node_id}")
            elif self.in_memory(pt):  # the caller made it for this call
                self.vars[p.node_id] = VarLoc("slot", pt, f"%arg_{p.node_id}")
            else:
                self.put(pt, f"%arg_{p.node_id}", f"%v_{p.node_id}")
                self.vars[p.node_id] = VarLoc("slot", pt, f"%v_{p.node_id}")

    def generate(self) -> list[str]:
        params_ll = self.prepare_vars()
        gives = self.fn.return_type
        ret_ll = "void" if not gives or self.in_memory(gives) else self.ll_type(gives)
        attr_names = [a.name for a in self.fn.attributes]
        wrapper = self.needs_c_wrapper(self.tf)
        is_export = "export_c" in attr_names
        is_entry = (is_export and not wrapper) or self.fn.name == "main" or "test" in attr_names
        if is_export and not wrapper:
            export = public(self.target)
        elif not is_entry:
            export = "internal "
        else:
            export = ""
        attrs_comment = " ".join("@" + a.name for a in self.fn.attributes)
        sym = self.internal_symbol(self.canonical, wrapper)
        dbg_hdr = ""
        if self.debug_info is not None:
            fn_sp = getattr(self.fn, "span", None)
            self._cur_sp_id = self.debug_info.add_subprogram(
                self.fn.name, sym.lstrip("@"),
                getattr(fn_sp, "file", None), getattr(fn_sp, "line", 1),
            )
            dbg_hdr = f" !dbg !{self._cur_sp_id}"
        header = f"define {export}{c_ext(self.fn.return_type)}{ret_ll} {sym}({', '.join(params_ll)}) #0{dbg_hdr} {{"
        out = [
            f"; function {self.canonical}" + (f" attributes: {attrs_comment}" if attrs_comment else ""),
            header,
        ]
        self.lines.append("entry:")
        self.started = True
        self.current_label = "entry"
        self.terminated = False
        self.lines.extend("  " + a for a in self.allocas)
        self.emit_param_stores()
        self.drop_scopes, self.defer_scopes = [[]], [[]]
        self._note_require_decisions()
        self._note_ensure_decisions()
        self._emit_requires()
        self._remember_old()  # these live until 'ensure' is checked: see leave()
        self.drop_scopes.append([])
        self.defer_scopes.append([])
        self.lends = self.result.card is not None and self.result.card.stay.lends(self.canonical)
        if self.lends and self.result.card.stay.worth_it(self.tf, self.fn.body):
            self.lists_stay()
        for p in self.fn.params:
            pt = self.tf.param_types.get(p.node_id, p.type)
            if self.owns(pt) and not p.mode:
                self._register_drop(p.node_id, pt)
        self.find_tops()
        self.gen_block(self.fn.body)
        if not self.terminated:
            if self.fn.return_type is None:
                self.leave()
            else:
                self.emit_trap("missing_return", self.fn)
        self._cur_sp_id = None
        out.extend(self.lines)
        out.append("}")
        if wrapper:
            out.extend(self.generate_c_wrapper())
        return out
