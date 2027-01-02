"""Pilot MIR -> LLVM backend for a small pure subset of functions.

The pilot covers plain top-level functions whose parameters and result are integer/bool
scalars or read/mutable Slice[T] of integer scalars, with no contracts or attributes, whose
lowered MIR only contains scalar operations, short-circuit/control flow and slice length /
index reads/writes.  Everything else falls back to the existing AST codegen path.

Design constraints:
  * Only `mir.ir`/`mir.lower` are imported lazily when codegen attempts a function; `kaelo check`
    never imports this module or the heavy MIR interpreter.
  * Values live in per-local allocas, so MIR blocks map directly to LLVM blocks without an SSA
    rewrite.  The generated function has the same symbol and parameter ABI as AST codegen.
  * Checked arithmetic, division/shift traps and slice bounds checks match the language rules;
    bounds decisions are recorded in the same per-build DecisionLog as AST codegen.
"""
from __future__ import annotations

from core.c_abi import c_ext
from core.layout import FLOAT_TYPES, INT_TYPES, PRIM_SIZES, enum_slot_count, flat_slot_len, is_pointer
from core.tree import (
    AssignStmt, Binary, BlockExpr, BoolOp, BreakStmt, Call, Cast, ClosureExpr, Compare, CompoundAssignStmt,
    ContinueStmt, DeferStmt, EnumInit, ExprStmt, Field, FieldInit, ForStmt, IfExpr, IfStmt, InOutArg, Index, LetStmt,
    Lit, LockStmt, Match, MatchArm, MatchPattern, MethodCall, Node, PatternBind,
    RangeExpr, ReturnStmt, StructLit, TupleIndex, TupleLetStmt, TupleLit, Unary, UnsafeStmt, Var, WhileStmt, walk,
)
from core.types import array_parts, is_fn_ptr_type, is_owned_type, is_ptr, is_shared, slice_elem, split_tuple_types, vec_elem
from core.ops import DIV_ZERO_TEXT, INT_BITWISE_OPS, INT_OVERFLOW_OPS, INT_PLAIN_OPS, SHIFT_RANGE_TEXT, next_label, next_tmp
from sema.common import int_bits, is_unsigned
from sema.facts.natural import NUMBERS as SORT_NUMBERS
from sema.names.prelude import of_library

PILOT_INT_TYPES = frozenset(t for t in INT_TYPES if PRIM_SIZES.get(t, 16) <= 8)
PILOT_METHOD_TYPES = frozenset(t for t in PILOT_INT_TYPES if int_bits(t) in (32, 64)) | FLOAT_TYPES
_ALLOWED_AST = (
    Lit, Var, Binary, Unary, Cast, Compare, BoolOp, IfExpr, BlockExpr, IfStmt, ForStmt, WhileStmt,
    LetStmt, AssignStmt, CompoundAssignStmt, ReturnStmt, BreakStmt, ContinueStmt, ExprStmt, DeferStmt,
    RangeExpr, Index, Field, Call, StructLit, FieldInit, TupleLit, TupleIndex, TupleLetStmt,
    EnumInit, InOutArg, Match, MatchArm, MatchPattern, MethodCall, PatternBind,
)


class _PilotUnsupported(Exception):
    pass


def _is_int(typ: str | None) -> bool:
    return typ in PILOT_INT_TYPES


def _is_float(typ: str | None) -> bool:
    return typ in FLOAT_TYPES


def _is_numeric(typ: str | None) -> bool:
    return _is_int(typ) or _is_float(typ)


def _is_scalar(typ: str | None) -> bool:
    return _is_numeric(typ) or typ == "bool"


def _is_slice(typ: str | None) -> bool:
    return typ is not None and slice_elem(typ) is not None


def _is_vec(typ: str | None) -> bool:
    """A Vec type; the gate checks that its element can be held by value in the pilot."""
    return typ is not None and vec_elem(typ) is not None


def _pilot_memo(result) -> dict:
    if result is None:
        return {}
    memo = getattr(result, "_pilot_type_memo", None)
    if memo is None:
        try:
            memo = {}
            result._pilot_type_memo = memo
        except (AttributeError, TypeError):
            return {}
    return memo


def _vec_elem_supported(elem: str | None, typed, _seen: frozenset = frozenset(),
                        _memo: dict | None = None) -> bool:
    if elem is None or elem in _seen:
        return False
    if _is_scalar(elem) or elem in ("Str", "String"):
        return True
    key = ("vec", elem) if _memo is not None and not _seen else None
    if key is not None:
        got = _memo.get(key)
        if got is not None:
            return got
    seen = _seen | {elem}
    if _is_slice(elem):
        result = _vec_elem_supported(slice_elem(elem), typed, seen, _memo)
    elif _is_vec(elem):
        result = _vec_elem_supported(vec_elem(elem), typed, seen, _memo)
    elif typed is None:
        result = False
    elif elem == "Arena" or is_shared(elem):
        result = False
    elif _is_data(elem, typed, _memo):
        result = True
    elif elem in typed.structs:
        fields = typed.structs[elem]
        if len(fields) == 1 and fields[0][0] == "__held":
            result = False
        else:
            result = all(_vec_elem_supported(ft, typed, seen, _memo) for _n, ft in fields)
    elif elem in typed.enums:
        if is_pointer(elem, typed.structs, typed.enums):
            result = False
        else:
            result = all(_vec_elem_supported(pt, typed, seen, _memo)
                         for _vn, payload in typed.enums[elem] for pt in payload)
    else:
        parts = split_tuple_types(elem)
        result = all(_vec_elem_supported(pt, typed, seen, _memo)
                     for pt in parts) if parts is not None else False
    if key is not None:
        _memo[key] = result
    return result


def _vec_type_ok(typ: str | None, typed, _memo: dict | None = None) -> bool:
    return _is_vec(typ) and _vec_elem_supported(vec_elem(typ), typed, _memo=_memo)


def _can_clone_type(typ: str, typed) -> bool:
    if typed is None or not is_owned_type(typ, typed.owning_structs):
        return True
    from sema.common import can_clone
    return can_clone(typ, typed.structs, typed.enums)


def _is_plain(typ: str | None) -> bool:
    """Scalar stored by value in pilot allocas (integer/bool or function pointer)."""
    return _is_scalar(typ) or is_fn_ptr_type(typ)


def _is_data(typ: str | None, typed, _memo: dict | None = None) -> bool:
    """Pilot-passable data: scalar/pointer, slice, struct, tuple or fixed array of those."""
    if _is_plain(typ) or _is_slice(typ):
        return True
    if not typ:
        return False
    key = ("data", typ) if _memo is not None else None
    if key is not None:
        got = _memo.get(key)
        if got is not None:
            return got
    structs = typed.structs
    if typ in structs:
        if len(structs[typ]) == 1 and structs[typ][0][0] == "__held":
            result = False            # boxed struct: reference-counted heap cell
        elif is_owned_type(typ, typed.owning_structs):
            result = False
        else:
            result = all(_is_data(ft, typed, _memo) and not is_owned_type(ft, typed.owning_structs)
                         for _n, ft in structs[typ])
    elif (parts := split_tuple_types(typ)) is not None:
        result = all(_is_data(pt, typed, _memo) and not is_owned_type(pt, typed.owning_structs)
                     for pt in parts)
    elif (ap := array_parts(typ)) is not None:
        elem, count = ap
        result = (count >= 0 and _is_data(elem, typed, _memo)
                  and not is_owned_type(elem, typed.owning_structs))
    elif typ in typed.enums:
        if is_pointer(typ, typed.structs, typed.enums):
            result = False            # optional box: a nullable pointer
        elif typed.lies_in_memory(typ) or is_owned_type(typ, typed.owning_structs):
            result = False
        else:
            result = all(_is_data(pt, typed, _memo) and not is_owned_type(pt, typed.owning_structs)
                         for _vn, payload in typed.enums[typ] for pt in payload)
    else:
        # Vec, text and owned values stay on the AST path
        result = False
    if key is not None:
        _memo[key] = result
    return result


def _is_memory(typ: str | None, typed, _memo: dict | None = None) -> bool:
    """Aggregate values the AST ABI passes by address (arrays and what contains one)."""
    if not typ:
        return False
    key = ("memory", typ) if _memo is not None else None
    if key is not None:
        got = _memo.get(key)
        if got is not None:
            return got
    result = typed.lies_in_memory(typ) and (
        _is_data(typ, typed, _memo) or _vec_elem_supported(typ, typed, _memo=_memo))
    if key is not None:
        _memo[key] = result
    return result


def _is_value(typ: str | None, typed, _memo: dict | None = None) -> bool:
    """Register-passed values (scalars, function pointers, plain struct/tuple)."""
    if _is_plain(typ):
        return True
    if not typ or _is_slice(typ):
        return False
    key = ("value", typ) if _memo is not None else None
    if key is not None:
        got = _memo.get(key)
        if got is not None:
            return got
    result = not typed.lies_in_memory(typ) and _is_data(typ, typed, _memo)
    if key is not None:
        _memo[key] = result
    return result


def _loop_may_hoist_index(tf, loop) -> bool:
    """Whether `codegen.clear.plan` could record an index hoist for this loop.

    `clear.Look.index` only asks for an "index" attempt when an `Index` node in the loop
    body/test is not in `tf.bounds_proven`; loops without such a node cannot produce one.
    """
    parts = [loop.body]
    if isinstance(loop, WhileStmt):
        parts.append(loop.test)
    elif isinstance(loop, ForStmt):
        parts.append(loop.iterable)
    proven = tf.bounds_proven
    for part in parts:
        for node in walk(part):
            if isinstance(node, Index) and node.node_id not in proven:
                return True
    return False


def _precheck(emitter, tf) -> str | None:
    """Cheap source-shape gate so unsupported functions never pay for MIR lowering."""
    typed = emitter.typed
    memo = _pilot_memo(emitter.result)
    if not tf.is_method and tf.canonical_name and tf.canonical_name != tf.ast.name:
        return "generic function"
    if tf.ast.name == "main" or tf.ast.name.startswith("__"):
        return "entry point or synthetic function"
    if tf.ast.attributes:
        return "attributes"
    if of_library(tf.ast.span):
        return "library function"
    if tf.ast.return_type not in (None, "void") and not (
            _is_data(tf.ast.return_type, typed, memo)
            or _vec_elem_supported(tf.ast.return_type, typed, _memo=memo)):
        return f"return type {tf.ast.return_type}"
    for p in tf.ast.params:
        pt = tf.param_types.get(p.node_id, p.type)
        if _is_scalar(pt):
            if p.mode not in ("", "inout"):
                return f"parameter mode {p.mode!r}"
        elif _is_slice(pt):
            if p.mode not in ("", "read", "inout"):
                return f"parameter mode {p.mode!r}"
        elif is_fn_ptr_type(pt):
            if p.mode == "inout":
                return f"inout function pointer parameter {p.name}"
        elif _is_vec(pt):
            if not _vec_elem_supported(vec_elem(pt), typed, _memo=memo):
                return f"parameter {p.name} type {pt}"
            if p.mode not in ("", "read", "inout"):
                return f"parameter {p.name} mode {p.mode!r}"
        elif _vec_elem_supported(pt, typed, _memo=memo):
            if p.mode not in ("", "read", "inout"):
                return f"parameter {p.name} mode {p.mode!r}"
        elif _is_data(pt, typed, memo) and not is_owned_type(pt, typed.owning_structs):
            if p.mode not in ("", "inout"):
                return f"parameter {p.name} mode {p.mode!r}"
        else:
            return f"parameter {p.name} type {pt}"
    if tf.parallel_info:
        return "parallel code outside pilot"
    loops = []
    for node in walk(tf.ast.body):
        if isinstance(node, ClosureExpr):
            info = getattr(tf, "closures", {}).get(node.node_id) or {}
            if info.get("kind") != "sort_by":
                return "source node ClosureExpr outside pilot"
            continue
        if not isinstance(node, _ALLOWED_AST):
            return f"source node {type(node).__name__} outside pilot"
        if isinstance(node, Field) and node.name != "len":
            obj_t = tf.expr_types.get(node.obj.node_id)
            if obj_t not in typed.structs:
                return "field access outside pilot"
        elif isinstance(node, (ForStmt, WhileStmt)):
            loops.append(node)
    if emitter.config.profile != "debug" and loops:
        from codegen.clear import plan as clear_plan
        for node in loops:
            if _loop_may_hoist_index(tf, node):
                hoist = clear_plan(tf, typed, node, emitter.config.checked)
                if hoist is not None and any(kind == "index" for kind, *_ in hoist.tried):
                    return "loop bounds hoist plan outside pilot"
    return None


class _Gate:
    """Shared type predicates for the per-instruction checks of `_mir_gate`."""

    def __init__(self, typed, evidence, memo: dict | None = None):
        self.typed, self.evidence, self.locals = typed, evidence, {}
        self._types: dict[tuple[str | None, int], bool] = {}
        self.memo = {} if memo is None else memo

    @staticmethod
    def p_dest_mismatch(locs, dest, typ):
        return dest not in locs or locs[dest].typ != typ

    def _seen_type(self, t: str | None, which: int, make) -> bool:
        key = (t, which)
        cache = self._types
        if key not in cache:
            cache[key] = make()
        return cache[key]

    def vec_type_ok(self, t: str | None) -> bool:
        return _vec_type_ok(t, self.typed, self.memo)

    def vec_supported(self, t: str | None) -> bool:
        return _vec_elem_supported(t, self.typed, _memo=self.memo)

    def value_type(self, t: str | None) -> bool:
        def make():
            if self.typed is None:
                return _is_scalar(t) or _is_plain(t)
            return (_is_scalar(t) or _is_value(t, self.typed, self.memo)
                    or _vec_elem_supported(t, self.typed, _memo=self.memo))
        return self._seen_type(t, 0, make)

    def memory_type(self, t: str | None) -> bool:
        return self._seen_type(
            t, 1, lambda: self.typed is not None and _is_memory(t, self.typed, self.memo))

    def data_type(self, t: str | None) -> bool:
        return self._seen_type(t, 2, lambda: self.value_type(t) or self.memory_type(t))


def _gate_aggregate(ctx: _Gate, instr):
    from mir.ir import EnumTest, GetField, GetTuple, GetVariantField, MakeEnum, MakeStruct, MakeTuple, ReleaseVariant
    typed, locals_, data_type = ctx.typed, ctx.locals, ctx.data_type
    if isinstance(instr, (MakeStruct, GetField, MakeTuple, GetTuple)):
        if typed is None:
            return f"{type(instr).__name__} requires a typed program"
        if isinstance(instr, MakeStruct):
            if instr.typ not in typed.structs or not data_type(instr.typ) or instr.typ in typed.enums:
                return f"struct type {instr.typ}"
            expected = [ft for _n, ft in typed.structs[instr.typ]]
            actual = [locals_[lid].typ for lid in instr.fields if lid in locals_]
            if len(actual) != len(expected) or len(instr.fields) != len(expected) or actual != expected:
                return "MakeStruct field types"
        elif isinstance(instr, GetField):
            if not data_type(instr.typ) or instr.typ not in typed.structs:
                return f"GetField type {instr.typ}"
            fields = [ft for _n, ft in typed.structs[instr.typ]]
            if not 0 <= instr.field < len(fields):
                return "GetField index"
            if instr.dest in locals_ and locals_[instr.dest].typ != fields[instr.field]:
                return "GetField destination type"
        elif isinstance(instr, MakeTuple):
            parts = split_tuple_types(instr.typ)
            if parts is None or not data_type(instr.typ):
                return f"tuple type {instr.typ}"
            actual = [locals_[lid].typ for lid in instr.items if lid in locals_]
            if len(actual) != len(parts) or actual != list(parts):
                return "MakeTuple item types"
        elif isinstance(instr, GetTuple):
            obj = locals_.get(instr.obj)
            parts = split_tuple_types(obj.typ) if obj else None
            if parts is None or not 0 <= instr.index < len(parts):
                return "GetTuple index"
            if instr.dest in locals_ and locals_[instr.dest].typ != parts[instr.index]:
                return "GetTuple destination type"
        return None
    if isinstance(instr, (MakeEnum, EnumTest, GetVariantField, ReleaseVariant)):
        if typed is None:
            return f"{type(instr).__name__} requires a typed program"
        if instr.typ not in typed.enums or not data_type(instr.typ):
            return f"enum type {instr.typ}"
        variants = typed.enums[instr.typ]
        if isinstance(instr, MakeEnum):
            if not 0 <= instr.variant < len(variants):
                return "MakeEnum variant"
            payload = variants[instr.variant][1]
            actual = [locals_[lid].typ for lid in instr.fields if lid in locals_]
            if len(actual) != len(payload) or actual != list(payload):
                return "MakeEnum field types"
        elif isinstance(instr, EnumTest):
            if not 0 <= instr.variant < len(variants):
                return "EnumTest variant"
            if instr.dest not in locals_ or locals_[instr.dest].typ != "bool":
                return "EnumTest destination type"
        elif isinstance(instr, GetVariantField):
            if not 0 <= instr.variant < len(variants):
                return "GetVariantField variant"
            payload = variants[instr.variant][1]
            if not 0 <= instr.field < len(payload):
                return "GetVariantField field"
            if instr.dest in locals_ and locals_[instr.dest].typ != payload[instr.field]:
                return "GetVariantField destination type"
        else:
            loc = locals_.get(instr.local)
            if loc is None or loc.typ != instr.typ or not loc.owned:
                return "ReleaseVariant local type"
            if not 0 <= instr.variant < len(variants):
                return "ReleaseVariant variant"
            payload = variants[instr.variant][1]
            if (not isinstance(instr.keep, tuple) or len(set(instr.keep)) != len(instr.keep)
                    or any(not 0 <= i < len(payload) for i in instr.keep)):
                return "ReleaseVariant keep"
        return None
    return None


def _gate_callable(ctx: _Gate, instr):
    from mir.ir import Call as MCall, FnRef, Invoke
    typed, locals_, data_type, memory_type = ctx.typed, ctx.locals, ctx.data_type, ctx.memory_type
    if isinstance(instr, FnRef):
        dest = locals_.get(instr.dest)
        if dest is None or not is_fn_ptr_type(dest.typ):
            return "FnRef destination type"
        if typed is None:
            return "typed program required for function references"
        callee = typed.functions.get(instr.callee)
        if callee is None:
            return f"FnRef to unknown function {instr.callee}"
        if of_library(callee.ast.span) or callee.ast.attributes or callee.ast.name == "main":
            return "FnRef callee outside pilot"
        if callee.ast.return_type not in (None, "void") and not _is_scalar(callee.ast.return_type):
            return f"FnRef callee return type {callee.ast.return_type}"
        if any(p.mode == "inout" or not _is_scalar(callee.param_types.get(p.node_id, p.type))
               for p in callee.ast.params):
            return "FnRef callee parameters outside pilot"
        return None
    if isinstance(instr, Invoke):
        if instr.return_type is not None and not _is_scalar(instr.return_type):
            return f"invoke return type {instr.return_type}"
        floc = locals_.get(instr.func)
        if floc is None or not is_fn_ptr_type(floc.typ):
            return "invoke target is not a function pointer local"
        for alid in instr.args:
            aloc = locals_.get(alid)
            if aloc is None or not _is_scalar(aloc.typ):
                return "invoke argument type"
        return None
    if isinstance(instr, MCall):
        if typed is None:
            return "typed program required for calls"
        if instr.return_type is not None and not (
                (data_type(instr.return_type) and not _is_slice(instr.return_type))
                or ctx.vec_type_ok(instr.return_type)):
            return f"call return type {instr.return_type}"
        if memory_type(instr.return_type) and instr.dest is None:
            return "call with memory result needs destination"
        for alid in instr.args:
            aloc = locals_.get(alid)
            if aloc is None or not (data_type(aloc.typ) or _is_slice(aloc.typ)
                                    or ctx.vec_type_ok(aloc.typ)):
                return "call argument type"
        callee = typed.functions.get(instr.callee)
        if callee is None:
            return f"call to unknown function {instr.callee}"
        if callee.ast.attributes:
            return "callee has attributes"
        if callee.ast.name == "main":
            return "call to main"
        cparams = [callee.param_types.get(p.node_id, p.type) for p in callee.ast.params]
        if len(cparams) != len(instr.args) or any(
                not (data_type(t) or _is_slice(t) or ctx.vec_type_ok(t)) for t in cparams):
            return "callee parameters outside pilot"
        callee_modes = [p.mode for p in callee.ast.params]
        if any(mode not in ("", "read", "inout") for mode in callee_modes):
            return "callee parameter mode"
        for arg_index, caller_lid in instr.inout:
            if not 0 <= arg_index < len(cparams) or caller_lid not in locals_:
                return "call with inout arguments"
            if callee_modes[arg_index] != "inout":
                return "call with inout arguments"
            if locals_[caller_lid].typ != cparams[arg_index]:
                return "call with inout arguments"
        inout_indices = {arg_index for arg_index, _lid in instr.inout}
        for i, mode in enumerate(callee_modes):
            if mode == "inout" and i not in inout_indices:
                return "call with inout arguments"
        if callee.ast.return_type not in (None, "void") and not (
                (data_type(callee.ast.return_type) and not _is_slice(callee.ast.return_type))
                or ctx.vec_type_ok(callee.ast.return_type)):
            return f"callee return type {callee.ast.return_type}"
        return None
    return None


def _gate_text(ctx: _Gate, instr):
    from mir.ir import TextConvert, TextEqual, TextLength
    typed, locals_ = ctx.typed, ctx.locals
    if typed is None:
        return "text requires a typed program"
    if isinstance(instr, TextLength):
        src = locals_.get(instr.source)
        dest = locals_.get(instr.dest)
        if instr.operand_typ not in ("Str", "String") or src is None or src.typ != instr.operand_typ:
            return "TextLength source type"
        if dest is None or dest.typ != "usize":
            return "TextLength destination type"
    elif isinstance(instr, TextEqual):
        left, right = locals_.get(instr.left), locals_.get(instr.right)
        dest = locals_.get(instr.dest)
        if left is None or right is None or left.typ not in ("Str", "String") \
                or right.typ not in ("Str", "String"):
            return "TextEqual operand type"
        if dest is None or dest.typ != "bool":
            return "TextEqual destination type"
    elif isinstance(instr, TextConvert):
        src, dest = locals_.get(instr.source), locals_.get(instr.dest)
        if instr.from_typ not in ("Str", "String") or instr.to_typ not in ("Str", "String"):
            return "TextConvert type"
        if src is None or dest is None or src.typ != instr.from_typ or dest.typ != instr.to_typ:
            return "TextConvert endpoints"
    return None


def _gate_scalar(instr):
    from mir.ir import Binary as MBinary, Cast as MCast, Compare as MCompare, Unary as MUnary
    from mir.scalars import FLOAT_BINARY_OPS, INT_BINARY_OPS
    if isinstance(instr, MBinary):
        if _is_float(instr.typ):
            if instr.op not in FLOAT_BINARY_OPS:
                return f"float binary operator {instr.op!r}"
        elif _is_int(instr.typ):
            if instr.op not in INT_BINARY_OPS:
                return f"integer binary operator {instr.op!r}"
        else:
            return f"binary type {instr.typ}"
    elif isinstance(instr, MUnary):
        if instr.op == "not":
            if instr.typ != "bool":
                return "not on non-bool"
        elif instr.op == "~":
            if not _is_int(instr.typ):
                return f"unary type {instr.typ}"
        elif instr.op == "-":
            if not _is_numeric(instr.typ):
                return f"unary type {instr.typ}"
    elif isinstance(instr, MCompare):
        if not _is_scalar(instr.operand_typ):
            return f"compare type {instr.operand_typ}"
        if instr.operand_typ == "bool" and instr.op not in ("==", "!="):
            return "ordered bool comparison"
    elif isinstance(instr, MCast):
        if not (_is_numeric(instr.from_typ) and _is_numeric(instr.to_typ)):
            return "non-numeric cast"
        if instr.checked and not (_is_int(instr.from_typ) and _is_int(instr.to_typ)):
            return "checked cast outside integers"
    return None


def _gate_builtin_slice(ctx: _Gate, instr):
    typed, locals_, memory_type = ctx.typed, ctx.locals, ctx.memory_type
    if instr.kind == "slice_view":
        if typed is None:
            return "slice_view requires a typed program"
        if not instr.has_receiver or not instr.args:
            return "slice_view receiver"
        full = bool(dict(instr.meta).get("full"))
        if len(instr.args) != (1 if full else 3):
            return "slice_view arity"
        recv = locals_.get(instr.args[0])
        if recv is None:
            return "slice_view receiver type"
        if _is_slice(recv.typ):
            elem = slice_elem(recv.typ)
        elif _is_vec(recv.typ):
            elem = vec_elem(recv.typ)
        elif memory_type(recv.typ) and array_parts(recv.typ) is not None:
            elem = array_parts(recv.typ)[0]
        else:
            return "slice_view receiver type"
        if not ctx.vec_supported(elem) or instr.result_typ != f"Slice[{elem}]":
            return "slice_view result type"
        if instr.dest not in locals_ or locals_[instr.dest].typ != instr.result_typ:
            return "slice_view destination type"
        if not full:
            for lid in instr.args[1:]:
                bloc = locals_.get(lid)
                if bloc is None or not _is_int(bloc.typ):
                    return "slice_view bound type"
        return None
    if instr.kind in ("slice_first", "slice_last"):
        if typed is None:
            return f"{instr.kind} requires a typed program"
        if not instr.has_receiver or len(instr.args) != 1:
            return f"{instr.kind} receiver"
        recv = locals_.get(instr.args[0])
        if recv is None:
            return f"{instr.kind} receiver type"
        if _is_slice(recv.typ):
            elem = slice_elem(recv.typ)
        elif _is_vec(recv.typ):
            elem = vec_elem(recv.typ)
        elif memory_type(recv.typ) and array_parts(recv.typ) is not None:
            elem = array_parts(recv.typ)[0]
        else:
            return f"{instr.kind} receiver type"
        opt = instr.result_typ
        if _is_numeric(elem) and opt in typed.enums and not typed.lies_in_memory(opt):
            names = {vn for vn, _p in typed.enums[opt]}
            if {"Some", "None"} <= names and instr.dest in locals_ \
                    and locals_[instr.dest].typ == opt:
                return None
        return f"{instr.kind} result type {opt}"
    if instr.kind == "__iter_item":
        if not instr.has_receiver or len(instr.args) != 2:
            return "__iter_item signature"
        recv = locals_.get(instr.args[0])
        idx = locals_.get(instr.args[1])
        if recv is None or idx is None or not _is_int(idx.typ):
            return "__iter_item types"
        if _is_slice(recv.typ):
            elem = slice_elem(recv.typ)
        elif _is_vec(recv.typ):
            elem = vec_elem(recv.typ)
        elif memory_type(recv.typ) and array_parts(recv.typ) is not None:
            elem = array_parts(recv.typ)[0]
        else:
            return "__iter_item receiver type"
        if not ctx.vec_supported(elem) \
                or instr.result_typ != elem \
                or instr.dest not in locals_ or locals_[instr.dest].typ != elem:
            return "__iter_item element type"
        return None
    if instr.kind == "vec_sort":
        if not instr.has_receiver or len(instr.args) != 1 or instr.result_typ is not None \
                or instr.dest is not None:
            return "vec_sort signature"
        recv = locals_.get(instr.args[0])
        if recv is None or not memory_type(recv.typ) \
                or array_parts(recv.typ) is None:
            return "vec_sort receiver type"
        elem, count = array_parts(recv.typ)
        if not _is_numeric(elem) or count <= 0 or elem not in SORT_NUMBERS:
            return f"vec_sort element type {elem}"
        if dict(instr.meta).get("elem") not in (None, elem):
            return "vec_sort metadata"
        return None
    if instr.kind in ("slice_fill", "slice_swap", "slice_copy_from_slice"):
        if not instr.has_receiver or instr.result_typ is not None or instr.dest is not None:
            return f"{instr.kind} result outside pilot"
        if len(instr.args) < 1:
            return f"{instr.kind} receiver"
        recv = locals_.get(instr.args[0])
        if recv is None or not _is_slice(recv.typ):
            return f"{instr.kind} receiver type"
        elem = slice_elem(recv.typ)
        if not _is_numeric(elem):
            return f"{instr.kind} element type"
        if instr.kind == "slice_fill":
            val = locals_.get(instr.args[1]) if len(instr.args) == 2 else None
            if val is None or val.typ != elem:
                return "slice_fill value type"
        elif instr.kind == "slice_swap":
            if len(instr.args) != 3:
                return "slice_swap arity"
            for lid in instr.args[1:]:
                iloc = locals_.get(lid)
                if iloc is None or not _is_int(iloc.typ):
                    return "slice_swap index type"
        else:
            other = locals_.get(instr.args[1]) if len(instr.args) == 2 else None
            if other is None or other.typ != recv.typ:
                return "slice_copy_from_slice operand type"
        return None
    if instr.kind == "array_of":
        if typed is None:
            return "array_of requires a typed program"
        ap = array_parts(instr.result_typ)
        if ap is None or not memory_type(instr.result_typ):
            return f"array_of type {instr.result_typ}"
        elem, count = ap
        if instr.has_receiver or len(instr.args) != count:
            return "array_of arity"
        if any(locals_.get(lid) is None or locals_[lid].typ != elem
               for lid in instr.args):
            return "array_of element type"
        return None


def _gate_builtin_index(ctx: _Gate, instr):
    locals_, evidence, data_type, memory_type = ctx.locals, ctx.evidence, ctx.data_type, ctx.memory_type
    p_dest_mismatch = ctx.p_dest_mismatch
    if instr.kind not in ("lib_len", "__getitem", "__setitem"):
        return f"builtin {instr.kind}"
    if not instr.has_receiver or not instr.args:
        return f"builtin {instr.kind} receiver"
    recv = locals_.get(instr.args[0])
    if recv is None:
        return f"builtin {instr.kind} receiver type"
    is_arr = memory_type(recv.typ) and array_parts(recv.typ) is not None
    is_vec = _is_vec(recv.typ)
    if not (_is_slice(recv.typ) or is_arr or is_vec):
        return f"builtin {instr.kind} receiver type"
    if instr.kind == "lib_len":
        if len(instr.args) != 1 or instr.result_typ != "usize":
            return "lib_len signature"
        return None
    if _is_slice(recv.typ) and not _is_numeric(slice_elem(recv.typ)):
        return f"{instr.kind} element type {slice_elem(recv.typ)}"
    if len(instr.args) != (2 if instr.kind == "__getitem" else 3):
        return f"{instr.kind} arity"
    elem = slice_elem(recv.typ) if _is_slice(recv.typ) else vec_elem(recv.typ) if is_vec else array_parts(recv.typ)[0]
    if is_arr and not data_type(elem):
        return f"{instr.kind} element type {elem}"
    if is_vec and not ctx.vec_supported(elem):
        return f"{instr.kind} element type {elem}"
    idx = locals_.get(instr.args[1])
    if idx is None or not _is_int(idx.typ):
        return f"{instr.kind} index type"
    meta = dict(instr.meta)
    internal = bool(meta.get("internal")) and is_vec
    if meta.get("internal") and not is_vec:
        return f"{instr.kind} internal access on non-Vec"
    site = meta.get("check_site")
    if not internal and (type(site) is not int or site not in evidence):
        return f"{instr.kind} lacks check_site evidence"
    if instr.kind == "__getitem":
        if instr.result_typ != elem or instr.dest is None:
            return "__getitem result"
        if memory_type(elem) and p_dest_mismatch(locals_, instr.dest, elem):
            return "__getitem destination type"
        if is_vec and not internal and not meta.get("alias") and not _can_clone_type(elem, ctx.typed):
            return f"__getitem of non-cloneable element {elem}"
    else:
        value = locals_.get(instr.args[2])
        if value is None or value.typ != elem:
            return "__setitem value type"
        if _is_slice(recv.typ):
            if instr.result_typ is not None:
                return "__setitem result outside pilot"
        elif instr.result_typ != recv.typ or instr.dest is None:
            return "__setitem result outside pilot"
    return None


VEC_OWNED_KINDS = ("vec_new", "vec_push", "vec_pop", "vec_clear", "vec_reserve", "vec_capacity",
                   "vec_truncate", "vec_swap", "vec_swap_remove", "vec_clone", "deep_clone", "__clone",
                   "vec_try_pop", "vec_resize", "vec_reverse", "vec_extend_from_slice", "vec_sort")

TEXT_PILOT_KINDS = frozenset({
    "lib_new", "lib_from_str", "lib_str_clone", "lib_as_str", "lib_as_bytes",
    "lib_push_str", "lib_push_i64", "lib_push_u64", "lib_push_byte", "lib_push_word",
    "lib_word_at", "lib_str_contains", "lib_str_starts_with", "lib_str_ends_with",
    "lib_cmp", "lib_eq", "lib_trim", "lib_cut", "lib_split",
    "lib_text_i64", "lib_text_u64",
    "lib_print_str", "lib_println_str", "lib_eprintln",
})


def _gate_owned(ctx: _Gate, instr):
    from mir.ir import Drop, Forget, Move
    locals_ = ctx.locals
    if isinstance(instr, Move):
        dest, source = locals_.get(instr.dest), locals_.get(instr.source)
        if dest is None or source is None:
            return "move of unknown local"
        if not ctx.vec_supported(dest.typ) or dest.typ != source.typ:
            return f"move of {dest.typ} outside pilot"
        return None
    loc = locals_.get(instr.local)
    if loc is None:
        return f"{type(instr).__name__.lower()} of unknown local"
    if not loc.owned or not ctx.vec_supported(loc.typ):
        return f"{type(instr).__name__.lower()} of {loc.typ} outside pilot"
    return None


def _gate_owned_vec(kind: str, recv, locals_) -> str | None:
    if recv is None or not _is_vec(recv.typ):
        return f"{kind} receiver type"
    return None


def _gate_builtin_vec(ctx: _Gate, instr):
    typed, locals_ = ctx.typed, ctx.locals
    kind = instr.kind
    if kind == "vec_new":
        if typed is None:
            return "vec_new requires a typed program"
        if instr.has_receiver:
            return "vec_new receiver"
        elem = vec_elem(instr.result_typ or "")
        if not ctx.vec_supported(elem):
            return f"vec_new element type {elem}"
        cap = bool(dict(instr.meta).get("has_capacity"))
        if cap:
            if len(instr.args) != 1:
                return "vec_new arity"
            aloc = locals_.get(instr.args[0])
            if aloc is None or not _is_int(aloc.typ):
                return "vec_new capacity type"
        elif instr.args:
            return "vec_new arity"
        return None
    if kind in ("__clone", "vec_clone", "deep_clone"):
        if not instr.has_receiver or len(instr.args) != 1:
            return f"{kind} receiver"
        recv = locals_.get(instr.args[0])
        if recv is None or not _is_vec(recv.typ):
            return f"{kind} receiver type"
        if instr.result_typ != recv.typ or instr.dest is None:
            return f"{kind} result type"
        dest = locals_.get(instr.dest)
        if dest is None or dest.typ != recv.typ:
            return f"{kind} destination type"
        elem = vec_elem(recv.typ)
        if typed is not None and is_owned_type(elem, typed.owning_structs):
            from sema.common import can_clone
            if not can_clone(elem, typed.structs, typed.enums):
                return f"{kind} element cannot clone"
        return None
    if not instr.has_receiver or not instr.args:
        return f"{kind} receiver"
    recv = locals_.get(instr.args[0])
    why = _gate_owned_vec(kind, recv, locals_)
    if why:
        return why
    elem = vec_elem(recv.typ)
    if not ctx.vec_supported(elem):
        return f"{kind} element type {elem}"
    owned_elem = typed is not None and is_owned_type(elem, typed.owning_structs)
    if kind == "vec_push":
        if len(instr.args) != 2 or instr.result_typ is not None or instr.dest is not None:
            return "vec_push signature"
        v = locals_.get(instr.args[1])
        if v is None or v.typ != elem:
            return "vec_push value type"
        if owned_elem and (not v.owned or 1 not in instr.moved):
            return "vec_push move of owned element"
    elif kind == "vec_pop":
        if len(instr.args) != 1 or instr.result_typ != elem or instr.dest is None:
            return "vec_pop signature"
        d = locals_.get(instr.dest)
        if d is None or d.typ != elem:
            return "vec_pop destination type"
    elif kind == "vec_clear":
        if len(instr.args) != 1 or instr.result_typ is not None or instr.dest is not None:
            return "vec_clear signature"
    elif kind == "vec_capacity":
        if len(instr.args) != 1 or instr.result_typ != "usize" or instr.dest is None:
            return "vec_capacity signature"
        d = locals_.get(instr.dest)
        if d is None or d.typ != "usize":
            return "vec_capacity destination type"
    elif kind == "vec_reserve":
        if len(instr.args) != 2 or instr.result_typ is not None or instr.dest is not None:
            return "vec_reserve signature"
        n = locals_.get(instr.args[1])
        if n is None or not _is_int(n.typ):
            return "vec_reserve capacity type"
    elif kind == "vec_truncate":
        if len(instr.args) != 2 or instr.result_typ is not None or instr.dest is not None:
            return "vec_truncate signature"
        n = locals_.get(instr.args[1])
        if n is None or not _is_int(n.typ):
            return "vec_truncate length type"
    elif kind == "vec_swap":
        if len(instr.args) != 3 or instr.result_typ is not None or instr.dest is not None:
            return "vec_swap signature"
        for aid in instr.args[1:]:
            il = locals_.get(aid)
            if il is None or not _is_int(il.typ):
                return "vec_swap index type"
    elif kind == "vec_swap_remove":
        if len(instr.args) != 2 or instr.result_typ != elem or instr.dest is None:
            return "vec_swap_remove signature"
        il = locals_.get(instr.args[1])
        if il is None or not _is_int(il.typ):
            return "vec_swap_remove index type"
        d = locals_.get(instr.dest)
        if d is None or d.typ != elem:
            return "vec_swap_remove destination type"
    elif kind == "vec_try_pop":
        if len(instr.args) != 1 or instr.dest is None or typed is None:
            return "vec_try_pop signature"
        opt = instr.result_typ
        if opt not in typed.enums or typed.lies_in_memory(opt) \
                or is_pointer(opt, typed.structs, typed.enums):
            return "vec_try_pop result type"
        names = {vn for vn, _payload in typed.enums[opt]}
        if not ({"Some", "None"} <= names):
            return "vec_try_pop result enum"
        d = locals_.get(instr.dest)
        if d is None or d.typ != opt:
            return "vec_try_pop destination type"
    elif kind == "vec_resize":
        if len(instr.args) != 3 or instr.result_typ is not None or instr.dest is not None:
            return "vec_resize signature"
        n = locals_.get(instr.args[1])
        v = locals_.get(instr.args[2])
        if n is None or not _is_int(n.typ):
            return "vec_resize length type"
        if v is None or v.typ != elem:
            return "vec_resize value type"
        if owned_elem and (not v.owned or 2 not in instr.moved):
            return "vec_resize move of owned element"
        if owned_elem and not _can_clone_type(elem, typed):
            return "vec_resize of non-cloneable element"
    elif kind == "vec_reverse":
        if len(instr.args) != 1 or instr.result_typ is not None or instr.dest is not None:
            return "vec_reverse signature"
    elif kind == "vec_sort":
        if len(instr.args) != 1 or instr.result_typ is not None or instr.dest is not None:
            return "vec_sort signature"
        if not (_is_numeric(elem) and elem in SORT_NUMBERS):
            return f"vec_sort element type {elem}"
    elif kind == "vec_extend_from_slice":
        if len(instr.args) != 2 or instr.result_typ is not None or instr.dest is not None:
            return "vec_extend_from_slice signature"
        other = locals_.get(instr.args[1])
        if other is None:
            return "vec_extend_from_slice source type"
        if _is_slice(other.typ):
            other_elem = slice_elem(other.typ)
            if other_elem != elem:
                return "vec_extend_from_slice source type"
        elif _is_vec(other.typ):
            if vec_elem(other.typ) != elem or not ctx.vec_type_ok(other.typ):
                return "vec_extend_from_slice source type"
        elif typed is not None and typed.lies_in_memory(other.typ) and array_parts(other.typ) is not None:
            if array_parts(other.typ)[0] != elem:
                return "vec_extend_from_slice source type"
        else:
            return "vec_extend_from_slice source type"
        if owned_elem and not _can_clone_type(elem, typed):
            return "vec_extend_from_slice of non-cloneable element"
    else:
        return f"builtin {kind}"
    return None


def _gate_builtin_sort_by(ctx: _Gate, instr):
    typed, locals_ = ctx.typed, ctx.locals
    if typed is None:
        return "sort_by requires a typed program"
    if not instr.has_receiver or not instr.args:
        return "sort_by receiver"
    recv = locals_.get(instr.args[0])
    if recv is None:
        return "sort_by receiver type"
    if _is_vec(recv.typ):
        elem = vec_elem(recv.typ)
    elif _is_slice(recv.typ):
        elem = slice_elem(recv.typ)
    elif ctx.memory_type(recv.typ) and array_parts(recv.typ) is not None:
        elem = array_parts(recv.typ)[0]
    else:
        return "sort_by receiver type"
    if not ctx.vec_supported(elem):
        return f"sort_by element type {elem}"
    meta = dict(instr.meta)
    closure = meta.get("closure")
    if not isinstance(closure, str):
        return "sort_by closure metadata"
    if meta.get("natural"):
        if not (_is_numeric(elem) and elem in SORT_NUMBERS):
            return f"sort_by element type {elem}"
        if len(instr.args) != 1:
            return "sort_by natural capture"
        return None
    return None


def _gate_builtin_clone_value(ctx: _Gate, instr):
    typed, locals_ = ctx.typed, ctx.locals
    if not instr.has_receiver or len(instr.args) != 1 or instr.dest is None:
        return f"{instr.kind} signature"
    recv = locals_.get(instr.args[0])
    dest = locals_.get(instr.dest)
    if recv is None or dest is None or dest.typ != recv.typ or instr.result_typ != recv.typ:
        return f"{instr.kind} types"
    if typed is None or not ctx.vec_supported(recv.typ):
        return f"{instr.kind} type {recv.typ}"
    if is_owned_type(recv.typ, typed.owning_structs):
        from sema.common import can_clone
        if not can_clone(recv.typ, typed.structs, typed.enums):
            return f"{instr.kind} type cannot clone"
    return None


def _gate_builtin_text(ctx: _Gate, instr):
    typed, locals_ = ctx.typed, ctx.locals
    if typed is None:
        return f"{instr.kind} requires a typed program"
    for lid in (*instr.args, *(() if instr.dest is None else (instr.dest,))):
        loc = locals_.get(lid)
        if loc is None or not (ctx.vec_supported(loc.typ) or _is_slice(loc.typ)):
            return f"{instr.kind} local type"
    return None


def _gate_intrinsic(ctx: _Gate, instr):
    from mir.scalars import method_result
    typed, locals_ = ctx.typed, ctx.locals
    if typed is None:
        return "Intrinsic requires a typed program"
    if instr.operand_typ not in PILOT_METHOD_TYPES or instr.result_typ not in PILOT_METHOD_TYPES | {"bool"}:
        return f"Intrinsic type {instr.operand_typ} -> {instr.result_typ}"
    if method_result(instr.name, instr.operand_typ, len(instr.args)) != instr.result_typ:
        return f"Intrinsic signature {instr.name}"
    for i, aid in enumerate(instr.args):
        loc = locals_.get(aid)
        if loc is None or loc.typ != instr.operand_typ:
            return f"Intrinsic arg {i} type"
    dest = locals_.get(instr.dest)
    if dest is None or dest.typ != instr.result_typ:
        return "Intrinsic destination type"
    return None


def _gate_builtin(ctx: _Gate, instr):
    if instr.kind in TEXT_PILOT_KINDS:
        return _gate_builtin_text(ctx, instr)
    if instr.kind in ("__clone", "vec_clone", "deep_clone"):
        recv = ctx.locals.get(instr.args[0]) if instr.has_receiver and instr.args else None
        if recv is not None and _is_vec(recv.typ):
            return _gate_builtin_vec(ctx, instr)
        return _gate_builtin_clone_value(ctx, instr)
    if instr.kind == "lib_sort_by":
        return _gate_builtin_sort_by(ctx, instr)
    if instr.kind == "vec_sort":
        recv = ctx.locals.get(instr.args[0]) if instr.has_receiver and instr.args else None
        if recv is not None and _is_vec(recv.typ):
            return _gate_builtin_vec(ctx, instr)
        return _gate_builtin_slice(ctx, instr)
    if instr.kind in VEC_OWNED_KINDS:
        return _gate_builtin_vec(ctx, instr)
    if instr.kind in ("slice_view", "slice_first", "slice_last", "__iter_item",
                      "slice_fill", "slice_swap", "slice_copy_from_slice", "array_of"):
        return _gate_builtin_slice(ctx, instr)
    if instr.kind in ("lib_len", "__getitem", "__setitem"):
        return _gate_builtin_index(ctx, instr)
    return f"builtin {instr.kind}"



_GATE_HANDLERS = {}


def _mir_gate(fn, evidence: dict[int, dict], typed=None, memo: dict | None = None) -> str | None:
    from mir.ir import Alias, Binary as MBinary, Branch, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, Drop, EnumTest, FnRef, Forget, GetField, GetTuple, GetVariantField, Intrinsic, Invoke, Jump, MakeEnum, MakeStruct, MakeTuple, Move, ReleaseVariant, Return, TextConvert, TextEqual, TextLength, Trap, TrapText, Unary as MUnary, Unreachable
    ctx = _Gate(typed, evidence, memo)
    if fn.return_type is not None and not (ctx.data_type(fn.return_type)
                                           or ctx.vec_type_ok(fn.return_type)):
        return f"return type {fn.return_type}"
    locals_ = ctx.locals = {loc.id: loc for loc in fn.locals}
    for loc in fn.locals:
        if loc.owned and not ctx.vec_supported(loc.typ):
            return f"owned local {loc.name} ({loc.typ})"
        if not (ctx.data_type(loc.typ) or _is_slice(loc.typ)):
            return f"local {loc.name} type {loc.typ}"
    modes = fn.param_modes or ("",) * len(fn.params)
    for pid, mode in zip(fn.params, modes):
        loc = locals_.get(pid)
        if loc is None:
            return f"missing parameter local {pid}"
        if mode == "inout" and not _is_slice(loc.typ) and not ctx.data_type(loc.typ) \
                and not ctx.vec_supported(loc.typ):
            return f"inout parameter {loc.name} type {loc.typ}"
    allowed = (Const, Copy, Alias, Move, Drop, Forget, MBinary, MUnary, MCompare, MCast, Intrinsic, Builtin, MCall,
               FnRef, Invoke, MakeStruct, GetField, MakeTuple, GetTuple,
               MakeEnum, EnumTest, GetVariantField, ReleaseVariant,
               TextConvert, TextEqual, TextLength,
               Jump, Branch, Return, Unreachable)
    global _GATE_HANDLERS
    if not _GATE_HANDLERS:
        _GATE_HANDLERS.update({
            MakeStruct: _gate_aggregate, GetField: _gate_aggregate, MakeTuple: _gate_aggregate,
            GetTuple: _gate_aggregate, MakeEnum: _gate_aggregate, EnumTest: _gate_aggregate,
            GetVariantField: _gate_aggregate, ReleaseVariant: _gate_aggregate,
            FnRef: _gate_callable, Invoke: _gate_callable,
            MCall: _gate_callable, MBinary: _gate_scalar, MUnary: _gate_scalar, MCompare: _gate_scalar,
            MCast: _gate_scalar, Intrinsic: _gate_intrinsic, Builtin: _gate_builtin,
            TextConvert: _gate_text, TextEqual: _gate_text, TextLength: _gate_text,
            Move: _gate_owned, Drop: _gate_owned, Forget: _gate_owned,
        })
    for block in fn.blocks:
        for instr in block.instructions:
            if not isinstance(instr, allowed):
                return f"instruction {type(instr).__name__} outside pilot"
            handler = _GATE_HANDLERS.get(type(instr))
            if handler is not None:
                reason = handler(ctx, instr) if handler is not _gate_scalar else handler(instr)
                if reason is not None:
                    return reason
        term = block.terminator
        if not isinstance(term, (Jump, Branch, Return, Unreachable, Trap, TrapText)):
            return f"terminator {type(term).__name__} outside pilot"
    return None



def _check_pilot_sort_closures(fn, session, typed, memo: dict | None = None) -> str | None:
    from mir.ir import Builtin
    if memo is None:
        memo = {}
    for block in fn.blocks:
        for instr in block.instructions:
            if not isinstance(instr, Builtin) or instr.kind != "lib_sort_by":
                continue
            meta = dict(instr.meta)
            if meta.get("natural"):
                continue
            closure_name = meta.get("closure")
            closure_fn = session.lowerer.result.get(closure_name)
            if closure_fn is None:
                return "sort_by closure missing"
            if closure_fn.return_type != "i32":
                return "sort_by closure return type"
            if len(closure_fn.params) != 2 + (len(instr.args) - 1):
                return "sort_by closure parameters"
            locals_ = closure_fn.local_map()
            caller_locals = fn.local_map()
            for i, pid in enumerate(closure_fn.params[2:]):
                ctyp = locals_[pid].typ
                if _is_slice(ctyp) or _is_memory(ctyp, typed, memo) or not (
                        _is_data(ctyp, typed, memo) or _is_vec(ctyp)):
                    return f"sort_by closure capture type {ctyp}"
                aloc = caller_locals.get(instr.args[1 + i])
                if aloc is None or aloc.typ != ctyp:
                    return "sort_by closure capture argument"
            evidence = {node: dict(pairs) for node, pairs in closure_fn.check_evidence}
            why = _mir_gate(closure_fn, evidence, typed, memo)
            if why:
                return f"sort_by closure: {why}"
    return None


def try_emit(emitter, cache: dict | None = None) -> tuple[list[str] | None, str]:
    """Try to emit one function through MIR -> LLVM; (lines, "mir") or (None, fallback reason)."""
    reason = _precheck(emitter, emitter.tf)
    if reason is not None:
        return None, reason
    try:
        from mir.ir import MirUnsupported
        from mir.lower import LoweringSession
    except Exception as wrong:  # pragma: no cover - import failure is a build environment problem
        return None, f"mir import failed: {wrong}"
    tf = emitter.tf
    if tf.ast.requires or tf.ast.ensures:
        if emitter.config.profile == "debug":
            require_indices = tuple(range(len(tf.ast.requires)))
            ensure_indices = tuple(range(len(tf.ast.ensures)))
        else:
            require_indices = tuple(emitter.contract_plan.checked_requires(
                emitter.typed, tf, emitter.config))
            ensure_indices = tuple(emitter.contract_plan.kept.get(emitter.canonical, ()))
        contract_policy = {emitter.canonical: {"requires": require_indices,
                                               "ensures": ensure_indices}}
    else:
        contract_policy = None
    if cache is not None:
        session = cache.get("session")
        if session is None:
            session = LoweringSession(emitter.typed)
            cache["session"] = session
    else:
        session = LoweringSession(emitter.typed)
    try:
        fn = session.lower_unverified(emitter.canonical, contract_policy, dependencies=False)
    except MirUnsupported as wrong:
        session.discard_pending()
        return None, f"mir unsupported: {wrong.reason}"
    except KeyError:
        session.discard_pending()
        return None, "mir function missing"
    evidence = {node: dict(pairs) for node, pairs in fn.check_evidence}
    memo = _pilot_memo(emitter.result)
    closure_reason = _check_pilot_sort_closures(fn, session, emitter.typed, memo)
    if closure_reason is not None:
        session.discard_pending()
        return None, closure_reason
    try:
        reason = _mir_gate(fn, evidence, emitter.typed, memo)
    except Exception:
        session.discard_pending()
        raise
    if reason is not None:
        session.discard_pending()
        return None, reason
    try:
        session.verify_pending(resolve=True, skip_unsupported=True)
    except MirUnsupported as wrong:
        session.discard_pending()
        return None, f"mir unsupported: {wrong.reason}"
    except KeyError:
        session.discard_pending()
        return None, "mir function missing"
    # Once the gate accepts a function, emission is total: there is no half-emitted fallback.
    lines = _MirPilot(emitter, fn, evidence, functions=session.lowerer.result).emit()
    return lines, "mir"


def _collect_ref_locals(fn) -> set[int]:
    from mir.ir import Alias, Builtin, GetField, GetTuple

    refs: set[int] = set()
    aliases: list[tuple[int, int]] = []
    for block in fn.blocks:
        for instr in block.instructions:
            if isinstance(instr, Builtin) and instr.kind == "__getitem" \
                    and dict(instr.meta).get("alias") and instr.dest is not None:
                refs.add(instr.dest)
            elif isinstance(instr, GetField) and instr.alias:
                refs.add(instr.dest)
            elif isinstance(instr, GetTuple) and instr.alias:
                refs.add(instr.dest)
            elif isinstance(instr, Alias):
                aliases.append((instr.dest, instr.source))
    changed = True
    while changed:
        changed = False
        for dest, source in aliases:
            if source in refs and dest not in refs:
                refs.add(dest)
                changed = True
    return refs


class _MirPilot:
    def __init__(self, emitter, fn, evidence: dict[int, dict], *, functions=None, note_decisions: bool = True):
        self.em = emitter
        self.fn = fn
        self.evidence = evidence
        self.functions = functions or {}
        self.no_debug = False
        self.sort_ctx_size = 0
        self.text_scratch: dict[int, str] = {}
        # Contract decisions come from the same ContractPlan as AST codegen; the
        # MIR lowering already applied the selected clause indices to the CFG.
        if note_decisions:
            emitter._note_require_decisions()
            emitter._note_ensure_decisions()
        self.locals = {loc.id: loc for loc in fn.locals}
        self.nodes = {node.node_id: node for node in walk(emitter.tf.ast)}
        self.nodes.setdefault(emitter.tf.ast.node_id, emitter.tf.ast)
        self.tmp_counter = 0
        self.label_counter = 0
        self.out: list[str] = []
        self.blocks = list(fn.blocks)
        entry = next((i for i, b in enumerate(self.blocks) if b.label == fn.entry), 0)
        if entry:
            self.blocks.insert(0, self.blocks.pop(entry))
        self.labels = {block.label: ("entry" if i == 0 else f"pilot_{i}")
                       for i, block in enumerate(self.blocks)}
        self.slot = {loc.id: f"%ml{loc.id}" for loc in fn.locals}
        self.refs = _collect_ref_locals(fn)
        self._certified: dict[int, bool] = {}
        self.dbg_sp: int | None = None
        self.dbg_scope: int | None = None
        self.node_scope: dict[int, int] = {}
        self.container_scope: dict[int, int] = {}
        self.local_scope: dict[int, int] = {}
        self._dbg_type_cache: dict[str, int] = {}
        self._type_memo = _pilot_memo(emitter.result)
        self._cur_node = emitter.fn
        self._note_vec_types()

    def _note_vec_types(self) -> None:
        """Vec headers for types the MIR lowering synthesizes (e.g. boxed captures) must have LLVM definitions."""
        seen: set[str] = set()

        def visit(typ: str | None) -> None:
            if not typ or typ in seen:
                return
            seen.add(typ)
            elem = vec_elem(typ)
            if elem is not None:
                self.em.result.pilot_vec_elems.add(elem)
                visit(elem)
            for _name, field in self.em.typed.structs.get(typ, ()):
                visit(field)
            for _name, payload in self.em.typed.enums.get(typ, ()):
                for part in payload:
                    visit(part)
            parts = split_tuple_types(typ)
            if parts is not None:
                for part in parts:
                    visit(part)
            array = array_parts(typ)
            if array is not None:
                visit(array[0])

        visit(self.fn.return_type)
        for loc in self.fn.locals:
            visit(loc.typ)

    # ---- helpers ----
    def scope_of(self, node) -> int:
        if self.dbg_scope is None:
            return self.dbg_sp or 0
        nid = getattr(node, "node_id", None)
        return self.node_scope.get(nid, self.dbg_scope) if nid is not None else self.dbg_scope

    def line(self, line: str):
        if (not self.no_debug and self.em.debug_info is not None and self.dbg_sp is not None
                and "!dbg !" not in line and not line.endswith(":")):
            node = self._cur_node if self._cur_node is not None else self.em.fn
            scope = self.scope_of(node)
            loc = self.em.debug_info.location(scope, getattr(node, "span", None))
            line = f"{line}, !dbg !{loc}"
        self.out.append("  " + line)

    def tmp(self, prefix: str = "m") -> str:
        return next_tmp(self, prefix)

    def let(self, expr: str, prefix: str = "m") -> str:
        self.tmp_counter += 1
        name = f"%{prefix}{self.tmp_counter}"
        self.line(f"{name} = {expr}")
        return name

    def label(self, prefix: str) -> str:
        return next_label(self, prefix)

    def node_for(self, site) -> object:
        node = self.nodes.get(site) if site is not None else None
        return node if node is not None else self.em.fn

    def guard(self, bad: str, reason: str, node):
        trap, ok = self.label("ptrap"), self.label("pok")
        self.line(f"br i1 {bad}, label %{trap}, label %{ok}")
        self.out.append(f"{trap}:")
        if self.em.config.debug_traps:
            place = self.em.place_of(node)
            where = self.em._cstr_const(reason, "tr")
            self.line(f"call void @stop_at(ptr {where}, {place})")
        self.line("call void @llvm.trap()")
        self.line("unreachable")
        self.out.append(f"{ok}:")

    def _slice_of(self, lid: int) -> tuple[str, str]:
        pair = self.let(f"load {{ ptr, i64 }}, ptr {self.addr(lid)}, align 8", "slv")
        p = self.let(f"extractvalue {{ ptr, i64 }} {pair}, 0", "sp")
        n = self.let(f"extractvalue {{ ptr, i64 }} {pair}, 1", "sl")
        return p, n

    def _store_slice(self, lid: int, p: str, n: str):
        made = self.let(f"insertvalue {{ ptr, i64 }} zeroinitializer, ptr {p}, 0", "slp")
        made = self.let(f"insertvalue {{ ptr, i64 }} {made}, i64 {n}, 1", "sll")
        self.line(f"store {{ ptr, i64 }} {made}, ptr {self.addr(lid)}, align 8")

    def _vec_of(self, lid: int) -> tuple[str, str]:
        typ = self.locals[lid].typ
        vt = self.em.ll_type(typ)
        pair = self.let(f"load {vt}, ptr {self.addr(lid)}, align 8", "vlv")
        p = self.let(f"extractvalue {vt} {pair}, 0", "vp")
        n = self.let(f"extractvalue {vt} {pair}, 1", "vlen")
        return p, n

    def _value_type(self, typ: str | None) -> bool:
        return _is_plain(typ) or _is_value(typ, self.em.typed, self._type_memo)

    def _mem(self, typ: str | None) -> bool:
        return _is_memory(typ, self.em.typed, self._type_memo)

    def _vec(self, typ: str | None) -> bool:
        return _vec_elem_supported(typ, self.em.typed, _memo=self._type_memo)

    def _memcpy(self, dst: str, src: str, typ: str):
        size, align = self.em.elem_size_align(typ)
        self.line(f"call void @llvm.memcpy.p0.p0.i64(ptr align {align} {dst}, "
                  f"ptr align {align} {src}, i64 {size}, i1 false)")

    def addr(self, lid: int) -> str:
        """The address of a local's storage (memory values indirect through a pointer slot)."""
        loc = self.locals[lid]
        if lid in self.refs:
            return self.let(f"load ptr, ptr {self.slot[lid]}, align 8", "raddr")
        if self._mem(loc.typ):
            return self.let(f"load ptr, ptr {self.slot[lid]}, align 8", "maddr")
        return self.slot[lid]

    def _bind_storage(self, lid: int, ptr: str):
        self.line(f"store ptr {ptr}, ptr {self.slot[lid]}, align 8")

    def _load(self, lid: int) -> str:
        loc = self.locals[lid]
        if not self._vec(loc.typ) or _is_slice(loc.typ) or self._mem(loc.typ):
            raise _PilotUnsupported(f"scalar load of {loc.typ}")
        ty = self.em.ll_type(loc.typ)
        if lid in self.refs:
            return self.let(f"load {ty}, ptr {self.addr(lid)}, align {self.em.align_of(loc.typ)}")
        return self.let(f"load {ty}, ptr {self.slot[lid]}, align {self.em.align_of(loc.typ)}")

    def _store(self, lid: int, value: str):
        loc = self.locals[lid]
        if not self._vec(loc.typ) or _is_slice(loc.typ) or self._mem(loc.typ):
            raise _PilotUnsupported(f"scalar store of {loc.typ}")
        ty = self.em.ll_type(loc.typ)
        ptr = self.addr(lid) if lid in self.refs else self.slot[lid]
        self.line(f"store {ty} {value}, ptr {ptr}, align {self.em.align_of(loc.typ)}")

    def _raw_load(self, lid: int, typ: str) -> str:
        ty = self.em.ll_type(typ)
        return self.let(f"load {ty}, ptr {self.addr(lid)}, align {self.em.align_of(typ)}", "rld")

    def _raw_store(self, lid: int, value: str, typ: str):
        ty = self.em.ll_type(typ)
        self.line(f"store {ty} {value}, ptr {self.addr(lid)}, align {self.em.align_of(typ)}")

    def _zero_local(self, lid: int, typ: str):
        ty = self.em.ll_type(typ)
        self.line(f"store {ty} zeroinitializer, ptr {self.addr(lid)}, align {self.em.align_of(typ)}")

    def _value_of(self, lid: int) -> str:
        """The LLVM value of a local as the AST ABI passes it."""
        loc = self.locals[lid]
        if self._mem(loc.typ):
            return self.addr(lid)
        if _is_slice(loc.typ):
            p, n = self._slice_of(lid)
            ty = self.em.ll_type(loc.typ)
            made = self.let(f"insertvalue {ty} zeroinitializer, ptr {p}, 0", "slp")
            return self.let(f"insertvalue {ty} {made}, i64 {n}, 1", "sll")
        return self._load(lid)

    def _store_value(self, lid: int, value: str):
        loc = self.locals[lid]
        if self._mem(loc.typ):
            raise _PilotUnsupported(f"register store to memory value {loc.typ}")
        if _is_slice(loc.typ):
            ty = self.em.ll_type(loc.typ)
            p = self.let(f"extractvalue {ty} {value}, 0", "slp")
            n = self.let(f"extractvalue {ty} {value}, 1", "sll")
            self._store_slice(lid, p, n)
        else:
            self._store(lid, value)

    def _store_at(self, lid: int, ptr: str, typ: str):
        """Copy the value held by local `lid` (of type `typ`) into memory at `ptr`."""
        if self._mem(typ):
            self._memcpy(ptr, self.addr(lid), typ)
        elif _is_slice(typ):
            value = self._value_of(lid)
            self.line(f"store {self.em.ll_type(typ)} {value}, ptr {ptr}, "
                      f"align {self.em.align_of(typ)}")
        else:
            value = self._load(lid)
            self.line(f"store {self.em.ll_type(typ)} {value}, ptr {ptr}, "
                      f"align {self.em.align_of(typ)}")

    def _receive_ptr(self, lid: int, ptr: str, typ: str):
        """Copy the value lying at `ptr` into local `lid` of type `typ`."""
        if self._mem(typ):
            self._memcpy(self.addr(lid), ptr, typ)
        elif _is_slice(typ):
            ty = self.em.ll_type(typ)
            value = self.let(f"load {ty}, ptr {ptr}, align {self.em.align_of(typ)}", "ldsl")
            self._store_value(lid, value)
        else:
            ty = self.em.ll_type(typ)
            value = self.let(f"load {ty}, ptr {ptr}, align {self.em.align_of(typ)}", "ldv")
            self._store(lid, value)

    def _copy(self, dest: int, source: int):
        typ = self.locals[dest].typ
        if _is_slice(typ):
            p, n = self._slice_of(source)
            self._store_slice(dest, p, n)
        elif self._mem(typ):
            self._memcpy(self.addr(dest), self.addr(source), typ)
        elif self._vec(typ):
            self._store(dest, self._load(source))
        else:
            raise _PilotUnsupported(f"copy of {typ}")

    def _alias(self, dest: int, source: int):
        """Share storage for memory values (MIR Alias), like the interpreter object alias."""
        typ = self.locals[dest].typ
        if dest in self.refs:
            if source in self.refs:
                ptr = self.let(f"load ptr, ptr {self.slot[source]}, align 8", "ap")
            else:
                ptr = self.addr(source)
            self.line(f"store ptr {ptr}, ptr {self.slot[dest]}, align 8")
        elif self._mem(typ):
            self._bind_storage(dest, self.addr(source))
        elif _is_vec(typ):
            self.slot[dest] = self.slot[source]
        else:
            self._copy(dest, source)

    def _literal(self, typ: str, value) -> str:
        if typ == "bool":
            return "true" if value else "false"
        if _is_float(typ):
            from .base import double_literal, float_literal
            return float_literal(float(value)) if typ == "f32" else double_literal(float(value))
        bits = int_bits(typ)
        v = int(value) % (1 << bits)
        if v >= 1 << (bits - 1):
            v -= 1 << bits
        return str(v)

    def ll_type(self, typ: str) -> str:
        return self.em.ll_type(typ)

    def emit_binary(self, op: str, a: str, b: str, typ: str, node) -> str:
        return _emit_binary_value(self, op, a, b, typ, node)

    def _to_i64(self, value: str, typ: str) -> str:
        if typ == "i64" or typ == "usize" or typ == "u64":
            return value
        bits = int_bits(typ)
        op = "sext" if not is_unsigned(typ) else "zext"
        return self.let(f"{op} i{bits} {value} to i64")

    def _bounds(self, site: int) -> tuple[bool, str, str]:
        facts = self.evidence[site]
        certified = False
        if facts.get("status") == "proven_sema":
            if site not in self._certified:
                from mir.bounds_proof import certified_site
                self._certified[site] = certified_site(self.fn, site, facts)
            certified = self._certified[site]
        # The certificate status is recorded even in debug so reports can distinguish sema
        # claims from MIR certification without being confused by the debug keep-all policy.
        certificate = "certified" if certified else "not_certified"
        if self.em.profile == "debug":
            return True, "debug_profile", certificate
        if certified:
            return False, "sema_bounds_proven", certificate
        # Never trust an uncertified claim: keep the runtime check.
        return True, "kept_unproven", certificate

    # ---- emission ----
    def emit(self, symbol: str | None = None) -> list[str]:
        return _emit_function(self, symbol=symbol)

    def inout_writebacks(self) -> None:
        """Copy modified non-memory inout parameters back to the caller's storage."""
        modes = self.fn.param_modes or ("",) * len(self.fn.params)
        for i, pid in enumerate(self.fn.params):
            if i >= len(modes) or modes[i] != "inout":
                continue
            loc = self.locals[pid]
            if _is_slice(loc.typ) or self._mem(loc.typ):
                continue  # slices pass their pair by value; memory params bind caller storage
            ty = self.em.ll_type(loc.typ)
            value = self._load(pid)
            self.line(f"store {ty} {value}, ptr %arg_{pid}, align {self.em.align_of(loc.typ)}")


def _emit_function(p: _MirPilot, symbol: str | None = None) -> list[str]:
    em, fn = p.em, p.fn
    ret = fn.return_type
    ret_mem = ret is not None and p._mem(ret)
    ret_ll = "void" if ret is None or ret_mem else em.ll_type(ret)
    ret_attr = "" if ret is None else c_ext(ret)
    modes = fn.param_modes or ("",) * len(fn.params)
    params_ll = ["ptr noalias %result"] if ret_mem else []
    for i, pid in enumerate(fn.params):
        loc = p.locals[pid]
        mode = modes[i] if i < len(modes) else ""
        if _is_slice(loc.typ):
            attr = "noalias " if mode == "inout" else "readonly nocapture "
            params_ll.append(f"ptr {attr}%arg_{pid}_ptr")
            params_ll.append(f"i64 %arg_{pid}_len")
        elif mode == "inout":
            params_ll.append(f"ptr noalias %arg_{pid}")
        elif p._mem(loc.typ):
            params_ll.append(f"ptr %arg_{pid}")
        else:
            params_ll.append(f"{em.ll_type(loc.typ)} {c_ext(loc.typ)}%arg_{pid}")
    sym = symbol if symbol is not None else em.internal_symbol(em.canonical, False)
    dbg_hdr = ""
    if em.debug_info is not None and not p.no_debug:
        fn_sp = getattr(em.fn, "span", None)
        p.dbg_sp = em.debug_info.add_subprogram(
            fn.name, sym.lstrip("@"), getattr(fn_sp, "file", None), getattr(fn_sp, "line", 1))
        p.dbg_scope = em.debug_info.add_lexical_block(p.dbg_sp, getattr(fn_sp, "line", 1))
        dbg_hdr = f" !dbg !{p.dbg_sp}"
        _build_debug_scopes(p)
    out = [
        f"; function {em.canonical} (MIR pilot)",
        f"define internal {ret_attr}{ret_ll} {sym}({', '.join(params_ll)}) #0{dbg_hdr} {{",
    ]
    p.sort_ctx_size = _sort_context_size(p)
    p.text_scratch = _text_scratch_slots(p)
    allocas = ["%mloop = alloca i64, align 8"]
    if p.sort_ctx_size > 0:
        allocas.append(f"%msortctx = alloca [{p.sort_ctx_size} x i8], align 8")
    for name in p.text_scratch.values():
        allocas.append(f"{name} = alloca [3 x i64], align 8")
    for loc in fn.locals:
        if loc.id in p.refs:
            allocas.append(f"{p.slot[loc.id]} = alloca ptr, align 8")
        elif _is_slice(loc.typ):
            allocas.append(f"{p.slot[loc.id]} = alloca {{ ptr, i64 }}, align 8")
        elif p._mem(loc.typ):
            allocas.append(f"{p.slot[loc.id]} = alloca ptr, align 8")
            allocas.append(f"{p.slot[loc.id]}_d = alloca {em.ll_type(loc.typ)}, "
                           f"align {em.align_of(loc.typ)}")
        else:
            allocas.append(f"{p.slot[loc.id]} = alloca {em.ll_type(loc.typ)}, align {em.align_of(loc.typ)}")
    p.out = out
    for bi, block in enumerate(p.blocks):
        out.append(p.labels[block.label] + ":")
        if bi == 0:
            for line in allocas:
                p.line(line)
            for loc in fn.locals:
                if loc.id in p.refs:
                    continue
                if p._mem(loc.typ):
                    p.line(f"store ptr {p.slot[loc.id]}_d, ptr {p.slot[loc.id]}, align 8")
                elif em.owns(loc.typ) and not _is_slice(loc.typ):
                    p.line(f"store {em.ll_type(loc.typ)} zeroinitializer, ptr {p.slot[loc.id]}, align 8")
            if em.debug_info is not None and p.dbg_scope is not None:
                for line in _debug_local_declarations(p):
                    p.line(line)
            for i, pid in enumerate(fn.params):
                loc = p.locals[pid]
                mode = modes[i] if i < len(modes) else ""
                if _is_slice(loc.typ):
                    p._store_slice(pid, f"%arg_{pid}_ptr", f"%arg_{pid}_len")
                elif mode == "inout":
                    if p._mem(loc.typ):
                        p._bind_storage(pid, f"%arg_{pid}")
                    else:
                        ll = em.ll_type(loc.typ)
                        align = em.align_of(loc.typ)
                        value = p.let(f"load {ll}, ptr %arg_{pid}, align {align}", "inl")
                        p.line(f"store {ll} {value}, ptr {p.slot[pid]}, align {align}")
                elif p._mem(loc.typ):
                    p._memcpy(p.addr(pid), f"%arg_{pid}", loc.typ)
                else:
                    p.line(f"store {em.ll_type(loc.typ)} %arg_{pid}, ptr {p.slot[pid]}, "
                           f"align {em.align_of(loc.typ)}")
        for instr in block.instructions:
            site = getattr(instr, "site", None)
            if site is None and hasattr(instr, "meta"):
                meta = dict(instr.meta)
                site = meta.get("check_site", meta.get("site"))
            if site is not None:
                p._cur_node = p.node_for(site)
            _emit_instr(p, instr)
        if getattr(block.terminator, "site", None) is not None:
            p._cur_node = p.node_for(block.terminator.site)
        _emit_term(p, block.terminator)
    out.append("}")
    return out


def _build_debug_scopes(p: _MirPilot) -> None:
    """Map AST nodes and locals to nested lexical blocks (function body -> branch/loop/arm)."""
    dbg, root = p.em.debug_info, p.dbg_scope
    if dbg is None or root is None:
        return
    ast = p.em.tf.ast

    def span_of(parts, fallback):
        for part in parts if isinstance(parts, (tuple, list)) else (parts,):
            if isinstance(part, (tuple, list)):
                found = span_of(part, None)
                if found is not None:
                    return found
            else:
                span = getattr(part, "span", None)
                if span is not None:
                    return span
        return getattr(fallback, "span", None)

    def child(parent: int, parts, fallback) -> int:
        span = span_of(parts, fallback)
        if span is None:
            return parent
        return dbg.add_lexical_block(parent, getattr(span, "line", 1), getattr(span, "col", 1))

    def visit(value, scope: int) -> None:
        if isinstance(value, (tuple, list)):
            for item in value:
                visit(item, scope)
            return
        if not isinstance(value, Node):
            return
        p.node_scope[value.node_id] = scope
        if isinstance(value, IfStmt):
            visit(value.test, scope)
            if value.then_body:
                then_scope = child(scope, value.then_body, value)
                p.container_scope[value.node_id] = then_scope
                visit(value.then_body, then_scope)
            if value.else_body:
                visit(value.else_body, child(scope, value.else_body, value))
            return
        if isinstance(value, (WhileStmt, ForStmt)):
            if isinstance(value, WhileStmt):
                visit(value.test, scope)
            else:
                visit(value.iterable, scope)
            if value.body:
                body_scope = child(scope, value.body, value)
                p.container_scope[value.node_id] = body_scope
                visit(value.body, body_scope)
            return
        if isinstance(value, LockStmt):
            visit(value.mutex, scope)
            if value.body:
                body_scope = child(scope, value.body, value)
                p.container_scope[value.node_id] = body_scope
                visit(value.body, body_scope)
            return
        if isinstance(value, UnsafeStmt):
            if value.body:
                body_scope = child(scope, value.body, value)
                p.container_scope[value.node_id] = body_scope
                visit(value.body, body_scope)
            return
        if isinstance(value, IfExpr):
            visit(value.test, scope)
            if value.then_stmts or value.then_expr is not None:
                visit((value.then_stmts, value.then_expr), child(scope, (value.then_stmts, value.then_expr), value))
            if value.else_stmts or value.else_expr is not None:
                visit((value.else_stmts, value.else_expr), child(scope, (value.else_stmts, value.else_expr), value))
            return
        if isinstance(value, BlockExpr):
            if value.statements or value.tail is not None:
                visit((value.statements, value.tail), child(scope, (value.statements, value.tail), value))
            return
        if isinstance(value, Match):
            visit(value.scrutinee, scope)
            for arm in value.arms:
                arm_scope = child(scope, (arm.pattern, arm.body), arm) if arm.body is not None else scope
                p.node_scope[arm.node_id] = arm_scope
                p.container_scope[arm.node_id] = arm_scope
                visit(arm.pattern, arm_scope)
                visit(arm.body, arm_scope)
            return
        if isinstance(value, ClosureExpr):
            if value.body is not None:
                visit(value.body, child(scope, value.body, value))
            return
        for part in value.PARTS:
            visit(getattr(value, part), scope)

    visit(ast, root)
    for loc in p.fn.locals:
        source = loc.source_node
        p.local_scope[loc.id] = (p.container_scope.get(source) or p.node_scope.get(source) or root)


def _debug_type(p: _MirPilot, typ: str, seen: tuple[str, ...] = ()) -> int:
    """DIType node for a Kaelo type: basic types, struct/tuple/enum composites and arrays."""
    em, dbg = p.em, p.em.debug_info
    if dbg is None:
        return 0
    if typ in p._dbg_type_cache:
        return p._dbg_type_cache[typ]
    if _is_int(typ):
        tid = dbg.add_basic_type(typ, int_bits(typ), 7 if is_unsigned(typ) else 5)
    elif _is_float(typ):
        tid = dbg.add_basic_type(typ, 32 if typ == "f32" else 64, 4)
    elif typ == "bool":
        tid = dbg.add_basic_type("bool", 8, 2)
    elif is_fn_ptr_type(typ) or is_ptr(typ):
        tid = dbg.add_pointer_type(typ)
    elif _is_slice(typ):
        ptr_id = dbg.add_pointer_type("ptr")
        len_id = dbg.add_basic_type("i64", 64, 5)
        tid = dbg.add_struct_type(typ, 128, 64, [("ptr", ptr_id, 0), ("len", len_id, 64)])
    elif _is_vec(typ):
        ptr_id = dbg.add_pointer_type("ptr")
        len_id = dbg.add_basic_type("i64", 64, 5)
        tid = dbg.add_struct_type(typ, 192, 64, [("ptr", ptr_id, 0), ("len", len_id, 64), ("cap", len_id, 128)])
    elif typ in em.structs:
        fields = em.structs[typ]
        if len(fields) == 1 and fields[0][0] == "__held" or typ in seen:
            tid = dbg.add_pointer_type(typ)
        else:
            members = []
            offset = 0
            for fname, ftype in fields:
                fsize, falign = em.elem_size_align(ftype)
                offset = ((offset + falign - 1) // falign) * falign
                members.append((fname, _debug_type(p, ftype, (*seen, typ)), offset * 8))
                offset += fsize
            size, align = em.elem_size_align(typ)
            tid = dbg.add_struct_type(typ, size * 8, align * 8, members)
    elif (parts := split_tuple_types(typ)) is not None:
        members = []
        offset = 0
        for i, pt in enumerate(parts):
            psize, palign = em.elem_size_align(pt)
            offset = ((offset + palign - 1) // palign) * palign
            members.append((str(i), _debug_type(p, pt, (*seen, typ)), offset * 8))
            offset += psize
        size, align = em.elem_size_align(typ)
        tid = dbg.add_struct_type(typ, size * 8, align * 8, members)
    elif (ap := array_parts(typ)) is not None:
        elem, count = ap
        elem_id = _debug_type(p, elem, (*seen, typ))
        size, align = em.elem_size_align(typ)
        tid = dbg.add_array_type(typ, elem_id, size * 8, align * 8, count)
    elif typ in em.enums:
        slots = enum_slot_count(typ, em.enums, em.structs)
        size, align = em.elem_size_align(typ)
        members = [("tag", dbg.add_basic_type("i32", 32, 7), 0)]
        if slots:
            variants = []
            for vname, payload in em.enums[typ]:
                if not payload:
                    continue
                fields, offset = [], 0
                for i, pt in enumerate(payload):
                    fields.append((str(i), _debug_type(p, pt, (*seen, typ)), offset * 64))
                    offset += flat_slot_len(pt, em.structs, em.enums)
                rid = dbg.add_struct_type(f"{typ}.{vname}", offset * 64, 64, fields)
                variants.append((vname, rid, 0))
            if variants:
                union_id = dbg.add_union_type(f"{typ}.payload", slots * 64, 64, variants)
                members.append(("payload", union_id, 64))
        tid = dbg.add_struct_type(typ, size * 8, align * 8, members)
    else:
        size, _align = em.elem_size_align(typ)
        tid = dbg.add_basic_type(typ, max(8, size * 8), 7)
    p._dbg_type_cache[typ] = tid
    return tid


def _debug_local_declarations(p: _MirPilot) -> list[str]:
    """DILocalVariable + llvm.dbg.declare for named parameters and let locals of the function."""
    em = p.em
    dbg = em.debug_info
    if dbg is None or p.dbg_scope is None:
        return []
    modes = p.fn.param_modes or ("",) * len(p.fn.params)
    param_modes = {pid: (modes[i] if i < len(modes) else "")
                   for i, pid in enumerate(p.fn.params)}
    # DWARF argument indexes follow source parameter order (1-based), including skipped params.
    param_indices = {pid: i for i, pid in enumerate(p.fn.params, 1)}
    out = []
    for loc in p.fn.locals:
        if loc.kind not in ("param", "let") or loc.name.startswith("_"):
            continue
        if loc.id in param_modes and param_modes[loc.id] == "inout" and p._mem(loc.typ):
            continue  # bound directly to the caller's storage
        if loc.id in p.refs:
            continue
        node = p.nodes.get(loc.source_node) if loc.source_node is not None else None
        span = getattr(node, "span", None) or getattr(em.fn, "span", None)
        line = getattr(span, "line", 1) or 1
        type_id = _debug_type(p, loc.typ)
        scope_id = p.local_scope.get(loc.id, p.dbg_scope)
        var_id = dbg.add_variable(scope_id, loc.name, line, type_id,
                                  arg=param_indices.get(loc.id))
        ptr = f"{p.slot[loc.id]}_d" if p._mem(loc.typ) else p.slot[loc.id]
        out.append(dbg.declare_line(ptr, var_id))
    return out


def _emit_aggregates(p: _MirPilot, instr) -> None:
    from mir.ir import Alias, Binary as MBinary, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, EnumTest, FnRef, GetField, GetTuple, GetVariantField, Invoke, MakeEnum, MakeStruct, MakeTuple, ReleaseVariant, Unary as MUnary

    em = p.em
    if isinstance(instr, ReleaseVariant):
        et = em.ll_type(instr.typ)
        base = p.addr(instr.local)
        payload = em.enums[instr.typ][instr.variant][1]
        offset = sum(flat_slot_len(ft, em.structs, em.enums) for ft in payload)
        for index, ft in reversed(list(enumerate(payload))):  # the last part ends first, as in the glue of the whole value
            offset -= flat_slot_len(ft, em.structs, em.enums)
            if index not in instr.keep and em.owns(ft):
                fptr = p.let(f"getelementptr inbounds {et}, ptr {base}, i32 0, i32 {1 + offset}", "grvf")
                _elem_drop_at(p, fptr, ft)
        p._zero_local(instr.local, instr.typ)
        return
    if isinstance(instr, MakeEnum):
        et = em.ll_type(instr.typ)
        base = p.addr(instr.dest)
        p.line(f"store {et} zeroinitializer, ptr {base}, align {em.align_of(instr.typ)}")
        p.line(f"store i32 {instr.variant}, ptr {base}, align 4")
        payload = em.enums[instr.typ][instr.variant][1]
        offset = 0
        for ft, lid in zip(payload, instr.fields):
            fptr = p.let(f"getelementptr inbounds {et}, ptr {base}, i32 0, i32 {1 + offset}", "gepe")
            p._store_at(lid, fptr, ft)
            offset += flat_slot_len(ft, em.structs, em.enums)
        for ft, lid in zip(payload, instr.fields):
            if em.owns(ft):
                p._zero_local(lid, ft)
        return
    if isinstance(instr, EnumTest):
        et = em.ll_type(instr.typ)
        if p._mem(instr.typ) or instr.obj in p.refs:
            base = p.addr(instr.obj)
            tag = p.let(f"load i32, ptr {base}, align 4", "etag")
        else:
            value = p._load(instr.obj)
            tag = p.let(f"extractvalue {et} {value}, 0", "etag")
        test = p.let(f"icmp eq i32 {tag}, {instr.variant}", "etst")
        p._store(instr.dest, test)
        return
    if isinstance(instr, GetVariantField):
        et = em.ll_type(instr.typ)
        payload = em.enums[instr.typ][instr.variant][1]
        offset = sum(flat_slot_len(pt, em.structs, em.enums) for pt in payload[:instr.field])
        base = p.addr(instr.obj)
        fptr = p.let(f"getelementptr inbounds {et}, ptr {base}, i32 0, i32 {1 + offset}", "gvef")
        p._receive_ptr(instr.dest, fptr, p.locals[instr.dest].typ)
        return
    if isinstance(instr, MakeStruct):
        st = em.ll_type(instr.typ)
        ftypes = [ft for _n, ft in em.structs[instr.typ]]
        if p._mem(instr.typ):
            base = p.addr(instr.dest)
            for i, (ft, lid) in enumerate(zip(ftypes, instr.fields)):
                fptr = p.let(f"getelementptr inbounds {st}, ptr {base}, i32 0, i32 {i}", "gepf")
                p._store_at(lid, fptr, ft)
        else:
            values = [p._value_of(lid) for lid in instr.fields]
            made = "zeroinitializer"
            for i, (ft, value) in enumerate(zip(ftypes, values)):
                made = p.let(f"insertvalue {st} {made}, {em.ll_type(ft)} {value}, {i}", "mkst")
            p._store(instr.dest, made)
        for ft, lid in zip(ftypes, instr.fields):
            if em.owns(ft):
                p._zero_local(lid, ft)
        return
    if isinstance(instr, GetField):
        obj_typ = p.locals[instr.obj].typ
        dest_typ = p.locals[instr.dest].typ
        if instr.alias:
            base = p.addr(instr.obj)
            fptr = p.let(f"getelementptr inbounds {em.ll_type(obj_typ)}, ptr {base}, "
                         f"i32 0, i32 {instr.field}", "gfldp")
            p.line(f"store ptr {fptr}, ptr {p.slot[instr.dest]}, align 8")
        elif p._mem(obj_typ) or instr.obj in p.refs:
            base = p.addr(instr.obj)
            fptr = p.let(f"getelementptr inbounds {em.ll_type(obj_typ)}, ptr {base}, "
                         f"i32 0, i32 {instr.field}", "gfldp")
            if p._mem(dest_typ):
                p._bind_storage(instr.dest, fptr)
            else:
                p._receive_ptr(instr.dest, fptr, dest_typ)
        else:
            obj = p._load(instr.obj)
            value = p.let(f"extractvalue {em.ll_type(obj_typ)} {obj}, {instr.field}", "gfld")
            p._store_value(instr.dest, value)
        return
    if isinstance(instr, MakeTuple):
        tt = em.ll_type(instr.typ)
        parts = split_tuple_types(instr.typ) or ()
        if p._mem(instr.typ):
            base = p.addr(instr.dest)
            for i, (pt, lid) in enumerate(zip(parts, instr.items)):
                eptr = p.let(f"getelementptr inbounds {tt}, ptr {base}, i32 0, i32 {i}", "gept")
                p._store_at(lid, eptr, pt)
        else:
            values = [p._value_of(lid) for lid in instr.items]
            made = "zeroinitializer"
            for i, (pt, value) in enumerate(zip(parts, values)):
                made = p.let(f"insertvalue {tt} {made}, {em.ll_type(pt)} {value}, {i}", "mktp")
            p._store(instr.dest, made)
        for pt, lid in zip(parts, instr.items):
            if em.owns(pt):
                p._zero_local(lid, pt)
        return
    if isinstance(instr, GetTuple):
        obj_typ = p.locals[instr.obj].typ
        dest_typ = p.locals[instr.dest].typ
        if instr.alias:
            base = p.addr(instr.obj)
            eptr = p.let(f"getelementptr inbounds {em.ll_type(obj_typ)}, ptr {base}, "
                         f"i32 0, i32 {instr.index}", "gtplp")
            p.line(f"store ptr {eptr}, ptr {p.slot[instr.dest]}, align 8")
        elif p._mem(obj_typ) or instr.obj in p.refs:
            base = p.addr(instr.obj)
            eptr = p.let(f"getelementptr inbounds {em.ll_type(obj_typ)}, ptr {base}, "
                         f"i32 0, i32 {instr.index}", "gtplp")
            if p._mem(dest_typ):
                p._bind_storage(instr.dest, eptr)
            else:
                p._receive_ptr(instr.dest, eptr, dest_typ)
        else:
            obj = p._load(instr.obj)
            value = p.let(f"extractvalue {em.ll_type(obj_typ)} {obj}, {instr.index}", "gtpl")
            p._store_value(instr.dest, value)
        return


def _emit_calls(p: _MirPilot, instr) -> None:
    from mir.ir import Alias, Binary as MBinary, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, EnumTest, FnRef, GetField, GetTuple, GetVariantField, Invoke, MakeEnum, MakeStruct, MakeTuple, Unary as MUnary

    em = p.em
    if isinstance(instr, FnRef):
        callee_tf = em.typed.functions[instr.callee]
        sym = em.internal_symbol(callee_tf.canonical_name or callee_tf.ast.name,
                                 em.needs_c_wrapper(callee_tf))
        p._store(instr.dest, sym)
        return
    if isinstance(instr, Invoke):
        fp = p._load(instr.func)
        node = p.node_for(instr.site)
        p._cur_node = node
        isnull = p.let(f"icmp eq ptr {fp}, null", "cbnull")
        p.guard(isnull, "guard", node)
        args_ir = []
        for lid in instr.args:
            loc = p.locals[lid]
            args_ir.append(f"{em.ll_type(loc.typ)} {c_ext(loc.typ)}{p._value_of(lid)}")
        if instr.return_type is None:
            p.line(f"call void {fp}({', '.join(args_ir)})")
        else:
            ret_ll = em.ll_type(instr.return_type)
            res = p.let(f"call {c_ext(instr.return_type)}{ret_ll} {fp}({', '.join(args_ir)})")
            p._store_value(instr.dest, res)
        return
    if isinstance(instr, MCall):
        callee_tf = em.typed.functions[instr.callee]
        sym = em.internal_symbol(callee_tf.canonical_name or callee_tf.ast.name,
                                 em.needs_c_wrapper(callee_tf))
        ret_mem = instr.return_type is not None and p._mem(instr.return_type)
        args_ir = [f"ptr {p.addr(instr.dest)}"] if ret_mem else []
        callee_modes = [p.mode for p in callee_tf.ast.params]
        inout_targets = {arg_index: target for arg_index, target in instr.inout}
        consumed = []
        for index, lid in enumerate(instr.args):
            loc = p.locals[lid]
            mode = callee_modes[index] if index < len(callee_modes) else ""
            if _is_slice(loc.typ):
                sp, sn = p._slice_of(lid)
                args_ir.append(f"ptr {sp}")
                args_ir.append(f"i64 {sn}")
            elif mode == "inout":
                args_ir.append(f"ptr {p.addr(inout_targets.get(index, lid))}")
            elif p._mem(loc.typ):
                args_ir.append(f"ptr {p.addr(lid)}")
            else:
                args_ir.append(f"{em.ll_type(loc.typ)} {c_ext(loc.typ)}{p._value_of(lid)}")
            if mode == "" and loc.owned:
                consumed.append(lid)
        if em.is_told(callee_tf):
            args_ir.append(f"ptr {em.caller_of(p.node_for(instr.site))}")
        if instr.return_type is None:
            p.line(f"call void {sym}({', '.join(args_ir)})")
        elif ret_mem:
            p.line(f"call void {sym}({', '.join(args_ir)})")
        else:
            ret_ll = em.ll_type(instr.return_type)
            res = p.let(f"call {c_ext(instr.return_type)}{ret_ll} {sym}({', '.join(args_ir)})")
            p._store_value(instr.dest, res)
        for lid in consumed:
            if lid != instr.dest:
                p._zero_local(lid, p.locals[lid].typ)
        return


def _emit_text(p: _MirPilot, instr) -> None:
    from mir.ir import TextConvert, TextEqual, TextLength
    em = p.em

    def handle(lid: int) -> str:
        typ = p.locals[lid].typ
        if typ not in ("Str", "String"):
            raise _PilotUnsupported(f"text operand {typ}")
        return p._load(lid)

    if isinstance(instr, TextLength):
        h = handle(instr.source)
        ptr = p.let(f"inttoptr i64 {h} to ptr", "tptr")
        length = p.let(f"load i64, ptr {ptr}, align 8", "tlen")
        p._store(instr.dest, length)
    elif isinstance(instr, TextEqual):
        left, right = handle(instr.left), handle(instr.right)
        cmp = p.let(f"call i32 @text_cmp(i64 {left}, i64 {right})", "tcmp")
        eq = p.let(f"icmp eq i32 {cmp}, 0", "teq")
        p._store(instr.dest, eq)
    elif isinstance(instr, TextConvert):
        h = handle(instr.source)
        if instr.to_typ == "String":
            h = p.let(f"call i64 @text_copy(i64 {h})", "tcopy")
        p._store(instr.dest, h)


def _emit_binary_value(p: _MirPilot, op: str, a: str, b: str, typ: str, node) -> str:
    em = p.em
    if _is_float(typ):
        fty = em.ll_type(typ)
        if op == "/":
            return p.let(f"fdiv {fty} {a}, {b}")
        mnemonic = {"+": "fadd", "-": "fsub", "*": "fmul"}.get(op)
        if mnemonic is None:
            raise _PilotUnsupported(f"float operator {op!r}")
        return p.let(f"{mnemonic} {fty} {a}, {b}")
    ity, width = em.int_ll(typ), int_bits(typ)
    signed = not is_unsigned(typ)
    if op in ("+", "-", "*") and em.checked:
        ov = ("s" if signed else "u") + INT_OVERFLOW_OPS[op]
        pair = p.let(f"call {{ {ity}, i1 }} @llvm.{ov}.with.overflow.{ity}({ity} {a}, {ity} {b})", "ovp")
        res = p.let(f"extractvalue {{ {ity}, i1 }} {pair}, 0", "ovr")
        flag = p.let(f"extractvalue {{ {ity}, i1 }} {pair}, 1", "ovf")
        p.guard(flag, em.too_large(op, typ, node), node)
        return res
    if op in ("+", "-", "*", "+%", "-%", "*%"):
        return p.let(f"{INT_PLAIN_OPS[op]} {ity} {a}, {b}")
    if op in ("&", "|", "^"):
        return p.let(f"{INT_BITWISE_OPS[op]} {ity} {a}, {b}")
    if op in ("/", "%"):
        bad = p.let(f"icmp eq {ity} {b}, 0", "divz")
        if signed:
            least = p.let(f"icmp eq {ity} {a}, {-(1 << (width - 1))}", "divmin")
            negone = p.let(f"icmp eq {ity} {b}, -1", "divneg")
            both = p.let(f"and i1 {least}, {negone}", "divov")
            bad = p.let(f"or i1 {bad}, {both}", "divbad")
        p.guard(bad, DIV_ZERO_TEXT, node)
        mnem = ("s" if signed else "u") + ("div" if op == "/" else "rem")
        return p.let(f"{mnem} {ity} {a}, {b}")
    if op in ("<<", ">>"):
        if signed:
            neg = p.let(f"icmp slt {ity} {b}, 0", "shneg")
            big = p.let(f"icmp sge {ity} {b}, {width}", "shbig")
            bad = p.let(f"or i1 {neg}, {big}", "shbad")
        else:
            bad = p.let(f"icmp uge {ity} {b}, {width}", "shbad")
        p.guard(bad, SHIFT_RANGE_TEXT, node)
        if op == "<<":
            return p.let(f"shl {ity} {a}, {b}")
        if signed:
            return p.let(f"ashr {ity} {a}, {b}")
        return p.let(f"lshr {ity} {a}, {b}")
    raise _PilotUnsupported(f"integer operator {op!r}")


def _emit_values(p: _MirPilot, instr) -> None:
    from mir.ir import Alias, Binary as MBinary, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, Drop, EnumTest, FnRef, Forget, GetField, GetTuple, GetVariantField, Intrinsic, Invoke, MakeEnum, MakeStruct, MakeTuple, Move, Unary as MUnary

    em = p.em
    if isinstance(instr, Const):
        if instr.typ in ("Str", "String"):
            from codegen.library import text_constant
            value = text_constant(em.result, instr.value)
            if instr.typ == "String":
                value = p.let(f"call i64 @text_copy(i64 {value})", "tcst")
            p._store(instr.dest, value)
            return
        p._store(instr.dest, p._literal(instr.typ, instr.value))
        return
    if isinstance(instr, Alias):
        p._alias(instr.dest, instr.source)
        return
    if isinstance(instr, Copy):
        p._copy(instr.dest, instr.source)
        return
    if isinstance(instr, Intrinsic):
        from codegen.numbers import lower_number
        vals = [p._load(a) for a in instr.args]
        res = lower_number(p, instr.name, instr.operand_typ, vals, p.node_for(instr.site))
        p._store(instr.dest, res)
        return
    if isinstance(instr, MBinary):
        a, b = p._load(instr.left), p._load(instr.right)
        res = _emit_binary_value(p, instr.op, a, b, instr.typ, p.node_for(instr.site))
        p._store(instr.dest, res)
        return
    if isinstance(instr, MUnary):
        typ = instr.typ
        v = p._load(instr.operand)
        node = p.node_for(instr.site)
        if instr.op == "not":
            res = p.let(f"xor i1 {v}, true")
        elif instr.op == "~":
            res = p.let(f"xor {em.int_ll(typ)} {v}, -1")
        elif instr.op == "-":
            if _is_float(typ):
                res = p.let(f"fneg {em.ll_type(typ)} {v}")
            else:
                ity, width = em.int_ll(typ), int_bits(typ)
                signed = not is_unsigned(typ)
                if em.checked:
                    ov = "s" if signed else "u"
                    zero = "0"
                    pair = p.let(f"call {{ {ity}, i1 }} @llvm.{ov}sub.with.overflow.{ity}({ity} {zero}, {ity} {v})", "ovp")
                    res = p.let(f"extractvalue {{ {ity}, i1 }} {pair}, 0", "ovr")
                    flag = p.let(f"extractvalue {{ {ity}, i1 }} {pair}, 1", "ovf")
                    p.guard(flag, em.too_large("-", typ, node), node)
                else:
                    res = p.let(f"sub {ity} 0, {v}")
        else:
            raise _PilotUnsupported(f"unary operator {instr.op!r}")
        p._store(instr.dest, res)
        return
    if isinstance(instr, MCompare):
        from codegen.numbers import FLOAT_CMP, INT_CMP_SIGNED, INT_CMP_UNSIGNED
        typ = instr.operand_typ
        a, b = p._load(instr.left), p._load(instr.right)
        if typ == "bool":
            pred = {"==": "eq", "!=": "ne"}[instr.op]
            res = p.let(f"icmp {pred} i1 {a}, {b}")
        elif _is_float(typ):
            res = p.let(f"fcmp {FLOAT_CMP[instr.op]} {em.ll_type(typ)} {a}, {b}")
        else:
            table = INT_CMP_UNSIGNED if is_unsigned(typ) else INT_CMP_SIGNED
            res = p.let(f"icmp {table[instr.op]} {em.int_ll(typ)} {a}, {b}")
        p._store(instr.dest, res)
        return
    if isinstance(instr, Move):
        _vec_move(p, instr.dest, instr.source)
        return
    if isinstance(instr, Drop):
        loc = p.locals[instr.local]
        if not (loc.owned and p._vec(loc.typ)):
            raise _PilotUnsupported(f"drop of {loc.typ}")
        if _is_vec(loc.typ):
            _vec_drop(p, instr.local)
        else:
            _elem_drop_at(p, p.addr(instr.local), loc.typ)
        return
    if isinstance(instr, Forget):
        loc = p.locals[instr.local]
        if not (loc.owned and p._vec(loc.typ)):
            raise _PilotUnsupported(f"forget of {loc.typ}")
        p._zero_local(instr.local, loc.typ)
        return
    if isinstance(instr, MCast):
        from .base import double_literal, float_literal
        from syntax.display import readable
        v = p._load(instr.source)
        src, dst = instr.from_typ, instr.to_typ
        node = p.node_for(instr.site)
        if src == dst:
            res = v
        elif _is_float(src) and _is_float(dst):
            res = (p.let(f"fpext float {v} to double") if src == "f32"
                   else p.let(f"fptrunc double {v} to float"))
        elif _is_float(src):
            sty, dty, dw = em.ll_type(src), em.ll_type(dst), int_bits(dst)
            flit = float_literal if src == "f32" else double_literal
            if is_unsigned(dst):
                lo = p.let(f"fcmp oge {sty} {v}, 0x0000000000000000")
                hi = p.let(f"fcmp olt {sty} {v}, {flit(float(1 << dw))}")
                ok = p.let(f"and i1 {lo}, {hi}")
                bad = p.let(f"xor i1 {ok}, true")
                p.guard(bad, f"this number does not fit in {readable(dst)}", node)
                res = p.let(f"fptoui {sty} {v} to {dty}")
            else:
                lo = p.let(f"fcmp oge {sty} {v}, {flit(float(-(1 << (dw - 1))))}")
                hi = p.let(f"fcmp olt {sty} {v}, {flit(float(1 << (dw - 1)))}")
                ok = p.let(f"and i1 {lo}, {hi}")
                bad = p.let(f"xor i1 {ok}, true")
                p.guard(bad, f"this number does not fit in {readable(dst)}", node)
                res = p.let(f"fptosi {sty} {v} to {dty}")
        elif _is_float(dst):
            ity, dty = em.ll_type(src), em.ll_type(dst)
            conv = "uitofp" if is_unsigned(src) else "sitofp"
            res = p.let(f"{conv} {ity} {v} to {dty}")
        else:
            sw, dw = int_bits(src), int_bits(dst)
            src_signed, dst_signed = not is_unsigned(src), not is_unsigned(dst)
            if instr.checked and src_signed != dst_signed:
                bad = p.let(f"icmp slt i{sw} {v}, 0")
                p.guard(bad, em.too_large("cast", dst, node), node)
            if sw == dw:
                res = v
            elif dw < sw:
                res = p.let(f"trunc i{sw} {v} to i{dw}")
            else:
                res = p.let(f"{'sext' if src_signed else 'zext'} i{sw} {v} to i{dw}")
            if instr.checked and dw < sw:
                back = p.let(f"{'sext' if dst_signed else 'zext'} i{dw} {res} to i{sw}")
                bad = p.let(f"icmp ne i{sw} {back}, {v}")
                p.guard(bad, em.too_large("cast", dst, node), node)
        p._store(instr.dest, res)
        return


def _vec_header(p: _MirPilot, lid: int):
    loc = p.locals[lid]
    vt = p.em.ll_type(loc.typ)
    slot = p.addr(lid)
    gd = p.let(f"getelementptr inbounds {vt}, ptr {slot}, i32 0, i32 0", "vgd")
    gl = p.let(f"getelementptr inbounds {vt}, ptr {slot}, i32 0, i32 1", "vgl")
    gc = p.let(f"getelementptr inbounds {vt}, ptr {slot}, i32 0, i32 2", "vgc")
    return vt, slot, gd, gl, gc


def _vec_store_header(p: _MirPilot, vt: str, slot: str, data: str, length: str, cap: str) -> None:
    made = p.let(f"insertvalue {vt} zeroinitializer, ptr {data}, 0", "vh0")
    made = p.let(f"insertvalue {vt} {made}, i64 {length}, 1", "vh1")
    made = p.let(f"insertvalue {vt} {made}, i64 {cap}, 2", "vh2")
    p.line(f"store {vt} {made}, ptr {slot}, align 8")


def _vec_grow(p: _MirPilot, gd: str, gc: str, newcap: str, esz: int, node=None) -> None:
    lim = (2**64 - 1) // esz if esz > 1 else 2**64 - 1
    bad = p.let(f"icmp ugt i64 {newcap}, {lim}", "vlim")
    p.guard(bad, "out of memory", node if node is not None else p.node_for(None))
    bytes_ = newcap if esz == 1 else p.let(f"mul i64 {newcap}, {esz}", "vbts")
    data = p.let(f"load ptr, ptr {gd}, align 8", "vold")
    isnull = p.let(f"icmp eq ptr {data}, null", "visnull")
    l_alloc, l_realloc, l_join = p.label("valloc"), p.label("vrealloc"), p.label("vbuf")
    p.line(f"br i1 {isnull}, label %{l_alloc}, label %{l_realloc}")
    p.out.append(f"{l_alloc}:")
    fresh = p.let(f"call ptr @kaelort_alloc(i64 {bytes_})", "heap")
    p.line(f"br label %{l_join}")
    p.out.append(f"{l_realloc}:")
    again = p.let(f"call ptr @kaelort_realloc(ptr {data}, i64 {bytes_})", "heap")
    p.line(f"br label %{l_join}")
    p.out.append(f"{l_join}:")
    buf = p.let(f"phi ptr [ {fresh}, %{l_alloc} ], [ {again}, %{l_realloc} ]", "vbuf")
    p.line(f"store ptr {buf}, ptr {gd}, align 8")
    p.line(f"store i64 {newcap}, ptr {gc}, align 8")


def _vec_elem_at(p: _MirPilot, data: str, idx: str, elem: str) -> str:
    return p.let(f"getelementptr inbounds {p.em.ll_type(elem)}, ptr {data}, i64 {idx}", "vgep")


def _elem_glue(p: _MirPilot, elem: str, clone: bool = False) -> str:
    from codegen.glue import glue
    return glue(p.em, elem, clone)


def _elem_copy_ptr(p: _MirPilot, dst: str, src: str, elem: str) -> None:
    ll, align = p.em.ll_type(elem), p.em.align_of(elem)
    value = p.let(f"load {ll}, ptr {src}, align {align}", "vel")
    p.line(f"store {ll} {value}, ptr {dst}, align {align}")


def _elem_clone_at(p: _MirPilot, ptr: str, elem: str) -> None:
    if p.em.owns(elem):
        fn = _elem_glue(p, elem, True)
        if fn != "null":
            p.line(f"call void {fn}(ptr {ptr})")


def _elem_drop_at(p: _MirPilot, ptr: str, elem: str) -> None:
    if p.em.owns(elem):
        fn = _elem_glue(p, elem)
        if fn != "null":
            p.line(f"call void {fn}(ptr {ptr})")


def _vec_destroy_range(p: _MirPilot, data: str, start: str, count: str, elem: str) -> None:
    if not p.em.owns(elem):
        return
    fn = _elem_glue(p, elem)
    if fn == "null":
        return
    if start == "0":
        at = data
    else:
        at = _vec_elem_at(p, data, start, elem)
    esz = p.em.elem_size_align(elem)[0]
    p.line(f"call void @slots_apply(ptr {at}, i64 {count}, i64 {esz}, ptr {fn})")


def _vec_reverse(p: _MirPilot, data: str, length: str, elem: str) -> None:
    ll, align = p.em.ll_type(elem), p.em.align_of(elem)
    has2 = p.let(f"icmp ugt i64 {length}, 1", "vrlen")
    l_loop, l_body, l_done = p.label("vrev"), p.label("vrevb"), p.label("vrevd")
    p.line("store i64 0, ptr %mloop, align 8")
    p.line(f"br i1 {has2}, label %{l_loop}, label %{l_done}")
    p.out.append(f"{l_loop}:")
    lo = p.let("load i64, ptr %mloop, align 8", "vrlo")
    last = p.let(f"sub i64 {length}, 1", "vrlast")
    hi = p.let(f"sub i64 {last}, {lo}", "vrhi")
    cont = p.let(f"icmp ult i64 {lo}, {hi}", "vrcmp")
    p.line(f"br i1 {cont}, label %{l_body}, label %{l_done}")
    p.out.append(f"{l_body}:")
    pa = _vec_elem_at(p, data, lo, elem)
    pb = _vec_elem_at(p, data, hi, elem)
    va = p.let(f"load {ll}, ptr {pa}, align {align}", "vrva")
    vb = p.let(f"load {ll}, ptr {pb}, align {align}", "vrvb")
    p.line(f"store {ll} {vb}, ptr {pa}, align {align}")
    p.line(f"store {ll} {va}, ptr {pb}, align {align}")
    nxt = p.let(f"add i64 {lo}, 1", "vrnxt")
    p.line(f"store i64 {nxt}, ptr %mloop, align 8")
    p.line(f"br label %{l_loop}")
    p.out.append(f"{l_done}:")


def _vec_move(p: _MirPilot, dest: int, source: int) -> None:
    if dest == source:
        return
    typ = p.locals[dest].typ
    if not p._vec(typ):
        raise _PilotUnsupported(f"move of {typ}")
    if _is_slice(typ):
        sp, sn = p._slice_of(source)
        p._store_slice(dest, sp, sn)
        p._store_slice(source, "null", "0")
        return
    ll = p.em.ll_type(typ)
    align = p.em.align_of(typ)
    dst, src = p.addr(dest), p.addr(source)
    if p._mem(typ):
        p._memcpy(dst, src, typ)
        p.line(f"store {ll} zeroinitializer, ptr {src}, align {align}")
        return
    value = p.let(f"load {ll}, ptr {src}, align {align}", "vmv")
    p.line(f"store {ll} {value}, ptr {dst}, align {align}")
    p.line(f"store {ll} zeroinitializer, ptr {src}, align {align}")


def _vec_drop(p: _MirPilot, lid: int) -> None:
    loc = p.locals[lid]
    if not (_is_vec(loc.typ) and loc.owned):
        raise _PilotUnsupported(f"drop of {loc.typ}")
    elem = vec_elem(loc.typ)
    vt, slot, gd, gl, _gc = _vec_header(p, lid)
    data = p.let(f"load ptr, ptr {gd}, align 8", "vdrop")
    ln = p.let(f"load i64, ptr {gl}, align 8", "vdroplen")
    _vec_destroy_range(p, data, "0", ln, elem)
    p.line(f"call void @kaelort_free(ptr {data})")
    p.line(f"store {vt} zeroinitializer, ptr {slot}, align 8")


def _emit_builtin_vec(p: _MirPilot, instr) -> None:
    em = p.em
    kind = instr.kind
    site = dict(instr.meta).get("site")
    node = p.node_for(site) if site is not None else p.em.fn
    if kind == "vec_new":
        elem = vec_elem(instr.result_typ or "")
        esz = em.elem_size_align(elem)[0]
        data, cap = "null", "0"
        if dict(instr.meta).get("has_capacity"):
            aid = instr.args[0]
            cap = p._to_i64(p._load(aid), p.locals[aid].typ)
            if esz == 1:
                bytes_ = cap
            else:
                lim = (2**64 - 1) // esz
                over = p.let(f"icmp ugt i64 {cap}, {lim}", "vlim")
                p.guard(over, "out of memory", node)
                bytes_ = p.let(f"mul i64 {cap}, {esz}", "vbts")
            data = p.let(f"call ptr @kaelort_alloc(i64 {bytes_})", "heap")
        _vec_store_header(p, em.ll_type(instr.result_typ), p.addr(instr.dest), data, "0", cap)
        return
    if kind in ("__clone", "vec_clone", "deep_clone"):
        recv = instr.args[0]
        elem = vec_elem(p.locals[recv].typ)
        esz = em.elem_size_align(elem)[0]
        vt = em.ll_type(p.locals[recv].typ)
        src, dst = p.addr(recv), p.addr(instr.dest)
        hdr = p.let(f"load {vt}, ptr {src}, align 8", "vhdr")
        p.line(f"store {vt} {hdr}, ptr {dst}, align 8")
        clone_fn = _elem_glue(p, elem, True) if em.owns(elem) else "null"
        p.line(f"call void @slots_clone(ptr {dst}, i64 {esz}, ptr {clone_fn})")
        return
    recv = instr.args[0]
    elem = vec_elem(p.locals[recv].typ)
    esz = em.elem_size_align(elem)[0]
    elem_ll = em.ll_type(elem)
    align = em.align_of(elem)
    vt, slot, gd, gl, gc = _vec_header(p, recv)
    if kind == "vec_push":
        val = p._raw_load(instr.args[1], elem)
        data = p.let(f"load ptr, ptr {gd}, align 8", "vpd")
        ln = p.let(f"load i64, ptr {gl}, align 8", "vpl")
        cap = p.let(f"load i64, ptr {gc}, align 8", "vpc")
        need = p.let(f"icmp uge i64 {ln}, {cap}", "vneed")
        l_grow, l_after = p.label("vgrow"), p.label("vafter")
        p.line(f"br i1 {need}, label %{l_grow}, label %{l_after}")
        p.out.append(f"{l_grow}:")
        isz = p.let(f"icmp eq i64 {cap}, 0", "vcz")
        half = p.let(f"icmp ugt i64 {cap}, {(2**64 - 1) // 2}", "vov")
        p.guard(half, "out of memory", node)
        doubled = p.let(f"shl i64 {cap}, 1", "vdbl")
        newcap = p.let(f"select i1 {isz}, i64 4, i64 {doubled}", "vncap")
        _vec_grow(p, gd, gc, newcap, esz, node)
        p.line(f"br label %{l_after}")
        p.out.append(f"{l_after}:")
        data2 = p.let(f"load ptr, ptr {gd}, align 8", "vp2d")
        ln2 = p.let(f"load i64, ptr {gl}, align 8", "vp2l")
        ptr = _vec_elem_at(p, data2, ln2, elem)
        p.line(f"store {elem_ll} {val}, ptr {ptr}, align {align}")
        ln3 = p.let(f"add i64 {ln2}, 1", "vplen")
        p.line(f"store i64 {ln3}, ptr {gl}, align 8")
        if em.owns(elem):
            p._zero_local(instr.args[1], elem)
    elif kind == "vec_pop":
        data = p.let(f"load ptr, ptr {gd}, align 8", "vpd")
        ln = p.let(f"load i64, ptr {gl}, align 8", "vpl")
        empty = p.let(f"icmp eq i64 {ln}, 0", "vempty")
        p.guard(empty, "pop from an empty list", node)
        nlen = p.let(f"sub i64 {ln}, 1", "vplen")
        p.line(f"store i64 {nlen}, ptr {gl}, align 8")
        ptr = _vec_elem_at(p, data, nlen, elem)
        val = p.let(f"load {elem_ll}, ptr {ptr}, align {align}", "vpop")
        p._raw_store(instr.dest, val, elem)
    elif kind == "vec_clear":
        data = p.let(f"load ptr, ptr {gd}, align 8", "vcd")
        ln = p.let(f"load i64, ptr {gl}, align 8", "vcl")
        _vec_destroy_range(p, data, "0", ln, elem)
        p.line(f"store i64 0, ptr {gl}, align 8")
    elif kind == "vec_capacity":
        capv = p.let(f"load i64, ptr {gc}, align 8", "vcap")
        p._store(instr.dest, capv)
    elif kind == "vec_reserve":
        aid = instr.args[1]
        minimum = p._to_i64(p._load(aid), p.locals[aid].typ)
        cap = p.let(f"load i64, ptr {gc}, align 8", "vcap")
        need = p.let(f"icmp ugt i64 {minimum}, {cap}", "vres")
        l_grow, l_after = p.label("vrgrow"), p.label("vrafter")
        p.line(f"br i1 {need}, label %{l_grow}, label %{l_after}")
        p.out.append(f"{l_grow}:")
        _vec_grow(p, gd, gc, minimum, esz, node)
        p.line(f"br label %{l_after}")
        p.out.append(f"{l_after}:")
    elif kind == "vec_truncate":
        aid = instr.args[1]
        n = p._to_i64(p._load(aid), p.locals[aid].typ)
        drop_fn = _elem_glue(p, elem) if em.owns(elem) else "null"
        p.line(f"call void @vec_truncate(ptr {slot}, i64 {n}, i64 {esz}, ptr {drop_fn})")
    elif kind == "vec_swap":
        data = p.let(f"load ptr, ptr {gd}, align 8", "vpd")
        ln = p.let(f"load i64, ptr {gl}, align 8", "vpl")
        em.record_builtin_guard_decision(node, "vec_swap")
        ids = []
        for aid in instr.args[1:]:
            idx = p._to_i64(p._load(aid), p.locals[aid].typ)
            bad = p.let(f"icmp uge i64 {idx}, {ln}", "voob")
            p.guard(bad, "index out of bounds", node)
            ids.append(idx)
        pa, pb = (_vec_elem_at(p, data, idx, elem) for idx in ids)
        va = p.let(f"load {elem_ll}, ptr {pa}, align {align}", "vswa")
        vb = p.let(f"load {elem_ll}, ptr {pb}, align {align}", "vswb")
        p.line(f"store {elem_ll} {vb}, ptr {pa}, align {align}")
        p.line(f"store {elem_ll} {va}, ptr {pb}, align {align}")
    elif kind == "vec_swap_remove":
        data = p.let(f"load ptr, ptr {gd}, align 8", "vpd")
        ln = p.let(f"load i64, ptr {gl}, align 8", "vpl")
        aid = instr.args[1]
        idx = p._to_i64(p._load(aid), p.locals[aid].typ)
        em.record_builtin_guard_decision(node, "vec_swap_remove")
        bad = p.let(f"icmp uge i64 {idx}, {ln}", "voob")
        p.guard(bad, "index out of bounds", node)
        last = p.let(f"sub i64 {ln}, 1", "vlast")
        p_last = _vec_elem_at(p, data, last, elem)
        p_idx = _vec_elem_at(p, data, idx, elem)
        last_val = p.let(f"load {elem_ll}, ptr {p_last}, align {align}", "vlastv")
        old_val = p.let(f"load {elem_ll}, ptr {p_idx}, align {align}", "voldv")
        p.line(f"store {elem_ll} {last_val}, ptr {p_idx}, align {align}")
        p.line(f"store i64 {last}, ptr {gl}, align 8")
        p._raw_store(instr.dest, old_val, elem)
    elif kind == "vec_try_pop":
        opt = instr.result_typ
        ot = em.ll_type(opt)
        out_base = p.slot[instr.dest]
        variants = em.enums[opt]
        some_idx = next(i for i, (vn, _pl) in enumerate(variants) if vn == "Some")
        none_idx = next(i for i, (vn, _pl) in enumerate(variants) if vn == "None")
        data = p.let(f"load ptr, ptr {gd}, align 8", "vtpd")
        ln = p.let(f"load i64, ptr {gl}, align 8", "vtpl")
        empty = p.let(f"icmp eq i64 {ln}, 0", "vtpemp")
        l_none, l_some, l_done = p.label("vtnone"), p.label("vtsome"), p.label("vtend")
        p.line(f"br i1 {empty}, label %{l_none}, label %{l_some}")
        p.out.append(f"{l_none}:")
        p.line(f"store {ot} zeroinitializer, ptr {out_base}, align {em.align_of(opt)}")
        p.line(f"store i32 {none_idx}, ptr {out_base}, align 4")
        p.line(f"br label %{l_done}")
        p.out.append(f"{l_some}:")
        p.line(f"store {ot} zeroinitializer, ptr {out_base}, align {em.align_of(opt)}")
        p.line(f"store i32 {some_idx}, ptr {out_base}, align 4")
        nlen = p.let(f"sub i64 {ln}, 1", "vtplen")
        p.line(f"store i64 {nlen}, ptr {gl}, align 8")
        ptr = _vec_elem_at(p, data, nlen, elem)
        val = p.let(f"load {elem_ll}, ptr {ptr}, align {align}", "vtpv")
        payload = p.let(f"getelementptr inbounds {ot}, ptr {out_base}, i32 0, i32 1", "vtpay")
        p.line(f"store {elem_ll} {val}, ptr {payload}, align {em.align_of(elem)}")
        p.line(f"br label %{l_done}")
        p.out.append(f"{l_done}:")
    elif kind == "vec_resize":
        aid, vid = instr.args[1], instr.args[2]
        new_len = p._to_i64(p._load(aid), p.locals[aid].typ)
        fill = p._raw_load(vid, elem)
        owned_elem = em.owns(elem)
        fill_ptr = p.addr(vid) if owned_elem else None
        cur = p.let(f"load i64, ptr {gl}, align 8", "vrslen")
        l_sh, l_gt, l_chk, l_gr, l_fill, l_loop, l_body, l_set, l_done = (
            p.label("vrssh"), p.label("vrsgt"), p.label("vrschk"), p.label("vrsgr"),
            p.label("vrsfill"), p.label("vrsloop"), p.label("vrsbody"), p.label("vrsset"),
            p.label("vrsdone"))
        shrink = p.let(f"icmp ult i64 {new_len}, {cur}", "vrsshr")
        p.line(f"br i1 {shrink}, label %{l_sh}, label %{l_gt}")
        p.out.append(f"{l_sh}:")
        if owned_elem:
            data_s = p.let(f"load ptr, ptr {gd}, align 8", "vrsdsh")
            cnt_s = p.let(f"sub i64 {cur}, {new_len}", "vrscnt")
            _vec_destroy_range(p, data_s, new_len, cnt_s, elem)
        p.line(f"store i64 {new_len}, ptr {gl}, align 8")
        p.line(f"br label %{l_done}")
        p.out.append(f"{l_gt}:")
        greater = p.let(f"icmp ugt i64 {new_len}, {cur}", "vrsg")
        p.line(f"br i1 {greater}, label %{l_chk}, label %{l_done}")
        p.out.append(f"{l_chk}:")
        cap0 = p.let(f"load i64, ptr {gc}, align 8", "vrscap")
        need = p.let(f"icmp ugt i64 {new_len}, {cap0}", "vrsneed")
        p.line(f"br i1 {need}, label %{l_gr}, label %{l_fill}")
        p.out.append(f"{l_gr}:")
        _vec_grow(p, gd, gc, new_len, esz, node)
        p.line(f"br label %{l_fill}")
        p.out.append(f"{l_fill}:")
        data = p.let(f"load ptr, ptr {gd}, align 8", "vrsdata")
        p.line(f"store i64 {cur}, ptr %mloop, align 8")
        p.line(f"br label %{l_loop}")
        p.out.append(f"{l_loop}:")
        idx = p.let("load i64, ptr %mloop, align 8", "vrsidx")
        cont = p.let(f"icmp ult i64 {idx}, {new_len}", "vrscmp")
        p.line(f"br i1 {cont}, label %{l_body}, label %{l_set}")
        p.out.append(f"{l_body}:")
        ptr = _vec_elem_at(p, data, idx, elem)
        p.line(f"store {elem_ll} {fill}, ptr {ptr}, align {align}")
        if owned_elem:
            _elem_clone_at(p, ptr, elem)
        nxt = p.let(f"add i64 {idx}, 1", "vrsnxt")
        p.line(f"store i64 {nxt}, ptr %mloop, align 8")
        p.line(f"br label %{l_loop}")
        p.out.append(f"{l_set}:")
        p.line(f"store i64 {new_len}, ptr {gl}, align 8")
        p.line(f"br label %{l_done}")
        p.out.append(f"{l_done}:")
        if owned_elem:
            _elem_drop_at(p, fill_ptr, elem)
            p._zero_local(vid, elem)
    elif kind == "vec_reverse":
        data = p.let(f"load ptr, ptr {gd}, align 8", "vrvd")
        ln = p.let(f"load i64, ptr {gl}, align 8", "vrvl")
        _vec_reverse(p, data, ln, elem)
    elif kind == "vec_sort":
        from codegen.glue import sort_numbers_kind
        data, ln = p._vec_of(recv)
        p.line(f"call void @sort_numbers(ptr {data}, i64 {ln}, i32 {sort_numbers_kind(elem)})")
    elif kind == "vec_extend_from_slice":
        other_id = instr.args[1]
        other_typ = p.locals[other_id].typ
        if _is_slice(other_typ):
            src_ptr, src_len = p._slice_of(other_id)
        elif _is_vec(other_typ):
            src_ptr, src_len = p._vec_of(other_id)
        elif p._mem(other_typ) and array_parts(other_typ) is not None:
            src_ptr, src_len = p.addr(other_id), str(array_parts(other_typ)[1])
        else:
            raise _PilotUnsupported(f"extend_from_slice source {other_typ}")
        l_go, l_gr, l_copy, l_done = (p.label("vextgo"), p.label("vextgr"),
                                      p.label("vextcopy"), p.label("vextdone"))
        not_empty = p.let(f"icmp ugt i64 {src_len}, 0", "vextnz")
        p.line(f"br i1 {not_empty}, label %{l_go}, label %{l_done}")
        p.out.append(f"{l_go}:")
        cur = p.let(f"load i64, ptr {gl}, align 8", "vextlen")
        cap = p.let(f"load i64, ptr {gc}, align 8", "vextcap")
        new_len = p.let(f"add i64 {cur}, {src_len}", "vextnew")
        over = p.let(f"icmp ult i64 {new_len}, {cur}", "vextov")
        p.guard(over, "out of memory", node)
        need = p.let(f"icmp ugt i64 {new_len}, {cap}", "vextneed")
        p.line(f"br i1 {need}, label %{l_gr}, label %{l_copy}")
        p.out.append(f"{l_gr}:")
        isz = p.let(f"icmp eq i64 {cap}, 0", "vextz")
        doubled = p.let(f"shl i64 {cap}, 1", "vextdbl")
        least = p.let(f"select i1 {isz}, i64 4, i64 {doubled}", "vextleast")
        bigger = p.let(f"icmp ugt i64 {new_len}, {least}", "vextbig")
        newcap = p.let(f"select i1 {bigger}, i64 {new_len}, i64 {least}", "vextncap")
        _vec_grow(p, gd, gc, newcap, esz, node)
        p.line(f"br label %{l_copy}")
        p.out.append(f"{l_copy}:")
        data = p.let(f"load ptr, ptr {gd}, align 8", "vextdat")
        if em.owns(elem):
            dst_base = _vec_elem_at(p, data, cur, elem)
            p.line("store i64 0, ptr %mloop, align 8")
            l_loop, l_body, l_finish = p.label("vextloop"), p.label("vextbody"), p.label("vextfin")
            p.line(f"br label %{l_loop}")
            p.out.append(f"{l_loop}:")
            idx = p.let("load i64, ptr %mloop, align 8", "vextidx")
            cont = p.let(f"icmp ult i64 {idx}, {src_len}", "vextcmp")
            p.line(f"br i1 {cont}, label %{l_body}, label %{l_finish}")
            p.out.append(f"{l_body}:")
            srcp = _vec_elem_at(p, src_ptr, idx, elem)
            dstp = _vec_elem_at(p, dst_base, idx, elem)
            _elem_copy_ptr(p, dstp, srcp, elem)
            _elem_clone_at(p, dstp, elem)
            nxt = p.let(f"add i64 {idx}, 1", "vextnxt")
            p.line(f"store i64 {nxt}, ptr %mloop, align 8")
            p.line(f"br label %{l_loop}")
            p.out.append(f"{l_finish}:")
            p.line(f"store i64 {new_len}, ptr {gl}, align 8")
            p.line(f"br label %{l_done}")
        else:
            dst = _vec_elem_at(p, data, cur, elem)
            cbytes = p.let(f"mul i64 {src_len}, {esz}", "vextbts")
            p.line(f"call void @llvm.memmove.p0.p0.i64(ptr {dst}, ptr {src_ptr}, i64 {cbytes}, i1 false)")
            p.line(f"store i64 {new_len}, ptr {gl}, align 8")
            p.line(f"br label %{l_done}")
        p.out.append(f"{l_done}:")
    else:
        raise _PilotUnsupported(f"builtin {kind}")


def _capture_layout(em, fn) -> tuple[list[tuple[str, str, int, int, int]], int]:
    locals_ = fn.local_map()
    modes = fn.param_modes or ("",) * len(fn.params)
    out = []
    offset = 0
    for index, pid in enumerate(fn.params[2:], 2):
        typ = locals_[pid].typ
        mode = modes[index] if index < len(modes) else ""
        if mode == "inout":
            size, align = 8, 8
        else:
            size, align = em.elem_size_align(typ)
            align = max(1, align)
        offset = (offset + align - 1) // align * align
        out.append((typ, mode, offset, size, align))
        offset += size
    return out, offset


def _text_scratch_slots(p: _MirPilot) -> dict[int, str]:
    from mir.ir import Builtin
    out: dict[int, str] = {}
    for block in p.blocks:
        for instr in block.instructions:
            if isinstance(instr, Builtin) and instr.kind in ("lib_trim", "lib_cut"):
                out[id(instr)] = f"%mtext{len(out)}"
    return out


def _sort_context_size(p: _MirPilot) -> int:
    from mir.ir import Builtin
    need = 0
    for block in p.blocks:
        for instr in block.instructions:
            if not isinstance(instr, Builtin) or instr.kind != "lib_sort_by":
                continue
            if dict(instr.meta).get("natural"):
                continue
            closure = dict(instr.meta).get("closure")
            cf = p.functions.get(closure)
            if cf is None:
                continue
            _layout, total = _capture_layout(p.em, cf)
            need = max(need, total)
    return need


def _ensure_sort_helpers(p: _MirPilot, closure_name: str, elem: str) -> tuple[str, str]:
    em = p.em
    safe = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in f"{em.canonical}_{closure_name}")
    less = f"@__kaelo_pilot_less_{safe}"
    sort_name = f"@__kaelo_pilot_sort_{safe}"
    cmp_name = f"@__kaelo_pilot_cmp_{safe}"
    sort_key = f"pilot_sort_{safe}"
    if sort_key not in em.result.glue:
        cf = p.functions[closure_name]
        evidence = {node: dict(pairs) for node, pairs in cf.check_evidence}
        cp = _MirPilot(em, cf, evidence, functions=p.functions, note_decisions=False)
        cp.no_debug = True
        lines = _emit_function(cp, symbol=cmp_name)
        em.result.glue[f"pilot_closure_{safe}"] = "\n".join(lines)
        layout, _total = _capture_layout(em, cf)
        ll, align = em.ll_type(elem), em.align_of(elem)
        modes = cf.param_modes or ("",) * len(cf.params)
        wrapper = [f"define internal i1 {less}(ptr %c, ptr %a, ptr %b) {{"]
        call_args: list[str] = []

        def from_storage(ptr: str, typ: str, mode: str, stem: str) -> list[str]:
            if _is_slice(typ):
                lty, talign = em.ll_type(typ), em.align_of(typ)
                value = f"%{stem}_v"
                wrapper.append(f"  {value} = load {lty}, ptr {ptr}, align {talign}")
                p0, n0 = f"%{stem}_p", f"%{stem}_n"
                wrapper.append(f"  {p0} = extractvalue {lty} {value}, 0")
                wrapper.append(f"  {n0} = extractvalue {lty} {value}, 1")
                return [f"ptr {p0}", f"i64 {n0}"]
            if mode == "inout" or p._mem(typ):
                return [f"ptr {ptr}"]
            lty, talign = em.ll_type(typ), em.align_of(typ)
            value = f"%{stem}_v"
            wrapper.append(f"  {value} = load {lty}, ptr {ptr}, align {talign}")
            return [f"{lty} {c_ext(typ)}{value}"]

        for stem, ptr, index in (("a", "%a", 0), ("b", "%b", 1)):
            mode = modes[index] if index < len(modes) else ""
            call_args += from_storage(ptr, elem, mode, stem)
        for i, (ctype, mode, off, _size, calign) in enumerate(layout):
            field = f"%cp{i}_p"
            wrapper.append(f"  {field} = getelementptr inbounds i8, ptr %c, i64 {off}")
            if mode == "inout":
                value = f"%cp{i}"
                wrapper.append(f"  {value} = load ptr, ptr {field}, align 8")
                call_args.append(f"ptr {value}")
            else:
                call_args += from_storage(field, ctype, mode, f"cp{i}")
        wrapper.append(f"  %r = call {c_ext('i32')}i32 {cmp_name}({', '.join(call_args)})")
        wrapper.append("  %lt = icmp slt i32 %r, 0")
        wrapper.append("  ret i1 %lt")
        wrapper.append("}")
        em.result.glue[f"pilot_less_{safe}"] = "\n".join(wrapper)
        from codegen.glue import sort_ir
        size, _ = em.elem_size_align(elem)
        sll = {16: "<2 x i64>", 32: "<4 x i64>"}.get(size, ll)
        em.result.glue[sort_key] = sort_ir(sort_name, less, sll, align, size)
    return less, sort_name


def _emit_builtin_sort_by(p: _MirPilot, instr) -> None:
    em = p.em
    meta = dict(instr.meta)
    recv = instr.args[0]
    recv_typ = p.locals[recv].typ
    if _is_vec(recv_typ):
        elem = vec_elem(recv_typ)
        data, ln = p._vec_of(recv)
    elif _is_slice(recv_typ):
        elem = slice_elem(recv_typ)
        data, ln = p._slice_of(recv)
    elif p._mem(recv_typ) and array_parts(recv_typ) is not None:
        elem, count = array_parts(recv_typ)
        data, ln = p.addr(recv), str(count)
    else:
        raise _PilotUnsupported("sort_by receiver")
    natural = meta.get("natural")
    if natural:
        from codegen.glue import sort_numbers_kind
        p.line(f"call void @sort_numbers(ptr {data}, i64 {ln}, i32 {sort_numbers_kind(elem, natural == 'down')})")
        return
    closure = meta["closure"]
    cf = p.functions[closure]
    layout, total = _capture_layout(em, cf)
    ctx = "null"
    if layout:
        if total > p.sort_ctx_size:
            raise _PilotUnsupported("sort_by context size")
        ctx = "%msortctx"
        for i, (ctype, mode, off, _size, align) in enumerate(layout):
            lid = instr.args[1 + i]
            dest = p.let(f"getelementptr inbounds [{p.sort_ctx_size} x i8], ptr %msortctx, "
                         f"i64 0, i64 {off}", "scap")
            if mode == "inout":
                p.line(f"store ptr {p.addr(lid)}, ptr {dest}, align 8")
            else:
                val = p._raw_load(lid, ctype)
                p.line(f"store {em.ll_type(ctype)} {val}, ptr {dest}, align {align}")
    _less, sort_name = _ensure_sort_helpers(p, closure, elem)
    p.line(f"call void {sort_name}(ptr {ctx}, ptr {data}, i64 {ln}, i64 64, ptr null)")


def _emit_builtin_sort_fill(p: _MirPilot, instr) -> None:
    from mir.ir import Alias, Binary as MBinary, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, EnumTest, FnRef, GetField, GetTuple, GetVariantField, Invoke, MakeEnum, MakeStruct, MakeTuple, Unary as MUnary
    em = p.em
    if instr.kind == "vec_sort":
        recv = instr.args[0]
        recv_typ = p.locals[recv].typ
        elem, count = array_parts(recv_typ)
        from codegen.glue import sort_numbers_kind
        kind = sort_numbers_kind(elem)
        p.line(f"call void @sort_numbers(ptr {p.addr(recv)}, i64 {count}, i32 {kind})")
        return
    if instr.kind in ("slice_fill", "slice_swap", "slice_copy_from_slice"):
        recv = instr.args[0]
        recv_typ = p.locals[recv].typ
        elem = slice_elem(recv_typ)
        ptr, length = p._slice_of(recv)
        site = dict(instr.meta).get("site")
        node = p.node_for(site) if site is not None else p.em.fn
        if instr.kind == "slice_fill":
            val = p._load(instr.args[1])
            p.line("store i64 0, ptr %mloop, align 8")
            l_cond, l_body, l_done = p.label("fillc"), p.label("fillb"), p.label("filld")
            p.line(f"br label %{l_cond}")
            p.out.append(f"{l_cond}:")
            idx = p.let("load i64, ptr %mloop, align 8", "fidx")
            cmp = p.let(f"icmp ult i64 {idx}, {length}", "fcmp")
            p.line(f"br i1 {cmp}, label %{l_body}, label %{l_done}")
            p.out.append(f"{l_body}:")
            eptr = p.let(f"getelementptr inbounds {em.ll_type(elem)}, ptr {ptr}, i64 {idx}", "fep")
            p.line(f"store {em.ll_type(elem)} {val}, ptr {eptr}, align {em.align_of(elem)}")
            nxt = p.let(f"add i64 {idx}, 1", "fnxt")
            p.line(f"store i64 {nxt}, ptr %mloop, align 8")
            p.line(f"br label %{l_cond}")
            p.out.append(f"{l_done}:")
            return
        if instr.kind == "slice_swap":
            i_idx = p._to_i64(p._load(instr.args[1]), p.locals[instr.args[1]].typ)
            j_idx = p._to_i64(p._load(instr.args[2]), p.locals[instr.args[2]].typ)
            o1 = p.let(f"icmp uge i64 {i_idx}, {length}", "sw1")
            o2 = p.let(f"icmp uge i64 {j_idx}, {length}", "sw2")
            bad = p.let(f"or i1 {o1}, {o2}", "swbad")
            em.record_builtin_guard_decision(node, "slice_swap", mir_certificate="not_certified")
            p.guard(bad, "index out of bounds", node)
            p1 = p.let(f"getelementptr inbounds {em.ll_type(elem)}, ptr {ptr}, i64 {i_idx}", "swp1")
            p2 = p.let(f"getelementptr inbounds {em.ll_type(elem)}, ptr {ptr}, i64 {j_idx}", "swp2")
            v1 = p.let(f"load {em.ll_type(elem)}, ptr {p1}, align {em.align_of(elem)}", "swv1")
            v2 = p.let(f"load {em.ll_type(elem)}, ptr {p2}, align {em.align_of(elem)}", "swv2")
            p.line(f"store {em.ll_type(elem)} {v2}, ptr {p1}, align {em.align_of(elem)}")
            p.line(f"store {em.ll_type(elem)} {v1}, ptr {p2}, align {em.align_of(elem)}")
            return
        other = instr.args[1]
        sptr, slen = p._slice_of(other)
        eq = p.let(f"icmp eq i64 {length}, {slen}", "cpeq")
        bad = p.let(f"xor i1 {eq}, true", "cpbad")
        em.record_builtin_guard_decision(node, "slice_copy_from_slice", mir_certificate="not_certified")
        p.guard(bad, "slice bounds mismatch", node)
        esz, _align = em.elem_size_align(elem)
        nbytes = p.let(f"mul i64 {length}, {esz}", "cpbytes")
        p.line(f"call void @llvm.memmove.p0.p0.i64(ptr {ptr}, ptr {sptr}, i64 {nbytes}, i1 false)")
        return


def _emit_builtin_slice_read(p: _MirPilot, instr) -> None:
    from mir.ir import Alias, Binary as MBinary, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, EnumTest, FnRef, GetField, GetTuple, GetVariantField, Invoke, MakeEnum, MakeStruct, MakeTuple, Unary as MUnary
    em = p.em
    if instr.kind in ("slice_first", "slice_last"):
        recv = instr.args[0]
        recv_typ = p.locals[recv].typ
        dynamic_len = _is_slice(recv_typ) or _is_vec(recv_typ)
        if _is_slice(recv_typ):
            base_ptr, length = p._slice_of(recv)
            elem_typ = slice_elem(recv_typ)
        elif _is_vec(recv_typ):
            base_ptr, length = p._vec_of(recv)
            elem_typ = vec_elem(recv_typ)
        else:
            elem_typ, count = array_parts(recv_typ)
            arr_ty = em.ll_type(recv_typ)
            base_ptr, length = p.addr(recv), str(count)
        opt = instr.result_typ
        ot = em.ll_type(opt)
        out_base = p.slot[instr.dest]
        variants = em.enums[opt]
        some_idx = next(i for i, (vn, _pl) in enumerate(variants) if vn == "Some")
        none_idx = next(i for i, (vn, _pl) in enumerate(variants) if vn == "None")
        empty = p.let(f"icmp eq i64 {length}, 0", "isemp")
        l_none, l_some, l_done = p.label("onone"), p.label("osome"), p.label("oend")
        p.line(f"br i1 {empty}, label %{l_none}, label %{l_some}")
        p.out.append(f"{l_none}:")
        p.line(f"store {ot} zeroinitializer, ptr {out_base}, align {em.align_of(opt)}")
        p.line(f"store i32 {none_idx}, ptr {out_base}, align 4")
        p.line(f"br label %{l_done}")
        p.out.append(f"{l_some}:")
        p.line(f"store {ot} zeroinitializer, ptr {out_base}, align {em.align_of(opt)}")
        p.line(f"store i32 {some_idx}, ptr {out_base}, align 4")
        if dynamic_len:
            if instr.kind == "slice_first":
                eptr = base_ptr
            else:
                last = p.let(f"sub i64 {length}, 1", "lasti")
                eptr = p.let(f"getelementptr inbounds {em.ll_type(elem_typ)}, ptr {base_ptr}, i64 {last}", "lastp")
        else:
            idx = "0" if instr.kind == "slice_first" else str(count - 1)
            eptr = p.let(f"getelementptr inbounds {arr_ty}, ptr {base_ptr}, i64 0, i64 {idx}", "felem")
        payload = p.let(f"getelementptr inbounds {ot}, ptr {out_base}, i32 0, i32 1", "opay")
        if p._mem(elem_typ):
            p._memcpy(payload, eptr, elem_typ)
        else:
            et = em.ll_type(elem_typ)
            v = p.let(f"load {et}, ptr {eptr}, align {em.align_of(elem_typ)}", "eval")
            p.line(f"store {et} {v}, ptr {payload}, align {em.align_of(elem_typ)}")
        p.line(f"br label %{l_done}")
        p.out.append(f"{l_done}:")
        return
    if instr.kind == "slice_view":
        recv = instr.args[0]
        recv_typ = p.locals[recv].typ
        full = bool(dict(instr.meta).get("full"))
        if _is_slice(recv_typ):
            base, length = p._slice_of(recv)
            elem = slice_elem(recv_typ)
        elif _is_vec(recv_typ):
            base, length = p._vec_of(recv)
            elem = vec_elem(recv_typ)
        else:
            elem, count = array_parts(recv_typ)
            arr_ty = em.ll_type(recv_typ)
            base = p.let(f"getelementptr inbounds {arr_ty}, ptr {p.addr(recv)}, i64 0, i64 0", "slv")
            length = str(count)
        if full:
            p._store_slice(instr.dest, base, length)
            return
        lo = p._to_i64(p._load(instr.args[1]), p.locals[instr.args[1]].typ)
        hi = p._to_i64(p._load(instr.args[2]), p.locals[instr.args[2]].typ)
        ok1 = p.let(f"icmp ule i64 {lo}, {hi}", "slok1")
        ok2 = p.let(f"icmp ule i64 {hi}, {length}", "slok2")
        ok = p.let(f"and i1 {ok1}, {ok2}", "slok")
        bad = p.let(f"xor i1 {ok}, true", "slbad")
        site = dict(instr.meta).get("site")
        node = p.node_for(site) if site is not None else p.em.fn
        em.record_builtin_guard_decision(node, "slice_view", mir_certificate="not_certified")
        p.guard(bad, "slice bounds out of range", node)
        sp = p.let(f"getelementptr inbounds {em.ll_type(elem)}, ptr {base}, i64 {lo}", "sptr")
        ln = p.let(f"sub i64 {hi}, {lo}", "slen")
        p._store_slice(instr.dest, sp, ln)
        return


def _emit_builtin_array(p: _MirPilot, instr) -> None:
    from mir.ir import Alias, Binary as MBinary, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, EnumTest, FnRef, GetField, GetTuple, GetVariantField, Invoke, MakeEnum, MakeStruct, MakeTuple, Unary as MUnary
    em = p.em
    if instr.kind == "array_of":
        elem, count = array_parts(instr.result_typ)
        arr_ty = em.ll_type(instr.result_typ)
        base = p.addr(instr.dest)
        for i, lid in enumerate(instr.args):
            eptr = p.let(f"getelementptr inbounds {arr_ty}, ptr {base}, i64 0, i64 {i}", "gepa")
            p._store_at(lid, eptr, elem)
        return


def _emit_builtin_index(p: _MirPilot, instr) -> None:
    from mir.ir import Alias, Binary as MBinary, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, EnumTest, FnRef, GetField, GetTuple, GetVariantField, Invoke, MakeEnum, MakeStruct, MakeTuple, Unary as MUnary
    em = p.em
    recv = instr.args[0]
    recv_typ = p.locals[recv].typ
    is_arr = p._mem(recv_typ) and array_parts(recv_typ) is not None
    is_vec = _is_vec(recv_typ)
    if is_arr:
        elem_typ, count = array_parts(recv_typ)
        arr_ty = em.ll_type(recv_typ)
        ptr, length = p.addr(recv), str(count)
    elif _is_vec(recv_typ):
        elem_typ = vec_elem(recv_typ)
        arr_ty = None
        ptr, length = p._vec_of(recv)
    else:
        elem_typ = slice_elem(recv_typ)
        arr_ty = None
        ptr, length = p._slice_of(recv)
    if instr.kind == "lib_len":
        p._store(instr.dest, length)
        return
    idx_t = p.locals[instr.args[1]].typ
    idx = p._to_i64(p._load(instr.args[1]), idx_t)
    if instr.kind == "__iter_item":
        if is_arr:
            ptr_to = p.let(f"getelementptr inbounds {arr_ty}, ptr {p.addr(recv)}, i64 0, i64 {idx}", "gep")
        else:
            ptr_to = p.let(f"getelementptr inbounds {em.ll_type(elem_typ)}, ptr {ptr}, i64 {idx}", "gep")
        p._receive_ptr(instr.dest, ptr_to, elem_typ)
        return
    meta = dict(instr.meta)
    internal = bool(meta.get("internal"))
    if internal:
        bad = p.let(f"icmp uge i64 {idx}, {length}", "oob")
        p.guard(bad, "index out of bounds", p.em.fn)
    else:
        site = meta["check_site"]
        node = p.nodes.get(site)
        if not isinstance(node, Index):
            raise _PilotUnsupported("bounds check_site is not an Index node")
        check, reason, certificate = p._bounds(site)
        if check:
            bad = p.let(f"icmp uge i64 {idx}, {length}", "oob")
            p.guard(bad, "index out of bounds", node)
        extra = {"in_clear_plan": 0} if em.profile != "debug" and check else None
        em.record_bounds_decision(node, "removed" if not check else "kept", reason,
                                  extra=extra, mir_certificate=certificate)
    alias_place = bool(meta.get("alias")) and instr.kind == "__getitem"
    if is_arr:
        if instr.kind == "__setitem":
            p._memcpy(p.addr(instr.dest), p.addr(recv), recv_typ)
            base = p.addr(instr.dest)
        else:
            base = p.addr(recv)
        ptr_to = p.let(f"getelementptr inbounds {arr_ty}, ptr {base}, i64 0, i64 {idx}", "gep")
        if instr.kind == "__getitem":
            if alias_place:
                p.line(f"store ptr {ptr_to}, ptr {p.slot[instr.dest]}, align 8")
            else:
                p._receive_ptr(instr.dest, ptr_to, elem_typ)
        else:
            p._store_at(instr.args[2], ptr_to, elem_typ)
        return
    ptr_to = p.let(f"getelementptr inbounds {em.ll_type(elem_typ)}, ptr {ptr}, i64 {idx}", "gep")
    if instr.kind == "__getitem":
        if alias_place:
            p.line(f"store ptr {ptr_to}, ptr {p.slot[instr.dest]}, align 8")
        elif not is_vec:
            loaded = p.let(f"load {em.ll_type(elem_typ)}, ptr {ptr_to}, align {em.align_of(elem_typ)}")
            p._store(instr.dest, loaded)
        else:
            dest_ptr = p.addr(instr.dest)
            _elem_copy_ptr(p, dest_ptr, ptr_to, elem_typ)
            if em.owns(elem_typ):
                _elem_clone_at(p, dest_ptr, elem_typ)
    else:
        value_lid = instr.args[2]
        value = p._raw_load(value_lid, elem_typ)
        if is_vec and em.owns(elem_typ):
            _elem_drop_at(p, ptr_to, elem_typ)
        p.line(f"store {em.ll_type(elem_typ)} {value}, ptr {ptr_to}, align {em.align_of(elem_typ)}")
        if is_vec and em.owns(elem_typ) and 2 in instr.moved:
            p._zero_local(value_lid, elem_typ)
        if instr.dest is not None:
            if instr.result_typ != recv_typ:
                raise _PilotUnsupported("__setitem result outside pilot")
            vt = em.ll_type(recv_typ)
            hdr = p.let(f"load {vt}, ptr {p.addr(recv)}, align 8", "vhdr")
            p.line(f"store {vt} {hdr}, ptr {p.addr(instr.dest)}, align 8")
    return


def _emit_clone_value(p: _MirPilot, instr) -> None:
    em = p.em
    recv = instr.args[0]
    typ = p.locals[recv].typ
    src, dst = p.addr(recv), p.addr(instr.dest)
    if p._mem(typ):
        p._memcpy(dst, src, typ)
    else:
        ll, align = em.ll_type(typ), em.align_of(typ)
        value = p.let(f"load {ll}, ptr {src}, align {align}", "vcl")
        p.line(f"store {ll} {value}, ptr {dst}, align {align}")
    if em.owns(typ):
        fn = _elem_glue(p, typ, True)
        if fn != "null":
            p.line(f"call void {fn}(ptr {dst})")


def _emit_builtin_text(p: _MirPilot, instr) -> None:
    em = p.em
    kind = instr.kind

    def handle(lid: int) -> str:
        typ = p.locals[lid].typ
        if typ not in ("Str", "String"):
            raise _PilotUnsupported(f"{kind} text operand {typ}")
        return p._load(lid)

    def integer(lid: int) -> str:
        loc = p.locals[lid]
        if not _is_int(loc.typ):
            raise _PilotUnsupported(f"{kind} integer operand {loc.typ}")
        return p._to_i64(p._load(lid), loc.typ)

    if kind == "lib_new":
        value = p.let("call i64 @text_make(ptr null, i64 0)", "tnew")
        p._store(instr.dest, value)
        return
    if kind in ("lib_from_str", "lib_str_clone"):
        value = p.let(f"call i64 @text_copy(i64 {handle(instr.args[0])})", "tcopy")
        p._store(instr.dest, value)
        return
    if kind == "lib_as_str":
        value = handle(instr.args[0])
        if instr.result_typ == "String":
            value = p.let(f"call i64 @text_copy(i64 {value})", "tcopy")
        p._store(instr.dest, value)
        return
    if kind == "lib_as_bytes":
        recv_h = handle(instr.args[0])
        tp = p.let(f"inttoptr i64 {recv_h} to ptr", "tbp")
        length = p.let(f"load i64, ptr {tp}, align 8", "tblen")
        pp = p.let(f"getelementptr inbounds i8, ptr {tp}, i64 16", "tbp2")
        bp = p.let(f"load ptr, ptr {pp}, align 8", "tbptr")
        p._store_slice(instr.dest, bp, length)
        return
    if kind == "lib_push_str":
        recv_h = handle(instr.args[0])
        part_h = handle(instr.args[1])
        p.line(f"call void @text_push(i64 {recv_h}, i64 {part_h})")
        return
    if kind in ("lib_push_i64", "lib_push_u64"):
        recv_h = handle(instr.args[0])
        arg = integer(instr.args[1])
        fn = "text_i64" if kind == "lib_push_i64" else "text_u64"
        p.let(f"call i64 @{fn}(i64 {arg}, i64 {recv_h})", "tpush")
        return
    if kind == "lib_push_byte":
        recv_h = handle(instr.args[0])
        loc = p.locals[instr.args[1]]
        val = p._load(instr.args[1])
        ll = em.ll_type(loc.typ)
        if ll != "i8":
            if ll == "i1":
                val = p.let(f"zext i1 {val} to i8", "tbyte")
            elif int_bits(loc.typ) <= 8:
                val = p.let(f"trunc {ll} {val} to i8", "tbyte")
            else:
                val = p.let(f"trunc {ll} {val} to i8", "tbyte")
        p.line(f"call void @text_push_byte(i64 {recv_h}, i8 {val})")
        return
    if kind == "lib_push_word":
        recv_h = handle(instr.args[0])
        arg = integer(instr.args[1])
        p.line(f"call void @text_push_word(i64 {recv_h}, i64 {arg})")
        return
    if kind == "lib_word_at":
        recv_h = handle(instr.args[0])
        idx = integer(instr.args[1])
        val = p.let(f"call i64 @text_word_at(i64 {recv_h}, i64 {idx})", "tword")
        p._store(instr.dest, val)
        return
    if kind in ("lib_str_contains", "lib_str_starts_with", "lib_str_ends_with"):
        recv_h = handle(instr.args[0])
        part_h = handle(instr.args[1])
        fn = {"lib_str_contains": "text_contains", "lib_str_starts_with": "text_starts_with",
              "lib_str_ends_with": "text_ends_with"}[kind]
        r = p.let(f"call i32 @{fn}(i64 {recv_h}, i64 {part_h})", "tres")
        p._store(instr.dest, p.let(f"icmp ne i32 {r}, 0", "tbool"))
        return
    if kind == "lib_cmp":
        a, b = handle(instr.args[0]), handle(instr.args[1])
        r = p.let(f"call i32 @text_cmp(i64 {a}, i64 {b})", "tcmp")
        p._store(instr.dest, r)
        return
    if kind == "lib_eq":
        a, b = handle(instr.args[0]), handle(instr.args[1])
        r = p.let(f"call i32 @text_cmp(i64 {a}, i64 {b})", "tcmp")
        p._store(instr.dest, p.let(f"icmp eq i32 {r}, 0", "teq"))
        return
    if kind in ("lib_trim", "lib_cut"):
        recv_h = handle(instr.args[0])
        slot = p.text_scratch.get(id(instr))
        if slot is None:
            raise _PilotUnsupported(f"{kind} scratch slot")
        if kind == "lib_trim":
            part = p.let(f"call i64 @text_trim(i64 {recv_h}, ptr {slot})", "ttrim")
        else:
            lo, hi = integer(instr.args[1]), integer(instr.args[2])
            part = p.let(f"call i64 @text_cut(i64 {recv_h}, i64 {lo}, i64 {hi}, ptr {slot})", "tcut")
            p.guard(p.let(f"icmp eq i64 {part}, 0", "tcutbad"),
                    "text slice out of range or inside a character", p.em.fn)
        if instr.result_typ == "String":
            part = p.let(f"call i64 @text_copy(i64 {part})", "tcopy")
        p._store(instr.dest, part)
        return
    if kind == "lib_split":
        recv_h = handle(instr.args[0])
        sep_h = handle(instr.args[1])
        tp = p.let(f"inttoptr i64 {sep_h} to ptr", "tsep")
        slen = p.let(f"load i64, ptr {tp}, align 8", "tseplen")
        p.guard(p.let(f"icmp eq i64 {slen}, 0", "tsepempty"),
                "split() needs a separator that is not empty", p.em.fn)
        p._zero_local(instr.dest, instr.result_typ)
        p.line(f"call void @text_split(i64 {recv_h}, i64 {sep_h}, ptr {p.addr(instr.dest)})")
        return
    if kind in ("lib_text_i64", "lib_text_u64"):
        arg = integer(instr.args[0])
        fn = "text_i64" if kind == "lib_text_i64" else "text_u64"
        value = p.let(f"call i64 @{fn}(i64 {arg}, i64 0)", "tnum")
        p._store(instr.dest, value)
        return
    if kind in ("lib_print_str", "lib_println_str", "lib_eprintln"):
        h = handle(instr.args[0])
        fn = {"lib_print_str": "kaelort_print_str", "lib_println_str": "kaelort_println_str",
              "lib_eprintln": "eprintln"}[kind]
        p.line(f"call void @{fn}(i64 {h})")
        return
    raise _PilotUnsupported(f"builtin {kind}")


def _emit_builtin(p: _MirPilot, instr) -> None:
    if instr.kind in ("__clone", "vec_clone", "deep_clone"):
        recv = instr.args[0] if instr.has_receiver and instr.args else None
        if recv is not None and _is_vec(p.locals[recv].typ):
            _emit_builtin_vec(p, instr)
        else:
            _emit_clone_value(p, instr)
        return
    if instr.kind == "lib_sort_by":
        _emit_builtin_sort_by(p, instr)
        return
    if instr.kind in TEXT_PILOT_KINDS:
        _emit_builtin_text(p, instr)
        return
    if instr.kind == "vec_sort":
        recv = instr.args[0] if instr.has_receiver and instr.args else None
        if recv is not None and _is_vec(p.locals[recv].typ):
            _emit_builtin_vec(p, instr)
        else:
            _emit_builtin_sort_fill(p, instr)
    elif instr.kind in VEC_OWNED_KINDS:
        _emit_builtin_vec(p, instr)
    elif instr.kind in ("slice_fill", "slice_swap", "slice_copy_from_slice"):
        _emit_builtin_sort_fill(p, instr)
    elif instr.kind in ("slice_first", "slice_last", "slice_view"):
        _emit_builtin_slice_read(p, instr)
    elif instr.kind == "array_of":
        _emit_builtin_array(p, instr)
    else:
        _emit_builtin_index(p, instr)



def _emit_instr(p: _MirPilot, instr) -> None:
    from mir.ir import Alias, Binary as MBinary, Builtin, Call as MCall, Cast as MCast, Compare as MCompare, Const, Copy, Drop, EnumTest, FnRef, Forget, GetField, GetTuple, GetVariantField, Intrinsic, Invoke, MakeEnum, MakeStruct, MakeTuple, Move, ReleaseVariant, TextConvert, TextEqual, TextLength, Unary as MUnary

    if isinstance(instr, (MakeEnum, EnumTest, GetVariantField, ReleaseVariant, MakeStruct, GetField, MakeTuple, GetTuple)):
        _emit_aggregates(p, instr)
    elif isinstance(instr, (FnRef, Invoke, MCall)):
        _emit_calls(p, instr)
    elif isinstance(instr, (TextConvert, TextEqual, TextLength)):
        _emit_text(p, instr)
    elif isinstance(instr, (Const, Alias, Copy, Move, Drop, Forget, MBinary, MUnary, MCompare, MCast, Intrinsic)):
        _emit_values(p, instr)
    elif isinstance(instr, Builtin):
        _emit_builtin(p, instr)
    else:
        raise _PilotUnsupported(f"instruction {type(instr).__name__}")



def _emit_term(p: _MirPilot, term) -> None:
    from mir.ir import Branch, Jump, Return, Trap, TrapText, Unreachable

    if isinstance(term, Jump):
        p.line(f"br label %{p.labels[term.target]}")
    elif isinstance(term, Branch):
        cond = p._load(term.condition)
        p.line(f"br i1 {cond}, label %{p.labels[term.then_target]}, label %{p.labels[term.else_target]}")
    elif isinstance(term, Return):
        p.inout_writebacks()
        if p.fn.return_type is None:
            if term.value is not None:
                raise _PilotUnsupported("void return with value")
            p.line("ret void")
        elif p._mem(p.fn.return_type):
            p._memcpy("%result", p.addr(term.value), p.fn.return_type)
            p.line("ret void")
        else:
            value = p._value_of(term.value)
            p.line(f"ret {p.em.ll_type(p.fn.return_type)} {value}")
    elif isinstance(term, Trap):
        node = p.node_for(term.site)
        p._cur_node = node
        if p.em.config.debug_traps:
            place = p.em.place_of(node)
            where = p.em._cstr_const(term.reason or "trap", "tr")
            p.line(f"call void @stop_at(ptr {where}, {place})")
        p.line("call void @llvm.trap()")
        p.line("unreachable")
    elif isinstance(term, TrapText):
        node = p.node_for(term.site)
        p._cur_node = node
        p.line(f"call void @kaelort_panic(i64 {p._load(term.value)}, {p.em.place_of(node)})")
        p.line("unreachable")
    elif isinstance(term, Unreachable):
        p.line("unreachable")
    else:
        raise _PilotUnsupported(f"terminator {type(term).__name__}")

