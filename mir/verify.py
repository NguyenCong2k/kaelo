"""Structural, type and ownership verification for Kaelo MIR programs.

Besides block, local, type and call invariants, the verifier enforces that immutable locals and
immutable parameters are written at most once (mutable merge/loop/inout locals carry the mutable
flag), checks aggregate constructors/extractors against the program's struct/enum definitions,
validates Intrinsic and text operations, checks Trap reasons, and matches inout copy-out pairs with
the callee's mutable parameters.  Definite-assignment analysis treats Move, Drop, Forget and
ReleaseVariant as consuming the local so reads after ownership transfer are rejected.
"""
from __future__ import annotations

from core.layout import FLOAT_TYPES, INT_TYPES, float_fits
from core.ops import mir_required_moved, mir_spec
from sema.common import int_range

from mir.aggregates import TypeTable
from mir.bounds_proof import validate_evidence
from mir.builtins import SUPPORTED_KINDS as BUILTIN_KINDS, validate_builtin
from mir.ir import (
    Alias, Binary, Block, Branch, Builtin, Call, Cast, Compare, Const, Copy, Drop, EnumTest, Forget, GetField, FnRef, Invoke,
    GetTuple, GetVariantField, Intrinsic, Jump, Local, MakeEnum, MakeStruct, MakeTuple, MirFunction,
    MirProgram, MirVerifyError, Move, ReleaseVariant, Return, SCALAR_TYPES, TEXT_TYPES, TextConvert,
    TextEqual, TextLength, Trap, TrapText, Unary, Unreachable,
)
from mir.scalars import COMPARE_OPS, FLOAT_BINARY_OPS, INT_BINARY_OPS, UNARY_OPS, method_result

NUMERIC_TYPES = INT_TYPES | FLOAT_TYPES


def _fail(fn: MirFunction, message: str) -> None:
    raise MirVerifyError(f"{fn.name}: {message}")


def _is_supported(t: str | None, types: TypeTable) -> bool:
    return t is not None and types.is_supported(t)


class _Verify:
    """Mutable checks state shared by the per-instruction handlers of `verify_function`."""

    def __init__(self, fn, types, locals_by_id, evidence, program_functions):
        self.fn, self.types, self.locals, self.evidence, self.functions = fn, types, locals_by_id, evidence, program_functions
        self.defined = set(fn.params)
        self.writes = {}

    def local(self, lid, where):
        loc = self.locals.get(lid)
        if loc is None:
            _fail(self.fn, f"{where} uses undeclared local {lid}")
        return loc


def _verify_header(fn, types):
    if not fn.name:
        raise MirVerifyError("empty function name")
    if fn.return_type is not None and not _is_supported(fn.return_type, types):
        _fail(fn, f"unsupported return type {fn.return_type!r}")
    locals_by_id: dict[int, Local] = {}
    if not fn.name:
        raise MirVerifyError("empty function name")
    if fn.return_type is not None and not _is_supported(fn.return_type, types):
        _fail(fn, f"unsupported return type {fn.return_type!r}")
    locals_by_id: dict[int, Local] = {}
    for loc in fn.locals:
        if loc.id in locals_by_id:
            _fail(fn, f"duplicate local id {loc.id}")
        if not _is_supported(loc.typ, types):
            _fail(fn, f"local {loc.id} has unsupported type {loc.typ!r}")
        if loc.kind not in ("param", "let", "temp"):
            _fail(fn, f"local {loc.id} has unknown kind {loc.kind!r}")
        if loc.owned and not types.is_owned(loc.typ):
            _fail(fn, f"local {loc.id} is marked owned but type {loc.typ!r} is not owned")
        locals_by_id[loc.id] = loc
    if len(set(fn.params)) != len(fn.params):
        _fail(fn, "duplicate parameter local")
    param_set = set(fn.params)
    for pid in fn.params:
        loc = locals_by_id.get(pid)
        if loc is None:
            _fail(fn, f"parameter local {pid} is not declared")
        if loc.kind != "param":
            _fail(fn, f"parameter local {pid} must have kind 'param'")
    for loc in fn.locals:
        if loc.kind == "param" and loc.id not in param_set:
            _fail(fn, f"local {loc.id} has kind 'param' but is not listed in params")
    if fn.param_modes:
        if len(fn.param_modes) != len(fn.params):
            _fail(fn, f"param_modes has {len(fn.param_modes)} entries for {len(fn.params)} parameters")
        for index, (pid, mode) in enumerate(zip(fn.params, fn.param_modes)):
            if mode not in ("", "read", "inout"):
                _fail(fn, f"parameter {index} has unknown mode {mode!r}")
            loc = locals_by_id.get(pid)
            if loc is None:
                continue
            if mode == "inout" and not loc.mutable:
                _fail(fn, f"inout parameter {index} must be mutable")
            if mode != "inout" and loc.mutable:
                _fail(fn, f"parameter {index} of mode {mode!r} must not be mutable")
    return locals_by_id


def _verify_evidence(fn):
    evidence: dict[int, dict[str, object]] = {}
    if not isinstance(fn.check_evidence, tuple):
        _fail(fn, "check_evidence must be a tuple")
    for item in fn.check_evidence:
        if not (isinstance(item, tuple) and len(item) == 2 and type(item[0]) is int
                and item[0] >= 0 and isinstance(item[1], tuple)):
            _fail(fn, f"malformed check_evidence entry {item!r}")
        node_id, pairs = item
        if node_id in evidence:
            _fail(fn, f"duplicate check_evidence for node {node_id}")
        facts: dict[str, object] = {}
        for pair in pairs:
            if not (isinstance(pair, tuple) and len(pair) == 2 and isinstance(pair[0], str)
                    and (pair[1] is None or isinstance(pair[1], (str, int, bool, float)))):
                _fail(fn, f"malformed check_evidence fact {pair!r}")
            if pair[0] in facts:
                _fail(fn, f"duplicate check_evidence fact {pair[0]!r} for node {node_id}")
            facts[pair[0]] = pair[1]
        evidence[node_id] = facts
    return evidence


def _verify_blocks(fn):
    if not fn.blocks:
        _fail(fn, "function has no blocks")
    blocks: dict[str, Block] = {}
    if not fn.blocks:
        _fail(fn, "function has no blocks")
    blocks: dict[str, Block] = {}
    for block in fn.blocks:
        if not block.label:
            _fail(fn, "empty block label")
        if block.label in blocks:
            _fail(fn, f"duplicate block label {block.label!r}")
        blocks[block.label] = block
    if fn.entry not in blocks:
        _fail(fn, f"entry block {fn.entry!r} does not exist")
    return blocks


def verify_function(fn: MirFunction, program_functions: dict[str, MirFunction] | None = None,
                    types: TypeTable | None = None) -> None:
    types = types or TypeTable()
    locals_by_id = _verify_header(fn, types)
    evidence = _verify_evidence(fn)
    blocks = _verify_blocks(fn)
    ctx = _Verify(fn, types, locals_by_id, evidence, program_functions)
    for block in fn.blocks:
        for instr in block.instructions:
            handler = _HANDLERS.get(type(instr))
            if handler is None:
                _fail(fn, f"unknown instruction {type(instr).__name__}")
            handler(ctx, block, instr)
        _verify_terminator(ctx, block, blocks)
    _verify_definitions(ctx)
    _verify_definite_assignment(fn, blocks, ctx)


def _verify_terminator(ctx, block, blocks):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    targets = set(blocks)
    term = block.terminator
    if isinstance(term, Jump):
        if term.target not in targets:
            _fail(fn, f"block {block.label} jumps to missing block {term.target!r}")
    elif isinstance(term, Branch):
        cond = local(term.condition, f"block {block.label} Branch condition")
        if cond.typ != "bool":
            _fail(fn, f"Branch condition local {term.condition} has type {cond.typ}, expected bool")
        for target in (term.then_target, term.else_target):
            if target not in targets:
                _fail(fn, f"block {block.label} branches to missing block {target!r}")
    elif isinstance(term, Return):
        if fn.return_type is None:
            if term.value is not None:
                _fail(fn, f"void function returns local {term.value}")
        else:
            if term.value is None:
                _fail(fn, f"function returning {fn.return_type} returns no value")
            got = local(term.value, f"block {block.label} Return")
            if got.typ != fn.return_type:
                _fail(fn, f"Return local {term.value} has type {got.typ}, expected {fn.return_type}")
    elif isinstance(term, Unreachable):
        pass
    elif isinstance(term, Trap):
        if not isinstance(term.reason, str) or not term.reason:
            _fail(fn, f"block {block.label} has an empty Trap reason")
    elif isinstance(term, TrapText):
        got = local(term.value, f"block {block.label} TrapText")
        if got.typ not in TEXT_TYPES:
            _fail(fn, f"block {block.label} TrapText local has type {got.typ}, expected text")
    else:
        _fail(fn, f"block {block.label} has unknown terminator {type(term).__name__}")


def _verify_definitions(ctx):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    try:
        validate_evidence(fn, evidence)
    except ValueError as wrong:
        _fail(fn, str(wrong))

    missing_defs = [loc.id for loc in fn.locals if loc.id not in defined]
    if missing_defs:
        _fail(fn, f"locals are never defined: {sorted(missing_defs)}")
    for loc in fn.locals:
        count = writes.get(loc.id, 0)
        if loc.kind == "param":
            if count and not loc.mutable:
                _fail(fn, f"immutable parameter local {loc.id} is assigned")
        elif not loc.mutable and count > 1:
            _fail(fn, f"immutable local {loc.id} is assigned {count} times")


def _reads_of(instr):
    if isinstance(instr, Const):
        return ()
    if isinstance(instr, (Copy, Alias, Move)):
        return (instr.source,)
    if isinstance(instr, Binary):
        return (instr.left, instr.right)
    if isinstance(instr, Unary):
        return (instr.operand,)
    if isinstance(instr, Compare):
        return (instr.left, instr.right)
    if isinstance(instr, Cast):
        return (instr.source,)
    if isinstance(instr, (Call, Intrinsic)):
        return instr.args
    if isinstance(instr, Builtin):
        return instr.args
    if isinstance(instr, Invoke):
        return (instr.func,) + instr.args
    if isinstance(instr, (MakeStruct, MakeEnum)):
        return instr.fields
    if isinstance(instr, MakeTuple):
        return instr.items
    if isinstance(instr, (GetField, GetTuple, EnumTest, GetVariantField)):
        return (instr.obj,)
    if isinstance(instr, ReleaseVariant):
        return (instr.local,)
    if isinstance(instr, TextLength):
        return (instr.source,)
    if isinstance(instr, TextEqual):
        return (instr.left, instr.right)
    if isinstance(instr, TextConvert):
        return (instr.source,)
    return ()


def _writes_of(instr):
    out = ()
    if isinstance(instr, Call):
        if instr.dest is not None:
            out = (instr.dest,)
        return out + tuple(dest for _, dest in instr.inout)
    if isinstance(instr, (Drop, Forget, ReleaseVariant)):
        return ()
    if isinstance(instr, Builtin):
        return () if instr.dest is None else (instr.dest,)
    if isinstance(instr, Invoke):
        return () if instr.dest is None else (instr.dest,)
    return (instr.dest,)


def _kills_of(ctx, instr):
    types, locals_by_id, program_functions = ctx.types, ctx.locals, ctx.functions
    if isinstance(instr, (Drop, Forget, ReleaseVariant)):
        return (instr.local,)
    if isinstance(instr, Move):
        return (instr.source,)
    if isinstance(instr, Builtin):
        return tuple(instr.args[i] for i in instr.moved)
    if isinstance(instr, Invoke):
        return tuple(aid for aid in instr.args if types.is_owned(locals_by_id[aid].typ))
    if isinstance(instr, Call) and program_functions is not None:
        callee = program_functions.get(instr.callee)
        if callee is None:
            return ()
        callee_locals = callee.local_map()
        if len(callee.param_modes) == len(callee.params):
            modes = callee.param_modes
        else:
            modes = tuple("inout" if callee_locals[pid].mutable else "" for pid in callee.params)
        killed = []
        for i, (aid, pid) in enumerate(zip(instr.args, callee.params)):
            if i < len(modes) and modes[i] == "" and types.is_owned(callee_locals[pid].typ):
                killed.append(aid)
        return tuple(killed)
    if isinstance(instr, (MakeStruct, MakeEnum)):
        if isinstance(instr, MakeStruct):
            if instr.typ not in types.structs:
                return ()
            field_types = types.field_types(instr.typ)
        else:
            if instr.typ not in types.enums or not (0 <= instr.variant < len(types.enum_variants(instr.typ))):
                return ()
            field_types = types.enum_variants(instr.typ)[instr.variant][1]
        return tuple(aid for aid, ft in zip(instr.fields, field_types) if types.is_owned(ft))
    if isinstance(instr, MakeTuple):
        parts = types.tuple_types(instr.typ) or ()
        return tuple(aid for aid, et in zip(instr.items, parts) if types.is_owned(et))
    return ()


def _verify_definite_assignment(fn, blocks, ctx):
    types, locals_by_id, program_functions = ctx.types, ctx.locals, ctx.functions
    # Definite assignment on reachable blocks: every read must be defined on every path.
    successors: dict[str, tuple[str, ...]] = {}
    predecessors: dict[str, list[str]] = {label: [] for label in blocks}
    for block in fn.blocks:
        term = block.terminator
        if isinstance(term, Jump):
            succ = (term.target,)
        elif isinstance(term, Branch):
            succ = (term.then_target, term.else_target)
        elif isinstance(term, Return):
            succ = ()
        else:
            succ = ()
        successors[block.label] = succ
        for target in succ:
            predecessors[target].append(block.label)
    reachable: set[str] = set()
    queue = [fn.entry]
    while queue:
        label = queue.pop()
        if label in reachable:
            continue
        reachable.add(label)
        queue.extend(successors[label])

    all_locals = set(locals_by_id)
    inputs: dict[str, set[int]] = {label: set(all_locals) for label in reachable}
    outputs: dict[str, set[int]] = {}
    changed = True
    while changed:
        changed = False
        for label in fn.blocks:
            if label.label not in reachable:
                continue
            if label.label == fn.entry:
                new_in = set(fn.params)
            else:
                preds = [p for p in predecessors[label.label] if p in reachable]
                new_in = set.intersection(*(outputs.get(p, set(all_locals)) for p in preds)) if preds else set()
            cur = set(new_in)
            for instr in label.instructions:
                for lid in _writes_of(instr):
                    cur.add(lid)
            if inputs[label.label] != new_in:
                inputs[label.label] = new_in
                changed = True
            if outputs.get(label.label) != cur:
                outputs[label.label] = cur
                changed = True

    for block in fn.blocks:
        if block.label not in reachable:
            continue
        cur = set(inputs[block.label])
        for instr in block.instructions:
            for lid in _reads_of(instr):
                if lid not in cur:
                    _fail(fn, f"block {block.label} reads possibly uninitialized local {lid}")
            for lid in _writes_of(instr):
                cur.add(lid)
            for lid in _kills_of(ctx, instr):
                cur.discard(lid)
        term = block.terminator
        if isinstance(term, Branch) and term.condition not in cur:
            _fail(fn, f"block {block.label} branches on possibly uninitialized local {term.condition}")
        if isinstance(term, Return) and term.value is not None and term.value not in cur:
            _fail(fn, f"block {block.label} returns possibly uninitialized local {term.value}")
        if isinstance(term, TrapText) and term.value not in cur:
            _fail(fn, f"block {block.label} traps on possibly uninitialized text local {term.value}")


def _check_const(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} Const")
    if dest.typ != instr.typ:
        _fail(fn, f"Const dest {instr.dest} has type {dest.typ}, expected {instr.typ}")
    if not _is_supported(instr.typ, types):
        _fail(fn, f"Const has unsupported type {instr.typ!r}")
    if instr.typ in TEXT_TYPES:
        if type(instr.value) is not str:
            _fail(fn, f"Const for {instr.typ} has non-text value {instr.value!r}")
    elif instr.typ == "bool":
        if type(instr.value) is not bool:
            _fail(fn, f"Const for bool has value {instr.value!r}")
    elif instr.typ in FLOAT_TYPES:
        if type(instr.value) is not float:
            _fail(fn, f"Const for {instr.typ} has non-float value {instr.value!r}")
        if not float_fits(instr.value, instr.typ):
            _fail(fn, f"Const value {instr.value} does not fit {instr.typ}")
    elif type(instr.value) is not int:
        _fail(fn, f"Const for {instr.typ} has non-integer value {instr.value!r}")
    else:
        lo, hi = int_range(instr.typ)
        if not lo <= instr.value <= hi:
            _fail(fn, f"Const value {instr.value} is outside {instr.typ}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_copy_alias(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} {type(instr).__name__} dest")
    src = local(instr.source, f"block {block.label} {type(instr).__name__} source")
    if dest.typ != src.typ:
        _fail(fn, f"{type(instr).__name__} {instr.dest} <- {instr.source} mismatches {dest.typ} vs {src.typ}")
    if isinstance(instr, Alias) and dest.owned:
        _fail(fn, f"Alias dest {instr.dest} must not be an owned local (source {instr.source} keeps ownership)")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_binary(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} Binary dest")
    left = local(instr.left, f"block {block.label} Binary left")
    right = local(instr.right, f"block {block.label} Binary right")
    if instr.typ in FLOAT_TYPES:
        if instr.op not in FLOAT_BINARY_OPS:
            _fail(fn, f"unknown {instr.typ} Binary operator {instr.op!r}")
    elif instr.typ in INT_TYPES:
        if instr.op not in INT_BINARY_OPS:
            _fail(fn, f"unknown integer Binary operator {instr.op!r}")
    else:
        _fail(fn, f"Binary type {instr.typ!r} is not numeric")
    if dest.typ != instr.typ or left.typ != instr.typ or right.typ != instr.typ:
        _fail(fn, f"Binary operands/dest must all have type {instr.typ}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_unary(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} Unary dest")
    operand = local(instr.operand, f"block {block.label} Unary operand")
    if instr.op not in UNARY_OPS:
        _fail(fn, f"unknown Unary operator {instr.op!r}")
    if instr.op == "not":
        if instr.typ != "bool":
            _fail(fn, f"Unary operator 'not' requires bool, got {instr.typ!r}")
    elif instr.op == "-":
        if instr.typ not in NUMERIC_TYPES:
            _fail(fn, f"Unary operator '-' requires a numeric type, got {instr.typ!r}")
    elif instr.op == "~":
        if instr.typ not in INT_TYPES:
            _fail(fn, f"Unary operator '~' requires an integer type, got {instr.typ!r}")
    else:
        _fail(fn, f"Unary operator {instr.op!r} has no type rule")
    if dest.typ != instr.typ or operand.typ != instr.typ:
        _fail(fn, f"Unary operand/dest must have type {instr.typ}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_compare(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} Compare dest")
    left = local(instr.left, f"block {block.label} Compare left")
    right = local(instr.right, f"block {block.label} Compare right")
    if instr.op not in COMPARE_OPS:
        _fail(fn, f"unknown Compare operator {instr.op!r}")
    if instr.operand_typ not in SCALAR_TYPES:
        _fail(fn, f"Compare operand type {instr.operand_typ!r} is unsupported")
    if left.typ != instr.operand_typ or right.typ != instr.operand_typ:
        _fail(fn, f"Compare operands must have type {instr.operand_typ}")
    if dest.typ != "bool":
        _fail(fn, f"Compare dest {instr.dest} must have type bool, got {dest.typ}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_cast(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} Cast dest")
    src = local(instr.source, f"block {block.label} Cast source")
    if instr.from_typ not in NUMERIC_TYPES or instr.to_typ not in NUMERIC_TYPES:
        _fail(fn, f"Cast supports numeric types only, got {instr.from_typ!r} -> {instr.to_typ!r}")
    if instr.checked and not (instr.from_typ in INT_TYPES and instr.to_typ in INT_TYPES):
        _fail(fn, f"checked Cast {instr.from_typ!r} -> {instr.to_typ!r} must be between integer types")
    if src.typ != instr.from_typ or dest.typ != instr.to_typ:
        _fail(fn, f"Cast {instr.source} -> {instr.dest} has wrong endpoint types")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_call(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    if program_functions is None or instr.callee not in program_functions:
        _fail(fn, f"Call to unknown callee {instr.callee!r}")
    callee = program_functions[instr.callee]
    if len(instr.args) != len(callee.params):
        _fail(fn, f"Call to {instr.callee} passes {len(instr.args)} args, expects {len(callee.params)}")
    callee_locals = callee.local_map()
    missing = [pid for pid in callee.params if pid not in callee_locals]
    if missing:
        _fail(fn, f"Call to {instr.callee} names undeclared parameter locals {missing}")
    for i, (arg, pid) in enumerate(zip(instr.args, callee.params)):
        got = local(arg, f"block {block.label} Call arg {i}").typ
        want = callee_locals[pid].typ
        if got != want:
            _fail(fn, f"Call to {instr.callee} arg {i} has type {got}, expected {want}")
    if len(callee.param_modes) == len(callee.params):
        consumed = []
        for i, (arg, pid) in enumerate(zip(instr.args, callee.params)):
            if callee.param_modes[i] == "" and types.is_owned(callee_locals[pid].typ):
                argloc = local(arg, f"block {block.label} Call arg {i}")
                if not argloc.owned:
                    _fail(fn, f"Call to {instr.callee} arg {i} gives away an unowned local {arg}")
                consumed.append(arg)
        if len(set(consumed)) != len(consumed):
            _fail(fn, f"Call to {instr.callee} gives away the same local more than once")
    if instr.return_type != callee.return_type:
        _fail(fn, f"Call to {instr.callee} declares return {instr.return_type!r}, expected {callee.return_type!r}")
    if instr.return_type is None:
        if instr.dest is not None:
            _fail(fn, f"void Call to {instr.callee} must not have a destination")
    else:
        if instr.dest is None:
            _fail(fn, f"non-void Call to {instr.callee} needs a destination")
        dest = local(instr.dest, f"block {block.label} Call dest")
        if dest.typ != instr.return_type:
            _fail(fn, f"Call dest {instr.dest} has type {dest.typ}, expected {instr.return_type}")
        defined.add(instr.dest)
        writes[instr.dest] = writes.get(instr.dest, 0) + 1
    inout_params = {i for i, pid in enumerate(callee.params) if callee_locals[pid].mutable}
    seen_inout: dict[int, int] = {}
    for pair in instr.inout:
        if not (isinstance(pair, tuple) and len(pair) == 2 and all(type(x) is int for x in pair)):
            _fail(fn, f"Call to {instr.callee} has malformed inout pair {pair!r}")
        arg_index, target_id = pair
        if arg_index not in inout_params:
            _fail(fn, f"Call to {instr.callee} marks argument {arg_index} as inout, but it is not")
        if arg_index in seen_inout:
            _fail(fn, f"Call to {instr.callee} writes argument {arg_index} back twice")
        target = local(target_id, f"block {block.label} Call inout dest")
        want = callee_locals[callee.params[arg_index]].typ
        if target.typ != want:
            _fail(fn, f"Call to {instr.callee} inout argument {arg_index} writes {target.typ}, expected {want}")
        if not target.mutable:
            _fail(fn, f"Call to {instr.callee} inout target {target_id} is not mutable")
        seen_inout[arg_index] = target_id
        defined.add(target_id)
        writes[target_id] = writes.get(target_id, 0) + 1
    if set(seen_inout) != inout_params:
        missing = sorted(inout_params - set(seen_inout))
        _fail(fn, f"Call to {instr.callee} misses inout copies for arguments {missing}")


def _check_intrinsic(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} Intrinsic dest")
    if instr.operand_typ not in NUMERIC_TYPES:
        _fail(fn, f"Intrinsic operands must be numeric, got {instr.operand_typ!r}")
    if not _is_supported(instr.result_typ, types):
        _fail(fn, f"Intrinsic result type {instr.result_typ!r} is unsupported")
    for i, aid in enumerate(instr.args):
        if local(aid, f"block {block.label} Intrinsic arg {i}").typ != instr.operand_typ:
            _fail(fn, f"Intrinsic arg {i} must have type {instr.operand_typ}")
    expected = method_result(instr.name, instr.operand_typ, len(instr.args))
    if expected is None:
        _fail(fn, f"unknown Intrinsic {instr.name!r} for {instr.operand_typ}")
    if expected != instr.result_typ:
        _fail(fn, f"Intrinsic {instr.name!r} returns {expected}, not {instr.result_typ}")
    if dest.typ != instr.result_typ:
        _fail(fn, f"Intrinsic dest {instr.dest} has type {dest.typ}, expected {instr.result_typ}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_move(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} Move dest")
    src = local(instr.source, f"block {block.label} Move source")
    if dest.typ != src.typ:
        _fail(fn, f"Move {instr.dest} <- {instr.source} mismatches {dest.typ} vs {src.typ}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_drop(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    loc = local(instr.local, f"block {block.label} Drop")
    if not loc.owned or not types.is_owned(loc.typ):
        _fail(fn, f"Drop local {instr.local} is not an owned local")


def _check_forget(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    loc = local(instr.local, f"block {block.label} Forget")
    if not loc.owned:
        _fail(fn, f"Forget local {instr.local} is not an owned local")


def _check_make_struct(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} MakeStruct dest")
    if instr.typ not in types.structs:
        _fail(fn, f"MakeStruct for unknown struct {instr.typ!r}")
    if dest.typ != instr.typ:
        _fail(fn, f"MakeStruct dest has type {dest.typ}, expected {instr.typ}")
    fields = types.struct_fields(instr.typ)
    if not isinstance(instr.fields, tuple) or not all(type(a) is int for a in instr.fields):
        _fail(fn, f"MakeStruct {instr.typ} has malformed fields {instr.fields!r}")
    if len(instr.fields) != len(fields):
        _fail(fn, f"MakeStruct {instr.typ} takes {len(fields)} fields, got {len(instr.fields)}")
    for i, (aid, (_fname, ft)) in enumerate(zip(instr.fields, fields)):
        arg = local(aid, f"block {block.label} MakeStruct field {i}")
        if arg.typ != ft:
            _fail(fn, f"MakeStruct {instr.typ} field {i} has type {arg.typ}, expected {ft}")
        if types.is_owned(ft) and not arg.owned:
            _fail(fn, f"MakeStruct {instr.typ} field {i} moves an unowned local {aid}")
    owned_fields = [aid for aid, (_fname, ft) in zip(instr.fields, fields) if types.is_owned(ft)]
    if len(set(owned_fields)) != len(owned_fields):
        _fail(fn, f"MakeStruct {instr.typ} moves the same owned local more than once")
    if types.is_owned(instr.typ) and not dest.owned:
        _fail(fn, f"MakeStruct {instr.typ} must store its owned result in an owned local")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_make_enum(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} MakeEnum dest")
    if instr.typ not in types.enums:
        _fail(fn, f"MakeEnum for unknown enum {instr.typ!r}")
    if dest.typ != instr.typ:
        _fail(fn, f"MakeEnum dest has type {dest.typ}, expected {instr.typ}")
    variants = types.enum_variants(instr.typ)
    if type(instr.variant) is not int or not 0 <= instr.variant < len(variants):
        _fail(fn, f"MakeEnum {instr.typ} has no variant index {instr.variant!r}")
    payload = variants[instr.variant][1]
    if not isinstance(instr.fields, tuple) or not all(type(a) is int for a in instr.fields):
        _fail(fn, f"MakeEnum {instr.typ} has malformed fields {instr.fields!r}")
    if len(instr.fields) != len(payload):
        _fail(fn, f"MakeEnum {instr.typ} variant {instr.variant} takes {len(payload)} fields, got {len(instr.fields)}")
    for i, (aid, ft) in enumerate(zip(instr.fields, payload)):
        arg = local(aid, f"block {block.label} MakeEnum field {i}")
        if arg.typ != ft:
            _fail(fn, f"MakeEnum field {i} has type {arg.typ}, expected {ft}")
        if types.is_owned(ft) and not arg.owned:
            _fail(fn, f"MakeEnum field {i} moves an unowned local {aid}")
    owned_fields = [aid for aid, ft in zip(instr.fields, payload) if types.is_owned(ft)]
    if len(set(owned_fields)) != len(owned_fields):
        _fail(fn, f"MakeEnum {instr.typ} moves the same owned local more than once")
    if types.is_owned(instr.typ) and not dest.owned:
        _fail(fn, f"MakeEnum {instr.typ} must store its owned result in an owned local")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_make_tuple(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} MakeTuple dest")
    parts = types.tuple_types(instr.typ)
    if parts is None:
        _fail(fn, f"MakeTuple type {instr.typ!r} is not a tuple")
    if dest.typ != instr.typ:
        _fail(fn, f"MakeTuple dest has type {dest.typ}, expected {instr.typ}")
    if not isinstance(instr.items, tuple) or not all(type(a) is int for a in instr.items):
        _fail(fn, f"MakeTuple {instr.typ} has malformed items {instr.items!r}")
    if len(instr.items) != len(parts):
        _fail(fn, f"MakeTuple {instr.typ} takes {len(parts)} items, got {len(instr.items)}")
    for i, (aid, et) in enumerate(zip(instr.items, parts)):
        arg = local(aid, f"block {block.label} MakeTuple item {i}")
        if arg.typ != et:
            _fail(fn, f"MakeTuple item {i} has type {arg.typ}, expected {et}")
        if types.is_owned(et) and not arg.owned:
            _fail(fn, f"MakeTuple item {i} moves an unowned local {aid}")
    owned_items = [aid for aid, et in zip(instr.items, parts) if types.is_owned(et)]
    if len(set(owned_items)) != len(owned_items):
        _fail(fn, f"MakeTuple {instr.typ} moves the same owned local more than once")
    if types.is_owned(instr.typ) and not dest.owned:
        _fail(fn, f"MakeTuple {instr.typ} must store its owned result in an owned local")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_get_field(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} GetField dest")
    src = local(instr.obj, f"block {block.label} GetField obj")
    if src.typ != instr.typ:
        _fail(fn, f"GetField obj has type {src.typ}, expected {instr.typ}")
    if instr.typ not in types.structs:
        _fail(fn, f"GetField on non-struct type {instr.typ!r}")
    fields = types.field_types(instr.typ)
    if type(instr.field) is not int or not 0 <= instr.field < len(fields):
        _fail(fn, f"GetField {instr.typ} has no field index {instr.field!r}")
    if dest.typ != fields[instr.field]:
        _fail(fn, f"GetField dest has type {dest.typ}, expected {fields[instr.field]}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_get_tuple(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} GetTuple dest")
    src = local(instr.obj, f"block {block.label} GetTuple obj")
    parts = types.tuple_types(src.typ)
    if parts is None:
        _fail(fn, f"GetTuple obj has non-tuple type {src.typ!r}")
    if type(instr.index) is not int or not 0 <= instr.index < len(parts):
        _fail(fn, f"GetTuple index {instr.index!r} is outside {src.typ}")
    if dest.typ != parts[instr.index]:
        _fail(fn, f"GetTuple dest has type {dest.typ}, expected {parts[instr.index]}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_enum_test(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} EnumTest dest")
    src = local(instr.obj, f"block {block.label} EnumTest obj")
    if src.typ != instr.typ:
        _fail(fn, f"EnumTest obj has type {src.typ}, expected {instr.typ}")
    if instr.typ not in types.enums:
        _fail(fn, f"EnumTest on non-enum type {instr.typ!r}")
    if type(instr.variant) is not int or not 0 <= instr.variant < len(types.enum_variants(instr.typ)):
        _fail(fn, f"EnumTest {instr.typ} has no variant index {instr.variant!r}")
    if dest.typ != "bool":
        _fail(fn, f"EnumTest dest has type {dest.typ}, expected bool")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_get_variant_field(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} GetVariantField dest")
    src = local(instr.obj, f"block {block.label} GetVariantField obj")
    if src.typ != instr.typ:
        _fail(fn, f"GetVariantField obj has type {src.typ}, expected {instr.typ}")
    if instr.typ not in types.enums:
        _fail(fn, f"GetVariantField on non-enum type {instr.typ!r}")
    variants = types.enum_variants(instr.typ)
    if type(instr.variant) is not int or not 0 <= instr.variant < len(variants):
        _fail(fn, f"GetVariantField {instr.typ} has no variant index {instr.variant!r}")
    payload = variants[instr.variant][1]
    if type(instr.field) is not int or not 0 <= instr.field < len(payload):
        _fail(fn, f"GetVariantField variant {instr.variant} has no payload field {instr.field!r}")
    if dest.typ != payload[instr.field]:
        _fail(fn, f"GetVariantField dest has type {dest.typ}, expected {payload[instr.field]}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_release_variant(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    loc = local(instr.local, f"block {block.label} ReleaseVariant")
    if loc.typ != instr.typ:
        _fail(fn, f"ReleaseVariant local has type {loc.typ}, expected {instr.typ}")
    if instr.typ not in types.enums:
        _fail(fn, f"ReleaseVariant on non-enum type {instr.typ!r}")
    if not loc.owned:
        _fail(fn, f"ReleaseVariant local {instr.local} is not owned")
    variants = types.enum_variants(instr.typ)
    if type(instr.variant) is not int or not 0 <= instr.variant < len(variants):
        _fail(fn, f"ReleaseVariant {instr.typ} has no variant index {instr.variant!r}")
    payload = variants[instr.variant][1]
    if (not isinstance(instr.keep, tuple) or not all(type(i) is int for i in instr.keep)
            or len(set(instr.keep)) != len(instr.keep)
            or any(not 0 <= i < len(payload) for i in instr.keep)):
        _fail(fn, f"ReleaseVariant keep {instr.keep!r} is not a set of payload indices")


def _check_text_length(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} TextLength dest")
    src = local(instr.source, f"block {block.label} TextLength source")
    if instr.operand_typ not in TEXT_TYPES or src.typ != instr.operand_typ:
        _fail(fn, f"TextLength source has type {src.typ}, expected text type {instr.operand_typ!r}")
    if dest.typ != "usize":
        _fail(fn, f"TextLength dest has type {dest.typ}, expected usize")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_text_equal(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} TextEqual dest")
    left = local(instr.left, f"block {block.label} TextEqual left")
    right = local(instr.right, f"block {block.label} TextEqual right")
    if left.typ not in TEXT_TYPES or right.typ not in TEXT_TYPES:
        _fail(fn, f"TextEqual operands must be text, got {left.typ} and {right.typ}")
    if dest.typ != "bool":
        _fail(fn, f"TextEqual dest has type {dest.typ}, expected bool")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_text_convert(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} TextConvert dest")
    src = local(instr.source, f"block {block.label} TextConvert source")
    if instr.from_typ not in TEXT_TYPES or instr.to_typ not in TEXT_TYPES:
        _fail(fn, f"TextConvert supports text types only, got {instr.from_typ!r} -> {instr.to_typ!r}")
    if src.typ != instr.from_typ or dest.typ != instr.to_typ:
        _fail(fn, f"TextConvert {instr.source} -> {instr.dest} has wrong endpoint types")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_fn_ref(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    dest = local(instr.dest, f"block {block.label} FnRef dest")
    if types.fn_ptr_sig(instr.typ) is None:
        _fail(fn, f"FnRef has non-function type {instr.typ!r}")
    if not types.is_supported(instr.typ):
        _fail(fn, f"FnRef has unsupported type {instr.typ!r}")
    if dest.typ != instr.typ:
        _fail(fn, f"FnRef dest has type {dest.typ}, expected {instr.typ}")
    if not isinstance(instr.callee, str) or not instr.callee:
        _fail(fn, "FnRef has an empty callee")
    if program_functions is not None:
        target = program_functions.get(instr.callee)
        if target is None:
            _fail(fn, f"FnRef names unknown function {instr.callee!r}")
        target_locals = target.local_map()
        target_params = tuple(target_locals[pid].typ for pid in target.params)
        target_ret = target.return_type if target.return_type is not None else "void"
        want_params, want_ret = types.fn_ptr_sig(instr.typ)
        if target_params != want_params or target_ret != want_ret:
            _fail(fn, f"FnRef type {instr.typ!r} does not match function {instr.callee!r}")
    defined.add(instr.dest)
    writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_invoke(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    func = local(instr.func, f"block {block.label} Invoke func")
    sig = types.fn_ptr_sig(func.typ)
    if sig is None:
        _fail(fn, f"Invoke func {instr.func} has non-function type {func.typ!r}")
    params, ret = sig
    if len(instr.args) != len(params):
        _fail(fn, f"Invoke passes {len(instr.args)} args, expected {len(params)}")
    ret_expected = None if ret == "void" else ret
    if instr.return_type != ret_expected:
        _fail(fn, f"Invoke declares return {instr.return_type!r}, expected {ret_expected!r}")
    for i, (aid, pt) in enumerate(zip(instr.args, params)):
        arg = local(aid, f"block {block.label} Invoke arg {i}")
        if arg.typ != pt:
            _fail(fn, f"Invoke arg {i} has type {arg.typ}, expected {pt}")
        if types.is_owned(pt) and not arg.owned:
            _fail(fn, f"Invoke arg {i} gives away an unowned local {aid}")
    owned_args = [aid for aid, pt in zip(instr.args, params) if types.is_owned(pt)]
    if len(set(owned_args)) != len(owned_args):
        _fail(fn, "Invoke gives away the same owned local more than once")
    if instr.return_type is None:
        if instr.dest is not None:
            _fail(fn, "void Invoke must not have a destination")
    else:
        if instr.dest is None:
            _fail(fn, "non-void Invoke needs a destination")
        dest = local(instr.dest, f"block {block.label} Invoke dest")
        if dest.typ != instr.return_type:
            _fail(fn, f"Invoke dest has type {dest.typ}, expected {instr.return_type}")
        defined.add(instr.dest)
        writes[instr.dest] = writes.get(instr.dest, 0) + 1


def _check_builtin(ctx, block, instr):
    fn, types, locals_by_id, defined, writes, evidence = (ctx.fn, ctx.types, ctx.locals, ctx.defined, ctx.writes, ctx.evidence)
    local = ctx.local
    program_functions = ctx.functions
    if instr.kind not in BUILTIN_KINDS:
        _fail(fn, f"unknown Builtin {instr.kind!r}")
    if not isinstance(instr.args, tuple) or not all(type(a) is int for a in instr.args):
        _fail(fn, f"Builtin {instr.kind} has malformed args {instr.args!r}")
    for i, aid in enumerate(instr.args):
        local(aid, f"block {block.label} Builtin {instr.kind} arg {i}")
    if instr.has_receiver and not instr.args:
        _fail(fn, f"Builtin {instr.kind} needs a receiver")
    if not isinstance(instr.meta, tuple) or not all(isinstance(p, tuple) and len(p) == 2 for p in instr.meta):
        _fail(fn, f"Builtin {instr.kind} has malformed metadata")
    for meta_key, meta_value in instr.meta:
        if meta_key == "check_site" and (type(meta_value) is not int or meta_value not in evidence):
            _fail(fn, f"Builtin {instr.kind} check_site {meta_value!r} has no per-function evidence")
    if instr.result_typ is None:
        if instr.dest is not None:
            _fail(fn, f"void Builtin {instr.kind} must not have a destination")
    else:
        if not _is_supported(instr.result_typ, types):
            _fail(fn, f"Builtin {instr.kind} has unsupported result type {instr.result_typ!r}")
        if instr.dest is None:
            _fail(fn, f"Builtin {instr.kind} needs a destination")
        dest = local(instr.dest, f"block {block.label} Builtin {instr.kind} dest")
        if dest.typ != instr.result_typ:
            _fail(fn, f"Builtin {instr.kind} dest has type {dest.typ}, expected {instr.result_typ}")
        defined.add(instr.dest)
        writes[instr.dest] = writes.get(instr.dest, 0) + 1
    if not isinstance(instr.moved, tuple) or not all(type(i) is int for i in instr.moved):
        _fail(fn, f"Builtin {instr.kind} has malformed moved indices {instr.moved!r}")
    if len(set(instr.moved)) != len(instr.moved):
        _fail(fn, f"Builtin {instr.kind} repeats a moved index")
    for i in instr.moved:
        if not 0 <= i < len(instr.args):
            _fail(fn, f"Builtin {instr.kind} moved index {i} is out of range")
        if instr.has_receiver and i == 0:
            _fail(fn, f"Builtin {instr.kind} cannot consume its receiver")
        argloc = local(instr.args[i], f"block {block.label} Builtin {instr.kind} moved arg {i}")
        if not argloc.owned or not types.is_owned(argloc.typ):
            _fail(fn, f"Builtin {instr.kind} moved arg {i} is not an owned local")
    sig_error = validate_builtin(
        instr.kind, types, instr.has_receiver,
        tuple(locals_by_id[aid].typ for aid in instr.args),
        instr.result_typ, dict(instr.meta),
        program_functions,
    )
    if sig_error is not None:
        _fail(fn, f"Builtin {instr.kind}: {sig_error}")
    spec = mir_spec(instr.kind)
    if spec is not None:
        roles = spec.mir_roles
        if roles == ("move*",):
            if instr.has_receiver:
                _fail(fn, f"Builtin {instr.kind} has variadic roles without a receiver")
        elif roles:
            if len(roles) != len(instr.args):
                _fail(fn, f"Builtin {instr.kind} declares {len(roles)} operand role(s), got {len(instr.args)}")
            if (roles[0] == "receiver") != instr.has_receiver:
                _fail(fn, f"Builtin {instr.kind} receiver does not match its operand roles")
        arg_owned = tuple(types.is_owned(locals_by_id[aid].typ) for aid in instr.args)
        required = set(mir_required_moved(instr.kind, arg_owned))
        actual = set(instr.moved)
        missing = sorted(required - actual)
        extra = sorted(actual - required)
        if missing:
            _fail(fn, f"Builtin {instr.kind} must move owned argument(s) {missing} in moved")
        if extra:
            _fail(fn, f"Builtin {instr.kind} marks unconsumed argument(s) {extra} as moved")


_HANDLERS = {
    Const: _check_const,
    Copy: _check_copy_alias,
    Alias: _check_copy_alias,
    Binary: _check_binary,
    Unary: _check_unary,
    Compare: _check_compare,
    Cast: _check_cast,
    Call: _check_call,
    Intrinsic: _check_intrinsic,
    Move: _check_move,
    Drop: _check_drop,
    Forget: _check_forget,
    MakeStruct: _check_make_struct,
    MakeEnum: _check_make_enum,
    MakeTuple: _check_make_tuple,
    GetField: _check_get_field,
    GetTuple: _check_get_tuple,
    EnumTest: _check_enum_test,
    GetVariantField: _check_get_variant_field,
    ReleaseVariant: _check_release_variant,
    TextLength: _check_text_length,
    TextEqual: _check_text_equal,
    TextConvert: _check_text_convert,
    FnRef: _check_fn_ref,
    Invoke: _check_invoke,
    Builtin: _check_builtin,
}


def verify_program(program: MirProgram) -> None:
    functions: dict[str, MirFunction] = {}
    for fn in program.functions:
        if fn.name in functions:
            raise MirVerifyError(f"duplicate MIR function {fn.name!r}")
        functions[fn.name] = fn
    struct_names = [s.name for s in program.structs]
    enum_names = [e.name for e in program.enums]
    if len(set(struct_names)) != len(struct_names):
        raise MirVerifyError("duplicate MIR struct definition")
    if len(set(enum_names)) != len(enum_names):
        raise MirVerifyError("duplicate MIR enum definition")
    if set(struct_names) & set(enum_names):
        raise MirVerifyError("type is defined as both struct and enum")
    types = program.type_table()
    for fn in program.functions:
        verify_function(fn, functions, types)