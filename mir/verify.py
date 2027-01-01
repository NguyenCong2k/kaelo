"""Structural and type verification for Kaelo MIR programs."""
from __future__ import annotations

from core.layout import FLOAT_TYPES, INT_TYPES, float_fits
from sema.common import int_range

from mir.ir import (
    Binary, Block, Branch, Call, Cast, Compare, Const, Copy, Jump, Local, MirFunction,
    MirProgram, MirVerifyError, Return, SCALAR_TYPES, Unary, Unreachable,
)
from mir.scalars import COMPARE_OPS, FLOAT_BINARY_OPS, INT_BINARY_OPS, UNARY_OPS

NUMERIC_TYPES = INT_TYPES | FLOAT_TYPES


def _fail(fn: MirFunction, message: str) -> None:
    raise MirVerifyError(f"{fn.name}: {message}")


def _is_supported(t: str | None) -> bool:
    return t in SCALAR_TYPES


def verify_function(fn: MirFunction, program_functions: dict[str, MirFunction] | None = None) -> None:
    if not fn.name:
        raise MirVerifyError("empty function name")
    if fn.return_type is not None and not _is_supported(fn.return_type):
        _fail(fn, f"unsupported return type {fn.return_type!r}")
    locals_by_id: dict[int, Local] = {}
    for loc in fn.locals:
        if loc.id in locals_by_id:
            _fail(fn, f"duplicate local id {loc.id}")
        if not _is_supported(loc.typ):
            _fail(fn, f"local {loc.id} has unsupported type {loc.typ!r}")
        if loc.kind not in ("param", "let", "temp"):
            _fail(fn, f"local {loc.id} has unknown kind {loc.kind!r}")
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

    def local(lid: int, where: str) -> Local:
        loc = locals_by_id.get(lid)
        if loc is None:
            _fail(fn, f"{where} uses undeclared local {lid}")
        return loc

    defined: set[int] = set(fn.params)
    writes: dict[int, int] = {}
    targets = set(blocks)

    for block in fn.blocks:
        for instr in block.instructions:
            if isinstance(instr, Const):
                dest = local(instr.dest, f"block {block.label} Const")
                if dest.typ != instr.typ:
                    _fail(fn, f"Const dest {instr.dest} has type {dest.typ}, expected {instr.typ}")
                if not _is_supported(instr.typ):
                    _fail(fn, f"Const has unsupported type {instr.typ!r}")
                if instr.typ == "bool":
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
            elif isinstance(instr, Copy):
                dest = local(instr.dest, f"block {block.label} Copy dest")
                src = local(instr.source, f"block {block.label} Copy source")
                if dest.typ != src.typ:
                    _fail(fn, f"Copy {instr.dest} <- {instr.source} mismatches {dest.typ} vs {src.typ}")
                defined.add(instr.dest)
                writes[instr.dest] = writes.get(instr.dest, 0) + 1
            elif isinstance(instr, Binary):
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
            elif isinstance(instr, Unary):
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
            elif isinstance(instr, Compare):
                dest = local(instr.dest, f"block {block.label} Compare dest")
                left = local(instr.left, f"block {block.label} Compare left")
                right = local(instr.right, f"block {block.label} Compare right")
                if instr.op not in COMPARE_OPS:
                    _fail(fn, f"unknown Compare operator {instr.op!r}")
                if not _is_supported(instr.operand_typ):
                    _fail(fn, f"Compare operand type {instr.operand_typ!r} is unsupported")
                if left.typ != instr.operand_typ or right.typ != instr.operand_typ:
                    _fail(fn, f"Compare operands must have type {instr.operand_typ}")
                if dest.typ != "bool":
                    _fail(fn, f"Compare dest {instr.dest} must have type bool, got {dest.typ}")
                defined.add(instr.dest)
                writes[instr.dest] = writes.get(instr.dest, 0) + 1
            elif isinstance(instr, Cast):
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
            elif isinstance(instr, Call):
                if program_functions is None or instr.callee not in program_functions:
                    _fail(fn, f"Call to unknown callee {instr.callee!r}")
                callee = program_functions[instr.callee]
                if len(instr.args) != len(callee.params):
                    _fail(fn, f"Call to {instr.callee} passes {len(instr.args)} args, expects {len(callee.params)}")
                callee_locals = callee.local_map()
                for i, (arg, pid) in enumerate(zip(instr.args, callee.params)):
                    got = local(arg, f"block {block.label} Call arg {i}").typ
                    want = callee_locals[pid].typ
                    if got != want:
                        _fail(fn, f"Call to {instr.callee} arg {i} has type {got}, expected {want}")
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
            else:
                _fail(fn, f"unknown instruction {type(instr).__name__}")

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
        else:
            _fail(fn, f"block {block.label} has unknown terminator {type(term).__name__}")

    missing_defs = [loc.id for loc in fn.locals if loc.id not in defined]
    if missing_defs:
        _fail(fn, f"locals are never defined: {sorted(missing_defs)}")
    for loc in fn.locals:
        if loc.kind == "param" and writes.get(loc.id, 0):
            _fail(fn, f"parameter local {loc.id} is assigned")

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

    def reads_of(instr):
        if isinstance(instr, Const):
            return ()
        if isinstance(instr, Copy):
            return (instr.source,)
        if isinstance(instr, Binary):
            return (instr.left, instr.right)
        if isinstance(instr, Unary):
            return (instr.operand,)
        if isinstance(instr, Compare):
            return (instr.left, instr.right)
        if isinstance(instr, Cast):
            return (instr.source,)
        if isinstance(instr, Call):
            return instr.args
        return ()

    def writes_of(instr):
        return () if isinstance(instr, Call) and instr.dest is None else (instr.dest,)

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
                for lid in writes_of(instr):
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
            for lid in reads_of(instr):
                if lid not in cur:
                    _fail(fn, f"block {block.label} reads possibly uninitialized local {lid}")
            for lid in writes_of(instr):
                cur.add(lid)
        term = block.terminator
        if isinstance(term, Branch) and term.condition not in cur:
            _fail(fn, f"block {block.label} branches on possibly uninitialized local {term.condition}")
        if isinstance(term, Return) and term.value is not None and term.value not in cur:
            _fail(fn, f"block {block.label} returns possibly uninitialized local {term.value}")


def verify_program(program: MirProgram) -> None:
    functions: dict[str, MirFunction] = {}
    for fn in program.functions:
        if fn.name in functions:
            raise MirVerifyError(f"duplicate MIR function {fn.name!r}")
        functions[fn.name] = fn
    for fn in program.functions:
        verify_function(fn, functions)
