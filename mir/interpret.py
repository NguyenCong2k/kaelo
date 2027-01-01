"""Reference semantics for Kaelo MIR over scalars, text and composite values.

The arithmetic rules are shared with `mir/scalars.py` and mirror `interp/machine.py`: checked
integer arithmetic traps on overflow, wrapping forms wrap, integer division truncates toward zero,
floating-point operations follow IEEE (f32 rounds every step), and casts follow Kaelo's numeric
conversion rules.  Composite values are immutable tuples / StructValue / EnumValue; ownership is
explicit: Move transfers a value, Drop runs the user destructor (deepest fields last, reverse field
order) and clears the local, and constructors/calls consume owned arguments.  Differential tests
compare this interpreter with the AST interpreter.
"""
from __future__ import annotations

from mir.aggregates import EnumValue, StructValue, TypeTable
from mir.ir import (
    Binary, Block, Branch, Call, Cast, Compare, Const, Copy, Drop, EnumTest, Forget, GetField,
    GetTuple, GetVariantField, Intrinsic, Jump, MakeEnum, MakeStruct, MakeTuple, MirFunction,
    MirProgram, Move, ReleaseVariant, Return, TextConvert, TextEqual, TextLength, Trap, Unary,
    Unreachable,
)
from mir.scalars import MirTrap, binary, cast, coerce_argument, compare, number_method, scalar_const, unary


class MirFuelExhausted(MirTrap):
    """The bounded execution budget (steps or call depth) ran out; not a semantic trap."""


_EMPTY = object()


def _coerce_external(value, typ: str, types: TypeTable):
    """Coerce a value passed from outside into a MIR local of type `typ`."""
    if typ in ("Str", "String"):
        if not isinstance(value, str):
            raise MirTrap(f"argument is not {typ}: {value!r}")
        return value
    if typ not in types.structs and typ not in types.enums and types.tuple_types(typ) is None:
        return coerce_argument(value, typ)
    parts = types.tuple_types(typ)
    if parts is not None:
        if not isinstance(value, (tuple, list)) or len(value) != len(parts):
            raise MirTrap(f"argument is not tuple {typ}: {value!r}")
        return tuple(_coerce_external(v, et, types) for v, et in zip(value, parts))
    if typ in types.structs:
        fields = types.struct_fields(typ)
        if isinstance(value, StructValue) and value.typ == typ:
            return value
        if isinstance(value, dict):
            raw = []
            for name, ft in fields:
                if name in value:
                    raw.append(value[name])
                elif name == "__live":
                    raw.append(True)
                else:
                    raise MirTrap(f"argument for {typ} misses field {name!r}")
        elif isinstance(value, (tuple, list)) and len(value) == len(fields):
            raw = list(value)
        else:
            raise MirTrap(f"argument is not struct {typ}: {value!r}")
        return StructValue(typ, tuple(_coerce_external(v, ft, types) for v, (_n, ft) in zip(raw, fields)))
    if typ in types.enums:
        variants = types.enum_variants(typ)
        if isinstance(value, EnumValue) and value.typ == typ:
            variant, raw = value.variant, value.fields
        elif isinstance(value, dict) and "variant" in value:
            variant, raw = value["variant"], value.get("fields", ())
        elif isinstance(value, (tuple, list)) and value:
            variant, raw = value[0], value[1:]
        else:
            raise MirTrap(f"argument is not enum {typ}: {value!r}")
        if isinstance(variant, str):
            try:
                variant = types.variant_index(typ, variant)
            except KeyError:
                raise MirTrap(f"enum {typ} has no variant {variant!r}") from None
        if type(variant) is not int or not 0 <= variant < len(variants):
            raise MirTrap(f"enum {typ} has no variant index {variant!r}")
        payload = variants[variant][1]
        if not isinstance(raw, (tuple, list)) or len(raw) != len(payload):
            raise MirTrap(f"variant {typ}#{variant} expects {len(payload)} fields")
        return EnumValue(typ, variant, tuple(_coerce_external(v, pt, types) for v, pt in zip(raw, payload)))
    raise MirTrap(f"argument type {typ!r} is unsupported")


def _run_function(program: MirProgram, types: TypeTable, fn: MirFunction, args, depth: int,
                  budget: list[int], capture=(), funcs=None):
    if depth > 256:
        raise MirFuelExhausted("call depth limit")
    if len(args) != len(fn.params):
        raise MirTrap(f"{fn.name} expects {len(fn.params)} arguments, got {len(args)}")
    if funcs is None:
        funcs = program.by_name()
    locals_by_id = fn.local_map()
    env = {}
    for pid, value in zip(fn.params, args):
        env[pid] = _coerce_external(value, locals_by_id[pid].typ, types)
    blocks: dict[str, Block] = fn.block_map()

    def read(lid: int):
        if lid not in env:
            raise MirTrap(f"read of uninitialized local {lid}")
        return env[lid]

    def destroy(value, typ: str) -> None:
        """The end of a value: its own drop first, then its parts, last one first."""
        if not types.needs_destroy(typ):
            return
        drop_name = types.drop_name(typ)
        if drop_name is not None:
            if drop_name not in funcs:
                raise MirTrap(f"missing destructor {drop_name!r} for {typ}")
            _run_function(program, types, funcs[drop_name], [value], depth + 1, budget, (), funcs)
        if typ in types.structs:
            if not isinstance(value, StructValue) or value.typ != typ:
                raise MirTrap(f"value is not struct {typ}")
            fields = types.field_types(typ)
            for ft, fv in reversed(tuple(zip(fields, value.fields))):
                destroy(fv, ft)
        elif typ in types.enums:
            if not isinstance(value, EnumValue) or value.typ != typ:
                raise MirTrap(f"value is not enum {typ}")
            payload = types.variant_types(typ, value.variant)
            for ft, fv in reversed(tuple(zip(payload, value.fields))):
                destroy(fv, ft)
        else:
            parts = types.tuple_types(typ) or ()
            if not isinstance(value, tuple) or len(value) != len(parts):
                raise MirTrap(f"value is not tuple {typ}")
            for ft, fv in reversed(tuple(zip(parts, value))):
                destroy(fv, ft)

    def drop_local(lid: int) -> None:
        value = env.pop(lid, _EMPTY)
        if value is not _EMPTY:
            destroy(value, locals_by_id[lid].typ)

    label = fn.entry
    while True:
        if label not in blocks:
            raise MirTrap(f"missing block {label!r}")
        block = blocks[label]
        for instr in block.instructions:
            budget[0] -= 1
            if budget[0] < 0:
                raise MirFuelExhausted("step limit")
            if isinstance(instr, Const):
                if instr.typ in ("Str", "String"):
                    env[instr.dest] = instr.value
                else:
                    env[instr.dest] = scalar_const(instr.value, instr.typ)
            elif isinstance(instr, Copy):
                env[instr.dest] = read(instr.source)
            elif isinstance(instr, Move):
                value = env.pop(instr.source, _EMPTY)
                if value is _EMPTY:
                    raise MirTrap(f"move of uninitialized local {instr.source}")
                if instr.dest != instr.source:
                    env[instr.dest] = value
                else:
                    env[instr.dest] = value
            elif isinstance(instr, Drop):
                drop_local(instr.local)
            elif isinstance(instr, Forget):
                env.pop(instr.local, None)
            elif isinstance(instr, Binary):
                a, b = env.get(instr.left), env.get(instr.right)
                if a is _EMPTY or b is _EMPTY or a is None or b is None:
                    raise MirTrap("read of uninitialized local")
                env[instr.dest] = binary(instr.op, a, b, instr.typ)
            elif isinstance(instr, Unary):
                v = env.get(instr.operand)
                if v is None:
                    raise MirTrap("read of uninitialized local")
                env[instr.dest] = unary(instr.op, v, instr.typ)
            elif isinstance(instr, Compare):
                a, b = env.get(instr.left), env.get(instr.right)
                if a is None or b is None:
                    raise MirTrap("read of uninitialized local")
                env[instr.dest] = compare(instr.op, a, b)
            elif isinstance(instr, Cast):
                v = read(instr.source)
                env[instr.dest] = cast(v, instr.from_typ, instr.to_typ, instr.checked)
            elif isinstance(instr, Call):
                vals = []
                for aid in instr.args:
                    if aid not in env:
                        raise MirTrap(f"read of uninitialized local {aid}")
                    vals.append(env[aid])
                if instr.callee not in funcs:
                    raise MirTrap(f"unknown callee {instr.callee!r}")
                callee = funcs[instr.callee]
                callee_locals = callee.local_map()
                if len(callee.param_modes) == len(callee.params):
                    modes = callee.param_modes
                else:
                    modes = tuple("inout" if callee_locals[pid].mutable else "" for pid in callee.params)
                # By-value owned parameters take ownership of the caller's argument local.
                for index, aid in enumerate(instr.args):
                    pid = callee.params[index]
                    if modes[index] == "" and types.is_owned(callee_locals[pid].typ):
                        env.pop(aid, None)
                capture_params = tuple(callee.params[index] for index, _ in instr.inout)
                result, finals = _run_function(program, types, callee, vals, depth + 1, budget, capture_params, funcs)
                if instr.return_type is None:
                    if result is not None:
                        raise MirTrap(f"void callee {instr.callee} returned a value")
                else:
                    if result is None or instr.dest is None:
                        raise MirTrap(f"non-void callee {instr.callee} returned nothing")
                for (_index, dest), final in zip(instr.inout, finals):
                    env[dest] = final
                if instr.return_type is not None:
                    env[instr.dest] = result
            elif isinstance(instr, Intrinsic):
                vals = []
                for aid in instr.args:
                    if aid not in env:
                        raise MirTrap(f"read of uninitialized local {aid}")
                    vals.append(env[aid])
                env[instr.dest] = number_method(instr.name, vals, instr.operand_typ, instr.result_typ)
            elif isinstance(instr, MakeStruct):
                vals = [read(aid) for aid in instr.fields]
                for aid, ft in zip(instr.fields, types.field_types(instr.typ)):
                    if types.is_owned(ft):
                        env.pop(aid, None)
                env[instr.dest] = StructValue(instr.typ, tuple(vals))
            elif isinstance(instr, MakeEnum):
                vals = [read(aid) for aid in instr.fields]
                payload = types.variant_types(instr.typ, instr.variant)
                for aid, ft in zip(instr.fields, payload):
                    if types.is_owned(ft):
                        env.pop(aid, None)
                env[instr.dest] = EnumValue(instr.typ, instr.variant, tuple(vals))
            elif isinstance(instr, MakeTuple):
                parts = types.tuple_types(instr.typ) or ()
                vals = [read(aid) for aid in instr.items]
                for aid, ft in zip(instr.items, parts):
                    if types.is_owned(ft):
                        env.pop(aid, None)
                env[instr.dest] = tuple(vals)
            elif isinstance(instr, GetField):
                obj = read(instr.obj)
                if not isinstance(obj, StructValue) or obj.typ != instr.typ:
                    raise MirTrap(f"value is not struct {instr.typ}")
                if not 0 <= instr.field < len(obj.fields):
                    raise MirTrap(f"field index {instr.field} out of range")
                env[instr.dest] = obj.fields[instr.field]
            elif isinstance(instr, GetTuple):
                obj = read(instr.obj)
                if not isinstance(obj, tuple) or not 0 <= instr.index < len(obj):
                    raise MirTrap(f"tuple index {instr.index} out of range")
                env[instr.dest] = obj[instr.index]
            elif isinstance(instr, EnumTest):
                obj = read(instr.obj)
                if not isinstance(obj, EnumValue) or obj.typ != instr.typ:
                    raise MirTrap(f"value is not enum {instr.typ}")
                env[instr.dest] = obj.variant == instr.variant
            elif isinstance(instr, GetVariantField):
                obj = read(instr.obj)
                if not isinstance(obj, EnumValue) or obj.typ != instr.typ:
                    raise MirTrap(f"value is not enum {instr.typ}")
                if obj.variant != instr.variant:
                    raise MirTrap(f"enum {instr.typ} is not variant {instr.variant}")
                env[instr.dest] = obj.fields[instr.field]
            elif isinstance(instr, ReleaseVariant):
                value = env.pop(instr.local, _EMPTY)
                if value is _EMPTY:
                    raise MirTrap(f"release of uninitialized local {instr.local}")
                if not isinstance(value, EnumValue) or value.typ != instr.typ:
                    raise MirTrap(f"value is not enum {instr.typ}")
                if value.variant != instr.variant:
                    raise MirTrap(f"enum {instr.typ} is not variant {instr.variant}")
                payload = types.variant_types(instr.typ, value.variant)
                kept = set(instr.keep)
                for index in range(len(payload) - 1, -1, -1):
                    if index not in kept:
                        destroy(value.fields[index], payload[index])
            elif isinstance(instr, TextLength):
                value = read(instr.source)
                if not isinstance(value, str):
                    raise MirTrap("text operation on a non-text value")
                env[instr.dest] = len(value.encode("utf-8"))
            elif isinstance(instr, TextEqual):
                left, right = read(instr.left), read(instr.right)
                if not isinstance(left, str) or not isinstance(right, str):
                    raise MirTrap("text comparison on a non-text value")
                env[instr.dest] = left == right
            elif isinstance(instr, TextConvert):
                value = read(instr.source)
                if not isinstance(value, str):
                    raise MirTrap("text conversion on a non-text value")
                env[instr.dest] = value
            else:
                raise MirTrap(f"unknown instruction {type(instr).__name__}")
        budget[0] -= 1
        if budget[0] < 0:
            raise MirFuelExhausted("step limit")
        term = block.terminator
        if isinstance(term, Jump):
            label = term.target
        elif isinstance(term, Branch):
            cond = env.get(term.condition)
            if type(cond) is not bool:
                raise MirTrap("branch condition is not bool")
            label = term.then_target if cond else term.else_target
        elif isinstance(term, Return):
            if term.value is None:
                result = None
            else:
                result = read(term.value)
            finals = []
            for pid in capture:
                if pid not in env:
                    raise MirTrap("inout parameter was never initialized")
                finals.append(env[pid])
            return result, tuple(finals)
        elif isinstance(term, Unreachable):
            raise MirTrap("unreachable block")
        elif isinstance(term, Trap):
            raise MirTrap(term.reason)
        else:
            raise MirTrap(f"unknown terminator {type(term).__name__}")


def run(program: MirProgram, name: str, args=(), *, step_budget: int = 1_000_000):
    """Run one MIR function; returns its value or raises `MirTrap`."""
    fn = program.function(name)
    types = program.type_table()
    funcs = program.by_name()
    result, _finals = _run_function(program, types, fn, list(args), 0, [step_budget], (), funcs)
    return result
