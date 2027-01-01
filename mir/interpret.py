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

import sys

from mir.aggregates import EnumValue, StructValue, TypeTable
from mir.builtins import execute as execute_builtin
from mir.collections import (
    AtomicValue, EMPTY, ArrayValue, MapValue, MirValueError, MutexValue, SetValue, SliceValue,
    TextValue, VecValue, clone_value, copy_value,
)
from mir.ir import (
    Alias, Binary, Branch, Builtin, Call, Cast, Compare, Const, Copy, Drop, EnumTest, Forget,
    FnRef, GetField, GetTuple, GetVariantField, Intrinsic, Invoke, Jump, MakeEnum, MakeStruct,
    MakeTuple, MirFunction, MirProgram, Move, ReleaseVariant, Return, TextConvert, TextEqual,
    TextLength, Trap, TrapText, Unary, Unreachable,
)
from mir.scalars import MirTrap, binary, cast, coerce_argument, compare, number_method, scalar_const, unary


class MirFuelExhausted(MirTrap):
    """The bounded execution budget (steps or call depth) ran out; not a semantic trap."""


_EMPTY = object()


class FunctionValue:
    __slots__ = ("name",)

    def __init__(self, name: str):
        self.name = name


def _coerce_external(value, typ: str, types: TypeTable):
    """Coerce a value passed from outside into a MIR local of type `typ`."""
    if types.fn_ptr_sig(typ) is not None:
        if isinstance(value, FunctionValue):
            return value
        if isinstance(value, str):
            return FunctionValue(value)
        raise MirTrap(f"argument is not {typ}: {value!r}")
    if typ in ("Str", "String"):
        if isinstance(value, TextValue):
            return value
        if isinstance(value, str):
            return TextValue.from_str(value)
        if isinstance(value, (bytes, bytearray)):
            return TextValue(bytes(value))
        raise MirTrap(f"argument is not {typ}: {value!r}")
    if (elem := types.vec_elem(typ)) is not None:
        if isinstance(value, VecValue):
            return value
        if isinstance(value, (list, tuple)):
            return VecValue(elem, [_coerce_external(v, elem, types) for v in value])
        raise MirTrap(f"argument is not {typ}: {value!r}")
    if (parts := types.array_parts(typ)) is not None:
        elem, count = parts
        if isinstance(value, ArrayValue):
            return value
        if not isinstance(value, (list, tuple)) or len(value) != count:
            raise MirTrap(f"argument is not {typ}: {value!r}")
        return ArrayValue(elem, [_coerce_external(v, elem, types) for v in value])
    if (mp := types.map_parts(typ)) is not None:
        kt, vt = mp
        if isinstance(value, MapValue):
            return value
        if isinstance(value, dict):
            out = MapValue(kt, vt)
            for k, v in value.items():
                out.put_pair(_coerce_external(k, kt, types), _coerce_external(v, vt, types))
            return out
        if isinstance(value, (list, tuple)):
            out = MapValue(kt, vt)
            for pair in value:
                if not isinstance(pair, (list, tuple)) or len(pair) != 2:
                    raise MirTrap(f"argument is not {typ}: {value!r}")
                out.put_pair(_coerce_external(pair[0], kt, types), _coerce_external(pair[1], vt, types))
            return out
        raise MirTrap(f"argument is not {typ}: {value!r}")
    if (elem := types.set_elem(typ)) is not None:
        if isinstance(value, SetValue):
            return value
        if isinstance(value, (set, frozenset, list, tuple)):
            out = SetValue(elem)
            for item in value:
                out.insert(_coerce_external(item, elem, types))
            return out
        raise MirTrap(f"argument is not {typ}: {value!r}")
    if types.mutex_inner(typ) is not None:
        if isinstance(value, MutexValue):
            return value
        raise MirTrap(f"argument is not {typ}: {value!r}")
    if typ in ("AtomicI64", "AtomicBool"):
        if isinstance(value, AtomicValue):
            return value
        raise MirTrap(f"argument is not {typ}: {value!r}")
    if (elem := types.slice_elem(typ)) is not None:
        if isinstance(value, SliceValue):
            return value
        if isinstance(value, (list, tuple)):
            data = [_coerce_external(v, elem, types) for v in value]
            return SliceValue(data, 0, len(data), elem)
        raise MirTrap(f"argument is not {typ}: {value!r}")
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


# Deep recursion is legal in Kaelo programs; the reference interpreter needs matching headroom.
if sys.getrecursionlimit() < 30000:
    sys.setrecursionlimit(30000)


class _Run:
    """Mutable state of one MIR interpreter call."""

    def __init__(self, program, types, fn, args, depth, budget, capture, funcs, output):
        self.program, self.types, self.fn, self.depth, self.budget = program, types, fn, depth, budget
        self.capture, self.funcs, self.output = tuple(capture), funcs, output
        self.locals = fn.local_map()
        self.blocks = fn.block_map()
        self.env = {}
        for pid, value in zip(fn.params, args):
            ptyp = self.locals[pid].typ
            converted = _coerce_external(value, ptyp, types)
            if pid not in self.capture:
                converted = copy_value(converted, ptyp, types)
            self.env[pid] = converted

    def read(self, lid: int):
        if lid not in self.env:
            raise MirTrap(f"read of uninitialized local {lid}")
        return self.env[lid]

    def destroy(self, value, typ: str) -> None:
        """The end of a value: its own drop first, then its parts, last one first."""
        if not self.types.needs_destroy(typ):
            return
        drop_name = self.types.drop_name(typ)
        if drop_name is not None:
            if drop_name not in self.funcs:
                raise MirTrap(f"missing destructor {drop_name!r} for {typ}")
            _run_function(self.program, self.types, self.funcs[drop_name], [value], self.depth + 1,
                          self.budget, (), self.funcs, self.output)
        if typ in self.types.structs:
            if not isinstance(value, StructValue) or value.typ != typ:
                raise MirTrap(f"value is not struct {typ}")
            fields = self.types.field_types(typ)
            for ft, fv in reversed(tuple(zip(fields, value.fields))):
                self.destroy(fv, ft)
        elif typ in self.types.enums:
            if not isinstance(value, EnumValue) or value.typ != typ:
                raise MirTrap(f"value is not enum {typ}")
            payload = self.types.variant_types(typ, value.variant)
            for ft, fv in reversed(tuple(zip(payload, value.fields))):
                self.destroy(fv, ft)
        elif isinstance(value, VecValue):
            elem = self.types.vec_elem(typ) or value.elem_typ
            for item in reversed(value.data):
                self.destroy(item, elem)
            value.clear()
        elif isinstance(value, MapValue):
            kt, vt = self.types.map_parts(typ) or (value.key_typ, value.value_typ)
            for k, v in reversed(list(value.items.values())):
                self.destroy(k, kt)
                self.destroy(v, vt)
            value.clear()
        elif isinstance(value, SetValue):
            elem = self.types.set_elem(typ) or value.elem_typ
            for key in reversed(list(value.items.values())):
                self.destroy(key, elem)
            value.clear()
        elif isinstance(value, ArrayValue):
            elem = (self.types.array_parts(typ) or (value.elem_typ, len(value.data)))[0]
            for item in reversed(value.data):
                self.destroy(item, elem)
            value.data.clear()
        elif isinstance(value, MutexValue):
            inner = self.types.mutex_inner(typ)
            if value.value is not EMPTY and inner is not None:
                self.destroy(value.value, inner)
            value.value = EMPTY
        else:
            parts = self.types.tuple_types(typ)
            if parts is None and (ap := self.types.array_parts(typ)) is not None:
                parts = tuple([ap[0]] * ap[1])
            parts = parts or ()
            if not isinstance(value, tuple) or len(value) != len(parts):
                raise MirTrap(f"value is not tuple {typ}")
            for ft, fv in reversed(tuple(zip(parts, value))):
                self.destroy(fv, ft)

    def drop_local(self, lid: int) -> None:
        value = self.env.pop(lid, _EMPTY)
        if value is not _EMPTY:
            self.destroy(value, self.locals[lid].typ)


def _run_function(program: MirProgram, types: TypeTable, fn: MirFunction, args, depth: int,
                  budget: list[int], capture=(), funcs=None, output=None):
    if depth > 4000:
        raise MirFuelExhausted("call depth limit")
    if len(args) != len(fn.params):
        raise MirTrap(f"{fn.name} expects {len(fn.params)} arguments, got {len(args)}")
    if funcs is None:
        funcs = program.by_name()
    ctx = _Run(program, types, fn, args, depth, budget, capture, funcs, output)
    env, blocks = ctx.env, ctx.blocks
    read = ctx.read
    label = fn.entry
    while True:
        if label not in blocks:
            raise MirTrap(f"missing block {label!r}")
        block = blocks[label]
        for instr in block.instructions:
            budget[0] -= 1
            if budget[0] < 0:
                raise MirFuelExhausted("step limit")
            handler = _RUN_HANDLERS.get(type(instr))
            if handler is None:
                raise MirTrap(f"unknown instruction {type(instr).__name__}")
            handler(ctx, instr)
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
        elif isinstance(term, TrapText):
            value = env.get(term.value)
            if not isinstance(value, TextValue):
                raise MirTrap("panic message is not text")
            raise MirTrap("panic: " + bytes(value.data).decode("utf-8", "replace"))
        else:
            raise MirTrap(f"unknown terminator {type(term).__name__}")


def _run_const(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    if instr.typ in ("Str", "String"):
        env[instr.dest] = TextValue.from_str(instr.value)
    else:
        env[instr.dest] = scalar_const(instr.value, instr.typ)


def _run_copy(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    value = read(instr.source)
    source_typ = locals_by_id[instr.source].typ
    if isinstance(value, ArrayValue) or isinstance(value, tuple) or isinstance(value, StructValue) or isinstance(value, EnumValue):
        value = copy_value(value, source_typ, types)
    env[instr.dest] = value


def _run_alias(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    env[instr.dest] = read(instr.source)


def _run_move(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    value = env.pop(instr.source, _EMPTY)
    if value is _EMPTY:
        raise MirTrap(f"move of uninitialized local {instr.source}")
    if instr.dest != instr.source:
        env[instr.dest] = value
    else:
        env[instr.dest] = value


def _run_drop(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    drop_local(instr.local)


def _run_forget(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    env.pop(instr.local, None)


def _run_binary(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    a, b = env.get(instr.left), env.get(instr.right)
    if a is _EMPTY or b is _EMPTY or a is None or b is None:
        raise MirTrap("read of uninitialized local")
    env[instr.dest] = binary(instr.op, a, b, instr.typ)


def _run_unary(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    v = env.get(instr.operand)
    if v is None:
        raise MirTrap("read of uninitialized local")
    env[instr.dest] = unary(instr.op, v, instr.typ)


def _run_compare(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    a, b = env.get(instr.left), env.get(instr.right)
    if a is None or b is None:
        raise MirTrap("read of uninitialized local")
    env[instr.dest] = compare(instr.op, a, b)


def _run_cast(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    v = read(instr.source)
    env[instr.dest] = cast(v, instr.from_typ, instr.to_typ, instr.checked)


def _run_call(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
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
    result, finals = _run_function(program, types, callee, vals, depth + 1, budget, capture_params, funcs, output)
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


def _run_intrinsic(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    vals = []
    for aid in instr.args:
        if aid not in env:
            raise MirTrap(f"read of uninitialized local {aid}")
        vals.append(env[aid])
    env[instr.dest] = number_method(instr.name, vals, instr.operand_typ, instr.result_typ)


def _run_make_struct(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    vals = [read(aid) for aid in instr.fields]
    for aid, ft in zip(instr.fields, types.field_types(instr.typ)):
        if types.is_owned(ft):
            env.pop(aid, None)
    env[instr.dest] = StructValue(instr.typ, tuple(vals))


def _run_make_enum(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    vals = [read(aid) for aid in instr.fields]
    payload = types.variant_types(instr.typ, instr.variant)
    for aid, ft in zip(instr.fields, payload):
        if types.is_owned(ft):
            env.pop(aid, None)
    env[instr.dest] = EnumValue(instr.typ, instr.variant, tuple(vals))


def _run_make_tuple(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    parts = types.tuple_types(instr.typ) or ()
    vals = [read(aid) for aid in instr.items]
    for aid, ft in zip(instr.items, parts):
        if types.is_owned(ft):
            env.pop(aid, None)
    env[instr.dest] = tuple(vals)


def _run_get_field(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    obj = read(instr.obj)
    if not isinstance(obj, StructValue) or obj.typ != instr.typ:
        raise MirTrap(f"value is not struct {instr.typ}")
    if not 0 <= instr.field < len(obj.fields):
        raise MirTrap(f"field index {instr.field} out of range")
    env[instr.dest] = obj.fields[instr.field]


def _run_get_tuple(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    obj = read(instr.obj)
    if not isinstance(obj, tuple) or not 0 <= instr.index < len(obj):
        raise MirTrap(f"tuple index {instr.index} out of range")
    env[instr.dest] = obj[instr.index]


def _run_enum_test(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    obj = read(instr.obj)
    if not isinstance(obj, EnumValue) or obj.typ != instr.typ:
        raise MirTrap(f"value is not enum {instr.typ}")
    env[instr.dest] = obj.variant == instr.variant


def _run_get_variant_field(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    obj = read(instr.obj)
    if not isinstance(obj, EnumValue) or obj.typ != instr.typ:
        raise MirTrap(f"value is not enum {instr.typ}")
    if obj.variant != instr.variant:
        raise MirTrap(f"enum {instr.typ} is not variant {instr.variant}")
    env[instr.dest] = obj.fields[instr.field]


def _run_release_variant(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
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


def _run_fn_ref(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    env[instr.dest] = FunctionValue(instr.callee)


def _run_invoke(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    func = read(instr.func)
    if not isinstance(func, FunctionValue):
        raise MirTrap("function pointer is null or not callable")
    vals = []
    for aid in instr.args:
        if aid not in env:
            raise MirTrap(f"read of uninitialized local {aid}")
        vals.append(env[aid])
    for aid in instr.args:
        if types.is_owned(locals_by_id[aid].typ):
            env.pop(aid, None)
    target_fn = funcs.get(func.name)
    if target_fn is None:
        raise MirTrap(f"unknown function {func.name!r}")
    result, _finals = _run_function(program, types, target_fn, vals, depth + 1,
                                    budget, (), funcs, output)
    if instr.return_type is None:
        if result is not None:
            raise MirTrap(f"void callee {func.name} returned a value")
    else:
        if result is None or instr.dest is None:
            raise MirTrap(f"non-void callee {func.name} returned nothing")
        env[instr.dest] = result


def _run_builtin(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    vals = []
    for aid in instr.args:
        if aid not in env:
            raise MirTrap(f"read of uninitialized local {aid}")
        vals.append(env[aid])
    arg_types = tuple(locals_by_id[aid].typ for aid in instr.args)
    for aid in instr.moved:
        env.pop(instr.args[aid], None)

    def sink(text, line, err):
        if output is not None and not err:
            output.append(text + ("\n" if line else ""))

    def invoke_closure(callee_name, values):
        closure_fn = funcs.get(callee_name)
        if closure_fn is None:
            raise MirValueError(f"missing closure function {callee_name!r}")
        got, _finals = _run_function(program, types, closure_fn, list(values),
                                     depth + 1, budget, (), funcs, output)
        return got

    try:
        result = execute_builtin(
            instr.kind, vals, arg_types, instr.result_typ, dict(instr.meta),
            instr.has_receiver, types, destroy, sink,
            lambda v, t: clone_value(v, t, types), invoke_closure,
        )
    except MirValueError as wrong:
        raise MirTrap(str(wrong)) from None
    if instr.result_typ is not None:
        if instr.dest is None:
            raise MirTrap(f"builtin {instr.kind} produced an undeclared value")
        env[instr.dest] = result
    elif result is not None:
        raise MirTrap(f"void builtin {instr.kind} returned a value")


def _run_text_length(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    value = read(instr.source)
    if not isinstance(value, TextValue):
        raise MirTrap("text operation on a non-text value")
    env[instr.dest] = len(value.data)


def _run_text_equal(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    left, right = read(instr.left), read(instr.right)
    if not isinstance(left, TextValue) or not isinstance(right, TextValue):
        raise MirTrap("text comparison on a non-text value")
    env[instr.dest] = bytes(left.data) == bytes(right.data)


def _run_text_convert(ctx, instr):
    env, types, locals_by_id, funcs = ctx.env, ctx.types, ctx.locals, ctx.funcs
    program, depth, budget, output = ctx.program, ctx.depth, ctx.budget, ctx.output
    read, destroy, drop_local = ctx.read, ctx.destroy, ctx.drop_local
    value = read(instr.source)
    if not isinstance(value, TextValue):
        raise MirTrap("text conversion on a non-text value")
    env[instr.dest] = TextValue(bytes(value.data))


_RUN_HANDLERS = {
    Const: _run_const,
    Copy: _run_copy,
    Alias: _run_alias,
    Move: _run_move,
    Drop: _run_drop,
    Forget: _run_forget,
    Binary: _run_binary,
    Unary: _run_unary,
    Compare: _run_compare,
    Cast: _run_cast,
    Call: _run_call,
    Intrinsic: _run_intrinsic,
    MakeStruct: _run_make_struct,
    MakeEnum: _run_make_enum,
    MakeTuple: _run_make_tuple,
    GetField: _run_get_field,
    GetTuple: _run_get_tuple,
    EnumTest: _run_enum_test,
    GetVariantField: _run_get_variant_field,
    ReleaseVariant: _run_release_variant,
    FnRef: _run_fn_ref,
    Invoke: _run_invoke,
    Builtin: _run_builtin,
    TextLength: _run_text_length,
    TextEqual: _run_text_equal,
    TextConvert: _run_text_convert,
}




def run(program: MirProgram, name: str, args=(), *, step_budget: int = 1_000_000, output=None):
    """Run one MIR function; returns its value or raises `MirTrap`; `output` collects print text."""
    fn = program.function(name)
    types = program.type_table()
    funcs = program.by_name()
    result, _finals = _run_function(program, types, fn, list(args), 0, [step_budget], (), funcs, output)
    return result