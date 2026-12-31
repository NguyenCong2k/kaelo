"""Reference semantics for Kaelo MIR over the pure integer/boolean core.

The arithmetic rules intentionally mirror `interp/machine.py` for integer and boolean values:
checked `+ - *` trap on overflow, `+% -% *%` wrap, division/modulo truncate toward zero and trap
on zero (or signed min / -1), shifts check their amount, and explicit integer casts wrap unless
checked.  Differential tests compare this interpreter with the existing AST interpreter.
"""
from __future__ import annotations

import operator

from core.layout import INT_TYPES
from sema.common import int_bits, int_range, is_unsigned, wrap_int

from mir.ir import (
    Binary, Block, Branch, Call, Cast, Compare, Const, Copy, Jump, MirFunction, MirProgram,
    Return, Unary, Unreachable,
)


class MirTrap(Exception):
    """A runtime stop of a MIR program (overflow, bad division/shift, unreachable path)."""


class MirFuelExhausted(MirTrap):
    """The bounded execution budget (steps or call depth) ran out; not a semantic trap."""


BINARY = {"+": operator.add, "-": operator.sub, "*": operator.mul}
COMPARE = {"==": operator.eq, "!=": operator.ne, "<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge}


def _trunc_div(a: int, b: int) -> int:
    if b == 0:
        raise MirTrap("division by zero")
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def _trunc_rem(a: int, b: int) -> int:
    q = _trunc_div(a, b)
    return a - q * b


def binary(op: str, a, b, typ: str):
    if typ == "bool":
        raise MirTrap(f"binary operator {op!r} on bool")
    a, b = int(a), int(b)
    if op in BINARY:
        raw = BINARY[op](a, b)
        lo, hi = int_range(typ)
        if not lo <= raw <= hi:
            raise MirTrap(f"{a} {op} {b} does not fit in {typ}")
        return raw
    width = int_bits(typ)
    signed = not is_unsigned(typ)
    if op in ("+%", "-%", "*%"):
        raw = a + b if op == "+%" else (a - b if op == "-%" else a * b)
        return wrap_int(raw, typ)
    if op == "&":
        return wrap_int(a & b, typ)
    if op == "|":
        return wrap_int(a | b, typ)
    if op == "^":
        return wrap_int(a ^ b, typ)
    if op in ("/", "%"):
        if b == 0:
            raise MirTrap("division by zero")
        if signed and a == -(1 << (width - 1)) and b == -1:
            raise MirTrap("the result does not fit")
        return wrap_int(_trunc_div(a, b) if op == "/" else _trunc_rem(a, b), typ)
    if op in ("<<", ">>"):
        if signed and b < 0:
            raise MirTrap(f"negative {typ} shift amount {b}")
        if b < 0 or b >= width:
            raise MirTrap(f"shift amount {b} out of range for {typ}")
        if op == "<<":
            return wrap_int(a << b, typ)
        if signed:
            return wrap_int(a >> b, typ)
        return wrap_int((a & ((1 << width) - 1)) >> b, typ)
    raise MirTrap(f"unsupported binary operator {op!r}")


def unary(op: str, value, typ: str):
    if op == "not":
        if typ != "bool" or type(value) is not bool:
            raise MirTrap("not expects bool")
        return not value
    if op == "-":
        return binary("-", 0, value, typ)
    if op == "~":
        return wrap_int(~int(value), typ)
    raise MirTrap(f"unsupported unary operator {op!r}")


def cast(value: int, from_typ: str, to_typ: str, checked: bool) -> int:
    if from_typ not in INT_TYPES or to_typ not in INT_TYPES:
        raise MirTrap(f"cast {from_typ} -> {to_typ} is not an integer cast")
    wrapped = wrap_int(int(value), to_typ)
    if checked and wrapped != value:
        raise MirTrap(f"{value} does not fit in {to_typ}")
    return wrapped


def _coerce_arg(value, typ: str):
    if typ == "bool":
        if type(value) is not bool:
            raise MirTrap(f"argument is not bool: {value!r}")
        return value
    if type(value) is not int:
        raise MirTrap(f"argument is not {typ}: {value!r}")
    lo, hi = int_range(typ)
    if not lo <= value <= hi:
        raise MirTrap(f"argument {value} is outside {typ}")
    return value


def _run_function(program: MirProgram, fn: MirFunction, args, depth: int, budget: list[int]):
    if depth > 256:
        raise MirFuelExhausted("call depth limit")
    if len(args) != len(fn.params):
        raise MirTrap(f"{fn.name} expects {len(fn.params)} arguments, got {len(args)}")
    locals_by_id = fn.local_map()
    env = {}
    for pid, value in zip(fn.params, args):
        env[pid] = _coerce_arg(value, locals_by_id[pid].typ)
    blocks: dict[str, Block] = fn.block_map()
    funcs = program.by_name()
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
                env[instr.dest] = instr.value
            elif isinstance(instr, Copy):
                if instr.source not in env:
                    raise MirTrap(f"read of uninitialized local {instr.source}")
                env[instr.dest] = env[instr.source]
            elif isinstance(instr, Binary):
                a, b = env.get(instr.left), env.get(instr.right)
                if a is None or b is None:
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
                env[instr.dest] = bool(COMPARE[instr.op](a, b))
            elif isinstance(instr, Cast):
                v = env.get(instr.source)
                if v is None:
                    raise MirTrap("read of uninitialized local")
                env[instr.dest] = cast(v, instr.from_typ, instr.to_typ, instr.checked)
            elif isinstance(instr, Call):
                vals = []
                for aid in instr.args:
                    if aid not in env:
                        raise MirTrap(f"read of uninitialized local {aid}")
                    vals.append(env[aid])
                if instr.callee not in funcs:
                    raise MirTrap(f"unknown callee {instr.callee!r}")
                result = _run_function(program, funcs[instr.callee], vals, depth + 1, budget)
                if instr.return_type is None:
                    if result is not None:
                        raise MirTrap(f"void callee {instr.callee} returned a value")
                else:
                    if result is None or instr.dest is None:
                        raise MirTrap(f"non-void callee {instr.callee} returned nothing")
                    env[instr.dest] = result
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
                return None
            if term.value not in env:
                raise MirTrap("return of uninitialized local")
            return env[term.value]
        elif isinstance(term, Unreachable):
            raise MirTrap("unreachable block")
        else:
            raise MirTrap(f"unknown terminator {type(term).__name__}")


def run(program: MirProgram, name: str, args=(), *, step_budget: int = 1_000_000):
    """Run one MIR function with scalar arguments; returns its value or raises `MirTrap`."""
    fn = program.function(name)
    return _run_function(program, fn, list(args), 0, [step_budget])
