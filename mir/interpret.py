"""Reference semantics for Kaelo MIR over the scalar core.

The arithmetic rules are shared with `mir/scalars.py` and mirror `interp/machine.py`: checked
integer arithmetic traps on overflow, wrapping forms wrap, integer division truncates toward zero,
floating-point operations follow IEEE (f32 rounds every step), and casts follow Kaelo's numeric
conversion rules.  Differential tests compare this interpreter with the AST interpreter.
"""
from __future__ import annotations

from mir.ir import (
    Binary, Block, Branch, Call, Cast, Compare, Const, Copy, Jump, MirFunction, MirProgram,
    Return, Unary, Unreachable,
)
from mir.scalars import MirTrap, binary, cast, coerce_argument, compare, scalar_const, unary


class MirFuelExhausted(MirTrap):
    """The bounded execution budget (steps or call depth) ran out; not a semantic trap."""


def _run_function(program: MirProgram, fn: MirFunction, args, depth: int, budget: list[int]):
    if depth > 256:
        raise MirFuelExhausted("call depth limit")
    if len(args) != len(fn.params):
        raise MirTrap(f"{fn.name} expects {len(fn.params)} arguments, got {len(args)}")
    locals_by_id = fn.local_map()
    env = {}
    for pid, value in zip(fn.params, args):
        env[pid] = coerce_argument(value, locals_by_id[pid].typ)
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
                env[instr.dest] = scalar_const(instr.value, instr.typ)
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
                env[instr.dest] = compare(instr.op, a, b)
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
