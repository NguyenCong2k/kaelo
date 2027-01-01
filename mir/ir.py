"""Kaelo MIR: typed local-variable CFG used as a verified lowering target for the scalar core.

The IR is deliberately small and data-only.  A function is a list of immutable basic blocks
with arbitrary integer local ids; every local has one Kaelo scalar type (integer, f32/f64 or
bool), and every instruction is typed.  The verifier (`verify.py`) enforces the structural
contract; the interpreter (`interpret.py`) is the reference semantics used for AST <-> MIR
differential tests.  This is an incremental MIR front, not yet the compiler's only source of
truth.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from core.layout import FLOAT_TYPES, INT_TYPES

SCALAR_TYPES: frozenset[str] = frozenset(INT_TYPES) | frozenset(FLOAT_TYPES) | {"bool"}


class MirError(Exception):
    """Base class for all MIR contract failures."""


class MirUnsupported(MirError):
    """Raised when a typed AST node is outside the currently lowered MIR subset."""

    def __init__(self, reason: str, function: str | None = None, node: Any = None):
        where = f"{function}: " if function else ""
        at = f" (line {node.span.line})" if node is not None and getattr(node, "span", None) is not None else ""
        super().__init__(f"MIR does not lower {where}{reason}{at}")
        self.reason = reason
        self.function = function
        self.node = node


class MirVerifyError(MirError):
    """Raised when a MIR program violates a structural or type invariant."""


@dataclass(frozen=True)
class Local:
    id: int
    name: str
    typ: str
    mutable: bool = False  # may be assigned more than once (source var, inout param, merge temp, loop var)
    kind: str = "temp"  # "param" | "let" | "temp"
    source_node: int | None = None


# ---- instructions ----

@dataclass(frozen=True)
class Const:
    dest: int
    value: int | bool | float
    typ: str


@dataclass(frozen=True)
class Copy:
    dest: int
    source: int


@dataclass(frozen=True)
class Binary:
    dest: int
    op: str
    left: int
    right: int
    typ: str


@dataclass(frozen=True)
class Unary:
    dest: int
    op: str
    operand: int
    typ: str


@dataclass(frozen=True)
class Compare:
    dest: int
    op: str
    left: int
    right: int
    operand_typ: str


@dataclass(frozen=True)
class Cast:
    dest: int
    source: int
    from_typ: str
    to_typ: str
    checked: bool = False


@dataclass(frozen=True)
class Call:
    dest: int | None
    callee: str
    args: tuple[int, ...]
    return_type: str | None
    # `(argument index, caller local)` pairs: after a normal return, copy the final value of the
    # callee's inout parameter back into the caller's mutable local.
    inout: tuple[tuple[int, int], ...] = ()


@dataclass(frozen=True)
class Intrinsic:
    """A pure numeric method/operation such as `sqrt`, `abs`, `min`, `max`, `popcnt` or `is_nan`."""
    dest: int
    name: str
    args: tuple[int, ...]
    operand_typ: str
    result_typ: str


Instruction = Const | Copy | Binary | Unary | Compare | Cast | Call | Intrinsic


# ---- terminators ----

@dataclass(frozen=True)
class Jump:
    target: str


@dataclass(frozen=True)
class Branch:
    condition: int
    then_target: str
    else_target: str


@dataclass(frozen=True)
class Return:
    value: int | None


@dataclass(frozen=True)
class Unreachable:
    """No dynamic path reaches this block (used for dead join blocks)."""


@dataclass(frozen=True)
class Trap:
    """A deliberate runtime stop reached on purpose (failed contract, impossible match arm, ...)."""
    reason: str = "trap"


Terminator = Jump | Branch | Return | Unreachable | Trap


@dataclass(frozen=True)
class Block:
    label: str
    instructions: tuple[Instruction, ...]
    terminator: Terminator


@dataclass(frozen=True)
class MirFunction:
    name: str
    params: tuple[int, ...]
    return_type: str | None
    locals: tuple[Local, ...]
    blocks: tuple[Block, ...]
    entry: str
    source_node: int | None = None

    def block_map(self) -> dict[str, Block]:
        return {b.label: b for b in self.blocks}

    def local_map(self) -> dict[int, Local]:
        return {loc.id: loc for loc in self.locals}


@dataclass(frozen=True)
class MirProgram:
    functions: tuple[MirFunction, ...]

    def function(self, name: str) -> MirFunction:
        for fn in self.functions:
            if fn.name == name:
                return fn
        raise KeyError(name)

    def by_name(self) -> dict[str, MirFunction]:
        return {fn.name: fn for fn in self.functions}

    def verify(self) -> None:
        from mir.verify import verify_program
        verify_program(self)
