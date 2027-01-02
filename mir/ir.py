"""Kaelo MIR: typed local-variable CFG used as a verified lowering target for the scalar core.

The IR is deliberately small and data-only.  A function is a list of immutable basic blocks
with arbitrary integer local ids; every local has one Kaelo type (scalar, text, tuple, struct or
enum), and every instruction is typed.  The verifier (`verify.py`) enforces the structural
contract; the interpreter (`interpret.py`) is the reference semantics used for AST <-> MIR
differential tests.  This is an incremental MIR front, not yet the compiler's only source of
truth.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from core.layout import FLOAT_TYPES, INT_TYPES

SCALAR_TYPES: frozenset[str] = frozenset(INT_TYPES) | frozenset(FLOAT_TYPES) | {"bool"}
TEXT_TYPES: frozenset[str] = frozenset({"Str", "String"})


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
    owned: bool = False  # this local owns its value and is responsible for dropping it


# ---- instructions ----

@dataclass(frozen=True)
class Const:
    dest: int
    value: int | bool | float | str
    typ: str


@dataclass(frozen=True)
class Copy:
    dest: int
    source: int
    site: int | None = None  # source AST node id for debugging locations (optional)


@dataclass(frozen=True)
class Alias:
    """Share `source`'s storage with `dest` without value copying (for mutation through places)."""
    dest: int
    source: int


@dataclass(frozen=True)
class Binary:
    dest: int
    op: str
    left: int
    right: int
    typ: str
    site: int | None = None  # source AST node id for diagnostics (optional)


@dataclass(frozen=True)
class Unary:
    dest: int
    op: str
    operand: int
    typ: str
    site: int | None = None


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
    site: int | None = None


@dataclass(frozen=True)
class Call:
    dest: int | None
    callee: str
    args: tuple[int, ...]
    return_type: str | None
    # `(argument index, caller local)` pairs: after a normal return, copy the final value of the
    # callee's inout parameter back into the caller's mutable local.
    inout: tuple[tuple[int, int], ...] = ()
    site: int | None = None  # source call node id for contract obligation facts (optional)


@dataclass(frozen=True)
class Intrinsic:
    """A pure numeric method/operation such as `sqrt`, `abs`, `min`, `max`, `popcnt` or `is_nan`."""
    dest: int
    name: str
    args: tuple[int, ...]
    operand_typ: str
    result_typ: str
    site: int | None = None  # source AST node id for diagnostics (optional)


@dataclass(frozen=True)
class Move:
    """Transfer the value of `source` into `dest`, leaving `source` empty."""
    dest: int
    source: int
    site: int | None = None  # source AST node id for debugging locations (optional)


@dataclass(frozen=True)
class Drop:
    """Destroy the owned value held by `local` (a no-op when it is already empty)."""
    local: int


@dataclass(frozen=True)
class Forget:
    """Clear `local` without running destructors (its parts were handled individually)."""
    local: int


@dataclass(frozen=True)
class MakeStruct:
    dest: int
    typ: str
    fields: tuple[int, ...]


@dataclass(frozen=True)
class MakeEnum:
    dest: int
    typ: str
    variant: int
    fields: tuple[int, ...]


@dataclass(frozen=True)
class MakeTuple:
    dest: int
    typ: str
    items: tuple[int, ...]


@dataclass(frozen=True)
class GetField:
    dest: int
    obj: int
    typ: str
    field: int
    alias: bool = False


@dataclass(frozen=True)
class GetTuple:
    dest: int
    obj: int
    index: int
    alias: bool = False


@dataclass(frozen=True)
class EnumTest:
    dest: int
    obj: int
    typ: str
    variant: int


@dataclass(frozen=True)
class GetVariantField:
    dest: int
    obj: int
    typ: str
    variant: int
    field: int


@dataclass(frozen=True)
class ReleaseVariant:
    """Consume an enum local, destroying active-variant fields not listed in `keep`."""
    local: int
    typ: str
    variant: int
    keep: tuple[int, ...] = ()


@dataclass(frozen=True)
class TextLength:
    dest: int
    source: int
    operand_typ: str


@dataclass(frozen=True)
class TextEqual:
    dest: int
    left: int
    right: int


@dataclass(frozen=True)
class TextConvert:
    dest: int
    source: int
    from_typ: str
    to_typ: str


@dataclass(frozen=True)
class Builtin:
    """A collection/text/library operation; `kind` names the operation handled by mir/builtins.py."""
    dest: int | None
    kind: str
    args: tuple[int, ...]
    result_typ: str | None
    has_receiver: bool = False
    moved: tuple[int, ...] = ()  # argument indices whose owned local is consumed by the operation
    meta: tuple[tuple[str, object], ...] = ()


@dataclass(frozen=True)
class FnRef:
    dest: int
    callee: str
    typ: str


@dataclass(frozen=True)
class Invoke:
    dest: int | None
    func: int
    args: tuple[int, ...]
    return_type: str | None
    site: int | None = None  # source Call node id for diagnostics/evidence (optional)


Instruction = (
    Const | Copy | Alias | Binary | Unary | Compare | Cast | Call | Intrinsic | Move | Drop | Forget |
    MakeStruct | MakeEnum | MakeTuple | GetField | GetTuple | EnumTest | GetVariantField |
    ReleaseVariant | TextLength | TextEqual | TextConvert | Builtin | FnRef | Invoke
)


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
    site: int | None = None  # source ReturnStmt/tail expression node id for debug locations


@dataclass(frozen=True)
class Unreachable:
    """No dynamic path reaches this block (used for dead join blocks)."""


@dataclass(frozen=True)
class Trap:
    """A deliberate runtime stop reached on purpose (failed contract, impossible match arm, ...)."""
    reason: str = "trap"
    site: int | None = None
    obligation_id: str | None = None


@dataclass(frozen=True)
class TrapText:
    """`panic(text)`: a deliberate stop whose message is the text value held in `value`."""
    value: int
    site: int | None = None  # source AST node id for diagnostics (optional)


Terminator = Jump | Branch | Return | Unreachable | Trap | TrapText


@dataclass(frozen=True)
class Block:
    label: str
    instructions: tuple[Instruction, ...]
    terminator: Terminator


@dataclass(frozen=True)
class StructDef:
    name: str
    fields: tuple[tuple[str, str], ...]
    drop: str | None = None


@dataclass(frozen=True)
class EnumDef:
    name: str
    variants: tuple[tuple[str, tuple[str, ...]], ...]


@dataclass(frozen=True)
class MirSignature:
    """The callable surface of a function, independent of whether its body is lowered."""
    name: str
    params: tuple[int, ...]
    return_type: str | None
    locals: tuple[Local, ...]
    param_modes: tuple[str, ...] = ()

    def local_map(self) -> dict[int, Local]:
        return {loc.id: loc for loc in self.locals}


@dataclass(frozen=True)
class MirFunction:
    name: str
    params: tuple[int, ...]
    return_type: str | None
    locals: tuple[Local, ...]
    blocks: tuple[Block, ...]
    entry: str
    source_node: int | None = None
    # One of "read", "inout" or "" per parameter (empty tuple for manually built test functions).
    param_modes: tuple[str, ...] = ()
    # Per-function map: source Index node id -> evidence facts. Instructions keep only a
    # `check_site` metadata link to this table instead of copying the AST into every instruction.
    check_evidence: tuple[tuple[int, tuple[tuple[str, object], ...]], ...] = ()

    def block_map(self) -> dict[str, Block]:
        return {b.label: b for b in self.blocks}

    def local_map(self) -> dict[int, Local]:
        return {loc.id: loc for loc in self.locals}


def param_modes_of(fn: MirFunction | MirSignature) -> tuple[str, ...]:
    """Effective parameter modes: explicit `param_modes`, or mutable params as inout for hand-built MIR."""
    if len(fn.param_modes) == len(fn.params):
        return fn.param_modes
    locals_by_id = {loc.id: loc for loc in fn.locals}
    return tuple("inout" if pid in locals_by_id and locals_by_id[pid].mutable else "" for pid in fn.params)


@dataclass(frozen=True)
class MirProgram:
    functions: tuple[MirFunction, ...]
    structs: tuple[StructDef, ...] = ()
    enums: tuple[EnumDef, ...] = ()
    owning: frozenset[str] = frozenset()

    def type_table(self):
        from mir.aggregates import TypeTable
        return TypeTable(self.structs, self.enums, self.owning)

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
