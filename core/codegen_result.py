"""Mutable outputs produced by code generation; `TypedProgram` remains read-only after sema."""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


@dataclass
class CodegenResult:
    glue: dict = field(default_factory=dict)
    literals: list[str] = field(default_factory=list)
    constant_lists: dict = field(default_factory=dict)
    symbol_uses: dict = field(default_factory=dict)
    outlined: dict[str, str] = field(default_factory=dict)
    debug_info: Any = None
    card: Any = None
    runtime_object: str | None = None
    decision_log: Any = None
    pilot: dict = field(default_factory=dict)
    pilot_vec_elems: set = field(default_factory=set)
