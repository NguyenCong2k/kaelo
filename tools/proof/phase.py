"""Explicit, restorable execution context for the symbolic proof walk.

The prover has several modes that used to be separate ad-hoc attributes on `_Walk`
(`_pw_target`, `_red_target`, `_active_reds`, contract modes, temporary flags).  They
are collected here so callers enter and leave a phase through one checked scope, and
float facts live in their own container instead of on the walker itself.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Literal


@dataclass(frozen=True)
class Pointwise1D:
    """A pointwise map `dst[i] = f(i)` over `0..n`."""
    dst_decl: int
    loop_decl: int
    pw_key: tuple


@dataclass(frozen=True)
class PointwiseStrided:
    """A pointwise map writing `dst[k*i + r]` for `r in 0..k`."""
    dst_decl: int
    loop_decl: int
    stride: int
    pw_prefix: tuple


@dataclass(frozen=True)
class Pointwise2D:
    """A pointwise map over a row-major 2D index."""
    dst_decl: int
    i_decl: int
    j_decl: int
    cols_expr: Any
    locals_in: frozenset
    pw_key: tuple


PointwiseTarget = Pointwise1D | PointwiseStrided | Pointwise2D


@dataclass
class ReductionTarget:
    """The accumulator shape while a reduction body is summarized."""
    acc_decl: int
    op: str
    acc_typ: str
    red_key: tuple
    hit_key: tuple
    multi: bool = False


@dataclass
class WalkPhase:
    """Mutable phase fields of one `_Walk`; changed only through `_Walk.phase_scope`."""
    pointwise: PointwiseTarget | None = None
    reduction: ReductionTarget | None = None
    active_reds: tuple = ()
    contract: Literal["shown", "trusted"] | None = None
    computed: bool = False
    at_one: bool = False
    fuel_hit: bool = False


@dataclass
class FloatFacts:
    """Facts learned while following float expressions and summaries."""
    preds: dict[tuple, tuple] = field(default_factory=dict)       # formula -> ("cmp", op, a, b) or ("pred", kind, a)
    diffs: dict[tuple[tuple, tuple], float] = field(default_factory=dict)  # (expr_a, expr_b) -> certified |a - b| <= eps
