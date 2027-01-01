"""Canonical evidence/certificate shape shared by reports and verifiers.

A check record carries one evidence object per obligation with three separate
axes kept explicit: what the source/prover claimed (``sema_proof``), whether
the independent MIR checker certified it (``mir_certificate``), and what this
build decided (``outcome``/``reason``).  Additional report fields required by
the Phase 6 RFC live here: ``rule``/``rule_version``, ``assumptions``,
``dependencies``, ``source_span`` and ``scope``.

Existing bound certificates use flat ``key -> value`` fact dicts so they stay
JSON-serializable and hashable; ``Evidence`` is the canonical normal form used
when recording decisions and comparing builds.
"""
from __future__ import annotations

from dataclasses import dataclass

RULE_VERSIONS = {
    "require_plan": 1,
    "ensure_plan": 1,
    "bounds_check": 1,
    "loop_range_bounds": 1,
}

# Unified categories covered by Evidence records (Phase 6): contracts,
# bounds, arithmetic guards and null/slice guards all use the same canonical
# record and versioned checks instead of ad-hoc per-check descriptions.
EVIDENCE_KINDS = frozenset({
    "require", "ensure", "bounds", "overflow", "shift", "div",
    "null_guard", "slice_guard",
})
EVIDENCE_RULE_KINDS = {
    "loop_range_bounds": "bounds",
    "const_arith_safe": "overflow/shift/div",
    "fnref_nonnull": "null_guard",
    "const_slice_guard": "slice_guard",
}

PROOF_STATES = frozenset({"proven", "sema_only", "unproven", "not_evaluated"})
CERTIFICATE_STATES = frozenset({"certified", "not_certified", "not_applicable"})
SCOPES = frozenset({"function", "loop", "branch"})


def rule_version_for(rule: str, version: int | None = None) -> int:
    if version is not None:
        return int(version)
    return int(RULE_VERSIONS.get(rule, 1))


@dataclass(frozen=True)
class Evidence:
    """Normalised evidence for one check/obligation."""

    kind: str
    status: str                       # proven_sema / unproven / not_evaluated
    rule: str = "none"
    rule_version: int = 0
    assumptions: tuple[str, ...] = ()
    dependencies: tuple[str, ...] = ()
    source_span: tuple[tuple[str, object], ...] = ()
    scope: str = "function"
    facts: tuple[tuple[str, object], ...] = ()

    def facts_dict(self) -> dict[str, object]:
        return dict(self.facts)

    def span_dict(self) -> dict[str, object]:
        return dict(self.source_span)

    def to_report(self) -> dict[str, object]:
        return {
            "status": self.status,
            "rule": self.rule,
            "rule_version": self.rule_version,
            "assumptions": list(self.assumptions),
            "dependencies": list(self.dependencies),
            "source_span": self.span_dict(),
            "scope": self.scope,
            "facts": self.facts_dict(),
        }


def span(function: str, line: int | None, text: str) -> tuple[tuple[str, object], ...]:
    return (("function", function), ("line", line), ("text", text))


def assumptions_from_facts(facts: dict[str, object] | None) -> tuple[str, ...]:
    """Deterministic human/machine-readable assumptions for a certificate."""
    if not facts:
        return ()
    out = []
    for key in sorted(facts):
        if key in ("status", "rule", "rule_version"):
            continue
        out.append(f"{key}={facts[key]}")
    return tuple(out)
