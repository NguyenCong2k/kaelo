"""Facts derived from verified MIR (Phase 7).

The prover/reports consume a small, immutable view of MIR instead of
re-deriving contract sites, check evidence or call edges from the AST:
contract Traps carry stable ``obligation_id`` values from lowering, evidence
facts are already independently checked, and call instructions name their
callees directly.
"""
from __future__ import annotations

from dataclasses import dataclass

from mir.ir import Call, Invoke, Trap


@dataclass(frozen=True)
class ContractObligation:
    obligation_id: str
    kind: str          # "require" / "ensure" / "trap"
    reason: str
    site: int | None
    block: str


@dataclass(frozen=True)
class MirFacts:
    name: str
    params: tuple[int, ...]
    return_type: str | None
    blocks: int
    contracts: tuple[ContractObligation, ...]
    evidence_total: int
    evidence_proven: int
    evidence_unproven: int
    calls: tuple[str, ...]
    locals_by_type: tuple[tuple[str, int], ...]
    call_sites: tuple[tuple[str, int], ...] = ()  # (callee canonical, source Call node id)


def contract_obligations(fn) -> tuple[ContractObligation, ...]:
    out = []
    for block in fn.blocks:
        term = block.terminator
        if isinstance(term, Trap) and term.obligation_id:
            parts = term.obligation_id.split("|")
            kind = parts[1] if len(parts) > 1 else "trap"
            out.append(ContractObligation(term.obligation_id, kind, term.reason, term.site, block.label))
    return tuple(out)


def obligation_ids_by_site(facts: MirFacts) -> dict[tuple[str, int], str]:
    """Stable obligation ids from MIR facts, keyed by (kind, source clause node id)."""
    return {(ob.kind, ob.site): ob.obligation_id
            for ob in facts.contracts if ob.site is not None}


def function_facts(fn) -> MirFacts:
    evidence = {site: dict(pairs) for site, pairs in fn.check_evidence}
    proven = sum(1 for facts in evidence.values() if facts.get("status") == "proven_sema")
    calls = []
    call_sites = []
    for block in fn.blocks:
        for instr in block.instructions:
            if isinstance(instr, (Call, Invoke)):
                callee = getattr(instr, "callee", None)
                if callee:
                    calls.append(callee)
                    if getattr(instr, "site", None) is not None:
                        call_sites.append((callee, instr.site))
    counts: dict[str, int] = {}
    for loc in fn.locals:
        counts[loc.typ] = counts.get(loc.typ, 0) + 1
    return MirFacts(
        name=fn.name, params=tuple(fn.params), return_type=fn.return_type,
        blocks=len(fn.blocks), contracts=contract_obligations(fn),
        evidence_total=len(evidence), evidence_proven=proven,
        evidence_unproven=len(evidence) - proven, calls=tuple(calls),
        locals_by_type=tuple(sorted(counts.items())),
        call_sites=tuple(call_sites),
    )


def call_sites_by_site(facts: MirFacts) -> dict[int, str]:
    """MIR-observed direct call sites: source node id -> callee canonical."""
    return {site: callee for callee, site in facts.call_sites}
