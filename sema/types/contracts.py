"""Contract spec pass helpers: requires/ensure validation, contract_hash."""
from __future__ import annotations

import json

from core.tree import Function, canonical_json
from sema.facts.analysis import find_finite_slice_params


def check_contract_clauses(checker, fn: Function, scopes, ens_scopes) -> tuple[str, ...]:
    """Type-check requires/ensure clauses; returns finite-slice precondition result."""
    now, given = checker.now, [p.node_id for p in fn.params]
    mutable = {decl: now.mutable[decl] for decl in given}
    now.mutable.update(dict.fromkeys(given, False))  # a contract only looks at them
    now.contract = "require"
    for clause in fn.requires:
        checker.check_expr(clause, scopes, expected="bool")
    finite_slice_params = find_finite_slice_params(checker, fn)
    now.contract = "ensure"
    for clause in fn.ensures:
        checker.check_expr(clause, ens_scopes, expected="bool")
    now.contract = ""
    now.mutable.update(mutable)
    return finite_slice_params


def written_mode(p) -> str:
    return "inout" if p.mode == "inout" else ""


def compute_contract_hash(fn: Function) -> str:
    payload = {
        "name": fn.name,
        "params": [{"mode": written_mode(p), "name": p.name, "type": p.type} for p in fn.params],
        "return_type": fn.return_type,
        "attributes": [{"name": a.name, "args": [[k, v] for k, v in a.args]} for a in fn.attributes],
        "requires": [canonical_json(c) for c in fn.requires],
        "ensures": [canonical_json(c) for c in fn.ensures],
        "uses": sorted(fn.uses or ()),
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    import hashlib  # brings all of OpenSSL
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()
