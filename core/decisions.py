"""Stable identities and per-build records for check decisions.

Two questions are kept apart:
  * what the program requires (a stable obligation id built from the function name,
    structural AST slot and source text hash);
  * what a particular build did about it (kept at run time, removed because a rule proved
    it, hoisted before a loop with a fallback, or omitted by a build option).

The records live only in build outputs (`CodegenResult`, `made`, `.cert.json`), never on
sealed sema data.  Comparisons refuse to guess when identities do not line up.
"""
from __future__ import annotations

from hashlib import blake2b

from core.evidence import assumptions_from_facts, rule_version_for, span
from core.tree import Node

DECISION_RULE_VERSION = 1


def short_hash(text: str, size: int = 6) -> str:
    return blake2b(text.encode("utf-8", "surrogatepass"), digest_size=size).hexdigest()


def structural_slots(tf) -> dict[int, str]:
    """node_id -> structural slot string inside the function AST (the same map used by obligations)."""
    found: dict[int, str] = {}

    def visit_node(node: Node, path: tuple[str, ...]) -> None:
        key = "/".join(path)
        found.setdefault(node.node_id, key)
        for part in node.PARTS:
            value = getattr(node, part, None)
            if value is not None:
                visit_value(value, (*path, part))

    def visit_value(value, path: tuple[str, ...]) -> None:
        if isinstance(value, Node):
            visit_node(value, path)
        elif isinstance(value, (tuple, list)):
            for i, item in enumerate(value):
                visit_value(item, (*path, f"[{i}]"))

    for root in ("requires", "ensures", "body"):
        value = getattr(tf.ast, root, None)
        if value is not None:
            visit_value(value, (root,))
    return found


def require_id(function: str, index: int, text: str, slot: str) -> str:
    return f"{function}|require|{index}|{short_hash(text)}|{slot}|v{DECISION_RULE_VERSION}"


def bounds_id(function: str, slot: str, text: str) -> str:
    return f"{function}|bounds|{slot}|{short_hash(text)}|v{DECISION_RULE_VERSION}"


def ensure_id(function: str, occurrence: int, text: str) -> str:
    """Stable ensure id: occurrence among same-text ensures (prepending a different ensure keeps it)."""
    return f"{function}|ensure|{occurrence}|{short_hash(text)}|v{DECISION_RULE_VERSION}"


# Human explanations for built builds; the code strings are the stable part.
REQUIRE_REASONS = {
    "debug_profile": "profile debug keeps every contract check",
    "export_c_entry_check": "entry check kept for callers of an exported C function",
    "fast_mode_no_proofs": "built with --fast, so call-site proofs are not trusted",
    "entry_point_main": "an entry point cannot rely on a caller proof",
    "address_taken_indirect_call": "the function is referenced indirectly, so callers are unknown",
    "library_export_public": "a public library function may be called from outside",
    "export_c_entry": "an exported C entry may be called from C",
    "unproven_call_site": "at least one call site does not prove this requirement",
    "kept_configured": "the build configuration keeps this requirement checked",
    "release_profile_default": "release builds omit entry contract checks unless --keep-contracts is used",
    "unchecked_entry_config": "configured to omit entry checks for C callers (--unchecked-entry)",
    "proven_at_all_callers": "every call site proves this requirement",
    "no_unproven_callers": "no call site leaves this requirement unproven",
}

ENSURE_REASONS = {
    "debug_profile": "profile debug keeps every postcondition check",
    "kept_ensure": "a postcondition is kept in this build (--keep-contracts / proven-only policy)",
    "fast_mode_no_proofs": "built with --fast, so postcondition proofs are not trusted",
    "release_profile_default": "release builds omit postcondition checks unless --keep-contracts is used",
    "proven_postcondition": "the postcondition was proven from the function body and omitted",
    "unproven_postcondition": "the postcondition is kept because it was not proven",
    "disabled_by_configuration": "the postcondition check is omitted by the build configuration",
}

BOUNDS_REASONS = {
    "debug_profile": "profile debug keeps every bounds check",
    "kept_unproven": "no proof is recorded for this index; the runtime check is kept",
    "kept_builtin_guard": "no proof is recorded for this builtin bounds guard; the runtime check is kept",
    "kept_loop_fallback": "the per-iteration fallback check is kept when the loop precheck fails",
    "kept_mixed": "different lowering paths kept this check; it is treated as kept",
    "sema_bounds_proven": "sema proved the index within the sequence length",
    "loop_hoist_precheck": "the check is asked before the loop; the fast path omits it",
    "loop_static_fixed_array": "fixed array bounds from the loop analysis make the check unnecessary",
    "cleared_by_loop_analysis": "loop analysis proved the check unnecessary on the fast path",
    "hoisted_with_fallback": "the fast path omits the check after a pre-loop check; the fallback keeps it",
    "mixed_removed": "different lowering paths removed this check; no single rule explains all of them",
}

PROVEN_REASONS = frozenset({
    "proven_at_all_callers", "no_unproven_callers", "sema_bounds_proven",
    "loop_hoist_precheck", "loop_static_fixed_array", "cleared_by_loop_analysis",
})

CONFIG_REASONS = frozenset({
    "debug_profile", "release_profile_default", "unchecked_entry_config",
    "export_c_entry_check", "fast_mode_no_proofs", "entry_point_main",
    "address_taken_indirect_call", "library_export_public", "export_c_entry",
    "kept_configured",
})

POLICY_REASONS = CONFIG_REASONS | frozenset({
    "kept_ensure", "proven_postcondition", "unproven_postcondition", "disabled_by_configuration",
})


def raw_proof_reason(proven: bool, reason: str | None = None) -> str:
    """The prover's reason code, kept verbatim for reports and comparisons."""
    return reason or ("proven" if proven else "not_proven")


def has_content_proof(proven: bool, reason: str | None = None) -> bool:
    """Whether the result is a substantive proof rather than only a vacuous truth.

    A function that always stops/panics or whose requires contradict proves an ensure with
    no counterexample but no useful result either; obligations.py uses the same criterion.
    """
    return bool(proven) and raw_proof_reason(proven, reason) == "proven"


def proof_state_from(proven: bool, reason: str | None = None) -> str:
    if not proven:
        return "unproven"
    return "proven" if has_content_proof(proven, reason) else "vacuous"


DECISION_STATUSES = frozenset({
    "kept", "removed", "hoisted", "conditional_fast_path", "disabled_by_configuration",
})
_HOIST_REASONS = frozenset({"loop_hoist_precheck", "loop_static_fixed_array", "cleared_by_loop_analysis"})


def decision_status(entry: dict) -> str:
    """Normalize one recorded decision to its public status without changing outcome/reason."""
    outcome, reason = entry.get("outcome"), entry.get("reason", "")
    if outcome == "conditional_fast_path":
        return "conditional_fast_path"
    if outcome == "removed":
        if reason in _HOIST_REASONS:
            return "hoisted"
        if reason in CONFIG_REASONS or reason == "disabled_by_configuration":
            return "disabled_by_configuration"
        return "removed"
    return "kept" if outcome == "kept" else str(outcome)


class DecisionLog:
    """Collects decisions from the actual lowering; repeated paths are merged conservatively."""

    def __init__(self) -> None:
        self._by_id: dict[str, dict] = {}
        self._seen: dict[str, list[tuple[str, str, str, dict]]] = {}

    def record(self, identity: str, kind: str, function: str, line: int, text: str,
               outcome: str, reason: str, *, evidence: dict | None = None,
               dependencies: tuple[str, ...] = (), sema_proof: str | None = None,
               mir_certificate: str | None = None, proof: str | None = None,
               proof_reason: str | None = None,
               rule: str | None = None, rule_version: int | None = None,
               assumptions: tuple[str, ...] | None = None,
               source_span: dict | None = None, scope: str | None = None) -> None:
        meanings = (REQUIRE_REASONS if kind == "require"
                    else ENSURE_REASONS if kind == "ensure" else BOUNDS_REASONS)
        explanation = meanings.get(reason, reason)
        entry = self._by_id.get(identity)
        evidence = dict(evidence or {})
        if sema_proof is None:
            sema_proof = _derive_sema_proof(kind, reason, evidence)
        if mir_certificate is None:
            mir_certificate = "not_applicable"
        if proof is None:
            proof = _derive_proof(kind, sema_proof, mir_certificate)
        raw_rule = evidence.get("sema_rule")
        if rule is None:
            rule = (str(raw_rule) if kind == "bounds" and raw_rule and raw_rule != "none"
                    else ("bounds_check" if kind == "bounds"
                          else "ensure_plan" if kind == "ensure" else "require_plan"))
        if rule_version is None:
            raw_version = evidence.get("sema_rule_version")
            rule_version = rule_version_for(
                rule, int(raw_version) if isinstance(raw_version, int) else None)
        if assumptions is None:
            config_keys = {"profile", "keep_contracts", "check_entry_contracts", "checked_build"}
            assumptions = assumptions_from_facts(
                {k: v for k, v in evidence.items() if k not in config_keys})
        if source_span is None:
            source_span = dict(span(function, line, text))
        if scope is None:
            if kind == "bounds" and evidence.get("sema_rule") == "loop_range_bounds":
                scope = "loop"
            elif kind == "bounds" and (evidence.get("clear_plan") or evidence.get("in_clear_plan")):
                scope = "loop"
            else:
                scope = "function"
        if entry is None:
            entry = {
                "id": identity, "obligation_id": identity,
                "kind": kind, "function": function, "line": line, "text": text,
                "sema_proof": sema_proof, "mir_certificate": mir_certificate, "proof": proof,
                **({"proof_reason": proof_reason} if proof_reason is not None else {}),
                "rule": str(rule), "rule_version": int(rule_version),
                "assumptions": list(assumptions), "scope": scope,
                "source_span": dict(source_span or {}),
                "outcome": outcome, "reason": reason, "explanation": explanation,
                "evidence": {}, "dependencies": [],
            }
            self._by_id[identity] = entry
            self._seen[identity] = []
        else:
            if proof_reason is not None:
                entry.setdefault("proof_reason", proof_reason)
            entry["assumptions"] = sorted(set(entry.get("assumptions", ())) | set(assumptions))
        self._seen[identity].append((outcome, reason, explanation, evidence))
        # Merge evidence deterministically; later identical keys keep the first value.
        for key, value in sorted((evidence or {}).items()):
            entry["evidence"].setdefault(key, value)
        for dep in dependencies:
            if dep not in entry["dependencies"]:
                entry["dependencies"].append(dep)
        self._settle(identity, entry)

    def _settle(self, identity: str, entry: dict) -> None:
        seen = self._seen[identity]
        outcomes = {item[0] for item in seen}
        if len(seen) == 1 or (len(outcomes) == 1 and len({item[1] for item in seen}) == 1):
            outcome, reason, explanation, _ = seen[0]
            entry.update(outcome=outcome, reason=reason, explanation=explanation)
            return
        if entry["kind"] == "bounds":
            fast_removed = [item for item in seen if item[0] == "removed"
                            and item[1] in ("loop_hoist_precheck", "cleared_by_loop_analysis", "loop_static_fixed_array")]
            kept = [item for item in seen if item[0] == "kept"]
            if fast_removed and kept:
                entry.update(outcome="conditional_fast_path", reason="hoisted_with_fallback",
                             explanation=BOUNDS_REASONS["hoisted_with_fallback"])
                entry["evidence"]["fast_path_reason"] = fast_removed[0][1]
                entry["evidence"]["fallback_reason"] = kept[0][1]
                return
            if kept:
                entry.update(outcome="kept", reason="kept_mixed", explanation=BOUNDS_REASONS["kept_mixed"])
                entry["evidence"]["paths"] = ",".join(sorted({item[1] for item in seen}))
                return
            entry.update(outcome="removed", reason="mixed_removed", explanation=BOUNDS_REASONS["mixed_removed"])
            entry["evidence"]["paths"] = ",".join(sorted({item[1] for item in seen}))
            return
        # A contract record reached along two paths with different outcomes: keep the safer one.
        kept = next((item for item in seen if item[0] == "kept"), None)
        if kept is not None:
            entry.update(outcome="kept", reason=kept[1], explanation=kept[2])
        else:
            outcome, reason, explanation, _ = seen[0]
            entry.update(outcome=outcome, reason=reason, explanation=explanation)

    def report(self, config) -> dict:
        checks = []
        for entry in sorted(self._by_id.values(),
                            key=lambda e: (e["function"], e["kind"], e["line"], e["text"], e["id"])):
            checks.append({
                **entry,
                "status": decision_status(entry),
                "evidence": {k: entry["evidence"][k] for k in sorted(entry["evidence"])},
                "dependencies": sorted(entry["dependencies"]),
            })
        return {
            "format": 1,
            "rule_version": DECISION_RULE_VERSION,
            "profile": config.profile,
            "config": {"keep_contracts": config.keep_contracts, "checked": config.checked},
            "checks": checks,
        }

    def records(self) -> tuple[dict, ...]:
        return tuple(self._by_id[key] for key in sorted(self._by_id))



def _summary(entry: dict | None) -> dict | None:
    if entry is None:
        return None
    return {"line": entry.get("line"), "status": entry.get("status", decision_status(entry)),
            "outcome": entry.get("outcome"), "reason": entry.get("reason"),
            "explanation": entry.get("explanation"),
            "sema_proof": entry.get("sema_proof"), "mir_certificate": entry.get("mir_certificate"),
            "proof": _proof_state(entry), "proof_reason": entry.get("proof_reason"),
            "rule": entry.get("rule"),
            "rule_version": entry.get("rule_version"), "scope": entry.get("scope"),
            "assumptions": entry.get("assumptions", []),
            "source_span": entry.get("source_span", {}),
            "dependencies": entry.get("dependencies", [])}


_REQUIRE_NOT_PROVEN = frozenset({
    "unproven_call_site", "address_taken_indirect_call", "entry_point_main",
    "library_export_public", "export_c_entry",
})


def _derive_sema_proof(kind: str, reason: str, evidence: dict) -> str:
    if kind == "bounds":
        rule = str(evidence.get("sema_rule", ""))
        return "proven" if rule and rule != "none" else "unproven"
    if reason in ("proven_at_all_callers", "no_unproven_callers"):
        return "proven"
    if reason in _REQUIRE_NOT_PROVEN or reason == "unproven_postcondition":
        return "unproven"
    return "not_evaluated"


def _derive_proof(kind: str, sema_proof: str, mir_certificate: str) -> str:
    """Effective proof available to this build's decision, kept separate from sema's claim."""
    if kind == "bounds":
        if mir_certificate == "certified":
            return "proven"
        if mir_certificate == "not_certified":
            return "sema_only" if sema_proof == "proven" else "unproven"
        # AST codegen path: MIR certification is not involved; the existing AST policy uses sema.
        return "proven" if sema_proof == "proven" else "unproven"
    return sema_proof


def _proof_state(entry: dict) -> str:
    """Whether the evidence/proof still exists, independently of whether this build emits a check."""
    stored = entry.get("proof")
    if stored:
        return stored
    if entry.get("kind") == "bounds":
        rule = str(entry.get("evidence", {}).get("sema_rule", ""))
        return "proven" if rule and rule != "none" else "unproven"
    return _derive_sema_proof("require", entry.get("reason", ""), entry.get("evidence", {}))


def _proof_data_missing(entry: dict) -> bool:
    """Old reports did not record the prover's reason for an ensure; never invent one."""
    return entry.get("kind") == "ensure" and (
        "proof" not in entry or entry.get("proof") is None
        or "proof_reason" not in entry or entry.get("proof_reason") is None)


_CONFIG_EVIDENCE_KEYS = frozenset({
    "plan_fast", "plan_keep_ensure", "plan_keep_contracts", "plan_profile",
})


def _sema_evidence(entry: dict) -> tuple:
    evidence = entry.get("evidence", {}) or {}
    return tuple(sorted((str(k), str(v)) for k, v in evidence.items()
                        if str(k).startswith(("sema_", "plan_"))
                        and str(k) not in _CONFIG_EVIDENCE_KEYS))


def _evidence_signature(entry: dict) -> tuple:
    """Evidence/proof facts independent of the codegen backend and build policy."""
    return (entry.get("sema_proof"), _sema_evidence(entry))


def _mir_applicable(entry: dict) -> bool:
    return entry.get("mir_certificate", "not_applicable") != "not_applicable"


def _proof_signature(entry: dict) -> tuple:
    return (_proof_state(entry), entry.get("mir_certificate"), entry.get("proof_reason"),
            _evidence_signature(entry))


def compare_reports(before: dict, after: dict) -> dict:
    """Compare two decision reports by stable identity without promoting uncertainty to proof.

    Three axes are kept apart: backend (AST fallback has ``mir_certificate =
    not_applicable``; MIR codegen is applicable), evidence (sema/plan facts and
    proof state) and policy (configuration reasons/outcomes).  Switching
    backends therefore never reports ``mir_certification_lost``/``gained``
    when one side did not run MIR certification at all.
    """
    old = {entry["id"]: entry for entry in before.get("checks", ())}
    new = {entry["id"]: entry for entry in after.get("checks", ())}
    changes = []
    unchanged = 0
    config_reasons = CONFIG_REASONS | {"debug_profile"}
    policy_reasons = POLICY_REASONS
    for identity in sorted(set(old) & set(new)):
        a, b = old[identity], new[identity]
        ao, bo = a.get("outcome"), b.get("outcome")
        ar, br = a.get("reason"), b.get("reason")
        pa, pb = _proof_state(a), _proof_state(b)
        ma, mb = a.get("mir_certificate", "not_applicable"), b.get("mir_certificate", "not_applicable")
        mir_a, mir_b = _mir_applicable(a), _mir_applicable(b)
        backend_changed = mir_a != mir_b
        evidence_changed = _evidence_signature(a) != _evidence_signature(b)
        policy_changed = (ao, ar) != (bo, br) and (ar in policy_reasons or br in policy_reasons)
        signature_changed = _proof_signature(a) != _proof_signature(b)
        missing_before = _proof_data_missing(a)
        missing_after = _proof_data_missing(b)
        if missing_before or missing_after:
            sides = " and ".join(side for side, missing in (("before", missing_before), ("after", missing_after)) if missing)
            changes.append({
                "id": identity, "function": a.get("function"), "kind": a.get("kind"),
                "line": b.get("line", a.get("line")), "text": b.get("text", a.get("text")),
                "classification": "proof_data_missing",
                "detail": f"the {sides} report has no proof_reason for this ensure (old format); "
                          "the proof justification cannot be compared without inventing one",
                "causes": ["evidence"],
                "before": _summary(a),
                "after": _summary(b),
            })
            continue
        # A check can be kept/removed by the same build policy while a proof quietly disappears
        # (for example Debug -> Debug changing `0..v.len` into `0..n`).  Proof state must be
        # compared before declaring a check unchanged.
        if (ao, ar) == (bo, br) and not signature_changed:
            unchanged += 1
            continue
        causes = []
        if backend_changed:
            causes.append("backend")
        if evidence_changed:
            causes.append("evidence")
        if policy_changed:
            causes.append("policy")
        config_involved = ar in policy_reasons or br in policy_reasons
        # Backend-only changes: the same sema evidence is emitted by the AST fallback
        # (MIR certificate not applicable) and by MIR codegen (certified/not_certified).
        if backend_changed and not evidence_changed and not policy_changed:
            classification = "backend_changed"
            detail = ("backend changed between AST fallback (mir_certificate=not_applicable) and MIR "
                      f"codegen ({ma} -> {mb}); the sema evidence is unchanged, so MIR certification "
                      "was neither lost nor gained")
        elif backend_changed and not evidence_changed and policy_changed:
            classification = "configuration_changed"
            detail = ("the build policy changed the outcome; the backend also changed between AST fallback "
                      "(MIR certificate not applicable) and MIR codegen, which is not a MIR certificate loss")
        elif pa == "proven" and pb in ("unproven", "vacuous"):
            if pb == "vacuous":
                classification = "proof_lost"
                detail = ("the substantive proof no longer holds; only a vacuous justification remains "
                          f"({b.get('proof_reason') or 'vacuous'})")
            elif bo == "conditional_fast_path":
                classification = "proof_lost_on_fast_path"
                detail = "the proof no longer holds on the fast path; a fallback check remains"
            else:
                classification = "proof_lost"
                detail = ("a proof that existed before no longer holds; the run-time check is kept"
                          if bo == "kept" else "a proof that existed before no longer holds")
        elif pa == "sema_only" and pb == "unproven":
            classification = "proof_lost"
            detail = "the sema proof claim no longer holds; the run-time check is kept"
        elif pa == "vacuous" and pb == "proven":
            classification = "proof_gained"
            detail = "a substantive proof now exists where the previous build had only a vacuous justification"
        elif pa == "vacuous" and pb in ("unproven", "sema_only"):
            classification = "proof_lost"
            detail = (f"the previous justification ({a.get('proof_reason') or 'vacuous'}) no longer holds; "
                      "no substantive proof remains")
        elif pa == "unproven" and pb == "vacuous":
            classification = "proof_source_changed"
            detail = (f"the postcondition is now only vacuously proven ({b.get('proof_reason') or 'vacuous'}); "
                      "this is not a substantive proof")
        elif pa == pb == "vacuous":
            if a.get("proof_reason") != b.get("proof_reason"):
                classification = "proof_source_changed"
                detail = (f"the vacuous justification changed from {a.get('proof_reason') or 'vacuous'} "
                          f"to {b.get('proof_reason') or 'vacuous'}")
            elif evidence_changed:
                classification = "proof_source_changed"
                detail = "the vacuous justification reason is unchanged, but its evidence changed"
            elif policy_changed:
                classification = "configuration_changed"
                detail = "the vacuous proof reason is unchanged; only the build policy changed"
            elif ao == bo:
                classification = "reason_changed"
                detail = "the vacuous justification is unchanged, but the decision reason differs"
            else:
                classification = "decision_changed"
                detail = "the build changed what it does with this check while the vacuous proof is unchanged"
        elif pa == "proven" and pb == "sema_only":
            if mir_a and mir_b:
                classification = "mir_certification_lost"
                detail = ("sema still claims a proof, but MIR no longer certifies it from the CFG; "
                          "the run-time check is kept")
            else:
                classification = "proof_source_changed"
                detail = ("the effective proof changed together with the backend/evidence; MIR "
                          "certification is not applicable on the AST side")
        elif pa == "sema_only" and pb == "proven":
            if mir_a and mir_b:
                classification = "mir_certification_gained"
                detail = "MIR now certifies the sema proof claim from the CFG"
            else:
                classification = "proof_source_changed"
                detail = ("the effective proof changed together with the backend/evidence; MIR "
                          "certification is not applicable on the AST side")
        elif pa == "unproven" and pb == "proven":
            classification = "proof_gained"
            detail = "a verified proof now exists where the previous build had none"
        elif pa == "unproven" and pb == "sema_only":
            classification = "sema_proof_gained_not_certified"
            detail = "sema now claims a proof, but MIR does not certify it; the run-time check is kept"
        elif pa == "proven" and pb == "proven":
            if evidence_changed and ar == br and ao == bo:
                classification = "proof_source_changed"
                detail = "the proof remains available, but its evidence changed"
            elif ao == "removed" and bo == "removed":
                if evidence_changed and ar != br:
                    classification = "proof_source_changed"
                    detail = "the check stays removed, but a different proof rule justifies it"
                elif policy_changed:
                    classification = "configuration_changed"
                    detail = "the proof is unchanged; only the build policy changed the reason"
                else:
                    classification = "decision_changed"
                    detail = "both builds remove the check for the same proof"
            elif ao != bo and (config_involved or "debug_profile" in (ar, br)):
                if evidence_changed:
                    classification = "proof_source_changed"
                    detail = ("the proof evidence changed together with the build policy; "
                              "the policy change does not hide the evidence change")
                else:
                    classification = "configuration_changed"
                    detail = ("the proof is unchanged; only the build policy decides whether the check is kept "
                              "(for example debug keeps all checks, release omits proven checks)")
            elif ao == bo and evidence_changed:
                classification = "proof_source_changed"
                detail = "the proof state is unchanged, but its evidence changed"
            elif ao == bo:
                classification = "reason_changed"
                detail = "the proof is unchanged and the same policy is used, but the reason text differs"
            else:
                classification = "decision_changed"
                detail = "the build changed what it does with this check while the proof is unchanged"
        elif {pa, pb} == {"proven", "not_evaluated"}:
            # Debug skips caller-proof planning (keeps every check) while release evaluates proofs.
            classification = "configuration_changed"
            detail = ("one build does not evaluate caller proofs by policy (debug); the other evaluates them; "
                      "evidence was not lost or newly created")
        elif {pa, pb} == {"vacuous", "not_evaluated"}:
            classification = "configuration_changed"
            detail = ("one build does not evaluate proofs by policy (debug); the other records a vacuous "
                      f"justification ({b.get('proof_reason') if pb == 'vacuous' else a.get('proof_reason')})")
        elif pa == pb == "not_evaluated":
            if ao == "kept" and bo == "removed" and br in CONFIG_REASONS:
                classification = "disabled_by_configuration"
                detail = "the check is omitted because of the build configuration, not because a proof was found"
            elif ao == "removed" and bo == "kept" and ar in CONFIG_REASONS:
                classification = "enabled_by_configuration"
                detail = "the check is kept because of the build configuration"
            elif ao == bo and (ar in CONFIG_REASONS or br in CONFIG_REASONS) and ar != br:
                classification = "configuration_changed"
                detail = "the build configuration changed which policy reason applies"
            elif evidence_changed:
                classification = "proof_source_changed"
                detail = "the proof status is unchanged, but the evidence details changed"
            elif ao == bo:
                classification = "reason_changed"
                detail = "the same removal/keeping outcome has a different reason"
            else:
                classification = "decision_changed"
                detail = "the build changed what it does with this check"
        else:
            # unproven/sema_only on both sides, or unproven on one and not evaluated on the other.
            if ao == "kept" and bo == "removed" and br in CONFIG_REASONS:
                classification = "disabled_by_configuration"
                detail = "the check is omitted because of the build configuration, not because a proof was found"
            elif ao == "removed" and bo == "kept" and ar in CONFIG_REASONS:
                classification = "enabled_by_configuration"
                detail = "the check is kept because of the build configuration"
            elif ao == "removed" and bo == "removed" and (ar in PROVEN_REASONS and br in PROVEN_REASONS) \
                    and (evidence_changed or ar != br):
                classification = "proof_source_changed"
                detail = "the check stays removed, but a different proof rule justifies it"
            elif (ar in CONFIG_REASONS) != (br in CONFIG_REASONS) and ao == bo == "removed":
                classification = "configuration_changed"
                detail = "whether the check is omitted because of configuration changed"
            elif policy_changed and not evidence_changed:
                classification = "configuration_changed"
                detail = "the proof state is unchanged; only the build policy changed whether the check is kept"
            elif evidence_changed:
                classification = "proof_source_changed"
                detail = "the proof status is unchanged, but the evidence details changed"
            elif ao == bo:
                classification = "reason_changed"
                detail = "the same removal/keeping outcome has a different reason"
            else:
                classification = "decision_changed"
                detail = "the build changed what it does with this check"
        changes.append({
            "id": identity, "function": a.get("function"), "kind": a.get("kind"),
            "line": b.get("line", a.get("line")), "text": b.get("text", a.get("text")),
            "classification": classification, "detail": detail, "causes": causes,
            "before": _summary(a), "after": _summary(b),
        })
    unmatched_before = [
        {"id": identity, "function": old[identity].get("function"), "kind": old[identity].get("kind"),
         "line": old[identity].get("line"), "text": old[identity].get("text"),
         "reason": old[identity].get("reason"), "note": "unmatched: no identity match in the new report"}
        for identity in sorted(set(old) - set(new))
    ]
    unmatched_after = [
        {"id": identity, "function": new[identity].get("function"), "kind": new[identity].get("kind"),
         "line": new[identity].get("line"), "text": new[identity].get("text"),
         "reason": new[identity].get("reason"), "note": "unmatched: no identity match in the old report"}
        for identity in sorted(set(new) - set(old))
    ]
    return {
        "format": 1,
        "rule_version": DECISION_RULE_VERSION,
        "matched": len(set(old) & set(new)),
        "unchanged": unchanged,
        "changes": changes,
        "unmatched_before": unmatched_before,
        "unmatched_after": unmatched_after,
    }
