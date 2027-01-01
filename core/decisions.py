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

from core.tree import Node

DECISION_RULE_VERSION = 1


def _hash(text: str, size: int = 6) -> str:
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
    return f"{function}|require|{index}|{_hash(text)}|{slot}"


def bounds_id(function: str, slot: str, text: str) -> str:
    return f"{function}|bounds|{slot}|{_hash(text)}"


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

BOUNDS_REASONS = {
    "debug_profile": "profile debug keeps every bounds check",
    "kept_unproven": "no proof is recorded for this index; the runtime check is kept",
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


class DecisionLog:
    """Collects decisions from the actual lowering; repeated paths are merged conservatively."""

    def __init__(self) -> None:
        self._by_id: dict[str, dict] = {}
        self._seen: dict[str, list[tuple[str, str, str, dict]]] = {}

    def record(self, identity: str, kind: str, function: str, line: int, text: str,
               outcome: str, reason: str, *, evidence: dict | None = None,
               dependencies: tuple[str, ...] = ()) -> None:
        meanings = REQUIRE_REASONS if kind == "require" else BOUNDS_REASONS
        explanation = meanings.get(reason, reason)
        entry = self._by_id.get(identity)
        if entry is None:
            entry = {
                "id": identity, "kind": kind, "function": function, "line": line, "text": text,
                "outcome": outcome, "reason": reason, "explanation": explanation,
                "evidence": {}, "dependencies": [],
            }
            self._by_id[identity] = entry
            self._seen[identity] = []
        self._seen[identity].append((outcome, reason, explanation, dict(evidence or {})))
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
    return {"line": entry.get("line"), "outcome": entry.get("outcome"), "reason": entry.get("reason"),
            "explanation": entry.get("explanation"), "proof": _proof_state(entry)}


_REQUIRE_NOT_PROVEN = frozenset({
    "unproven_call_site", "address_taken_indirect_call", "entry_point_main",
    "library_export_public", "export_c_entry",
})


def _proof_state(entry: dict) -> str:
    """Whether the evidence/proof still exists, independently of whether this build emits a check."""
    if entry.get("kind") == "bounds":
        rule = str(entry.get("evidence", {}).get("sema_rule", ""))
        return "proven" if rule and rule != "none" else "unproven"
    reason = entry.get("reason", "")
    if reason in ("proven_at_all_callers", "no_unproven_callers"):
        return "proven"
    if reason in _REQUIRE_NOT_PROVEN:
        return "unproven"
    # debug/release policy, --fast and entry options do not evaluate caller proofs; do not
    # turn "not checked here" into either "proven" or "unproven".
    return "not_evaluated"


def compare_reports(before: dict, after: dict) -> dict:
    """Compare two decision reports by stable identity without promoting uncertainty to proof."""
    old = {entry["id"]: entry for entry in before.get("checks", ())}
    new = {entry["id"]: entry for entry in after.get("checks", ())}
    changes = []
    unchanged = 0
    for identity in sorted(set(old) & set(new)):
        a, b = old[identity], new[identity]
        if (a.get("outcome"), a.get("reason")) == (b.get("outcome"), b.get("reason")):
            unchanged += 1
            continue
        ao, bo = a.get("outcome"), b.get("outcome")
        ar, br = a.get("reason"), b.get("reason")
        pa, pb = _proof_state(a), _proof_state(b)
        config_involved = ar in CONFIG_REASONS or br in CONFIG_REASONS
        if pa == "proven" and pb == "unproven":
            if bo == "conditional_fast_path":
                classification = "proof_lost_on_fast_path"
                detail = "the proof no longer holds on the fast path; a fallback check remains"
            else:
                classification = "proof_lost"
                detail = "a proof that existed before no longer holds; the run-time check is kept again"
        elif pa == "unproven" and pb == "proven":
            classification = "proof_gained"
            detail = "a proof now exists where the previous build had none"
        elif pa == "proven" and pb == "proven":
            if ao == "removed" and bo == "removed":
                classification = "proof_source_changed" if ar != br else "decision_changed"
                detail = ("the check stays removed, but a different proof rule justifies it"
                          if ar != br else "both builds remove the check for the same proof")
            elif ao != bo and (config_involved or "debug_profile" in (ar, br)):
                classification = "configuration_changed"
                detail = ("the proof is unchanged; only the build policy decides whether the check is kept "
                          "(for example debug keeps all checks, release omits proven checks)")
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
            elif ao == bo:
                classification = "reason_changed"
                detail = "the same removal/keeping outcome has a different reason"
            else:
                classification = "decision_changed"
                detail = "the build changed what it does with this check"
        else:
            # unproven on both sides, or unproven on one and not evaluated on the other.
            if ao == "kept" and bo == "removed" and br in CONFIG_REASONS:
                classification = "disabled_by_configuration"
                detail = "the check is omitted because of the build configuration, not because a proof was found"
            elif ao == "removed" and bo == "kept" and ar in CONFIG_REASONS:
                classification = "enabled_by_configuration"
                detail = "the check is kept because of the build configuration"
            elif ao == "removed" and bo == "removed" and (ar in PROVEN_REASONS and br in PROVEN_REASONS):
                classification = "proof_source_changed"
                detail = "the check stays removed, but a different proof rule justifies it"
            elif (ar in CONFIG_REASONS) != (br in CONFIG_REASONS) and ao == bo == "removed":
                classification = "configuration_changed"
                detail = "whether the check is omitted because of configuration changed"
            elif ao == bo:
                classification = "reason_changed"
                detail = "the same removal/keeping outcome has a different reason"
            else:
                classification = "decision_changed"
                detail = "the build changed what it does with this check"
        changes.append({
            "id": identity, "function": a.get("function"), "kind": a.get("kind"),
            "line": b.get("line", a.get("line")), "text": b.get("text", a.get("text")),
            "classification": classification, "detail": detail,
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
