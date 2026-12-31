"""Stable identities for proof obligations, shared by check, diagnose and replace-fn.

Ensure obligation id:  caller|ensure|<occurrence among same text>|<contract text hash>
Call obligation id:   caller|call|<callee canonical>|<require clause index>|<contract text hash>|<structural slot>
The structural slot is a path through the AST fields from the function roots (requires, ensures, body), e.g.
`body/[2]/then_body/[0]/value/args/[1]`; it does not use line numbers or parser node ids, so formatting and line
moves do not change an identity. Each call site occupies its own AST slot (arguments of one expression included), so
sites with the same contract text are distinct. If an edit makes the slot mapping ambiguous, strict_losses refuses
conservatively instead of assuming a match.
"""
from __future__ import annotations

from hashlib import blake2b

from core.tree import Node


def _hash(text: str, size: int = 8) -> str:
    return blake2b(text.encode("utf-8", "surrogatepass"), digest_size=size).hexdigest()


def clause_slots(tf) -> dict[int, str]:
    """node_id -> structural slot string inside the function AST."""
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


class ClauseSlots:
    """Per-analysis memo of structural slot maps, keyed by the immutable function AST object.

    A replaced AST therefore gets a fresh map; no process-global cache survives a source edit or
    crosses between analyses.
    """
    def __init__(self):
        self._by_ast: dict[object, dict[int, str]] = {}

    def slots(self, tf) -> dict[int, str]:
        found = self._by_ast.get(tf.ast)
        if found is None:
            found = clause_slots(tf)
            self._by_ast[tf.ast] = found
        return found


def _require_index(typed, callee: str, require_id: int) -> int:
    target = typed.functions.get(callee)
    if target is not None:
        for i, clause in enumerate(target.ast.requires):
            if clause.node_id == require_id:
                return i
    return -1


def identity(typed, caller: str, kind: str, index: int, promise, *, slots: ClauseSlots | None = None) -> tuple[str, str, str]:
    """(obligation_id, group, slot) for one Promise of `caller` in a check report.

    `index` is the position of the promise in its list (ensures or calls); `kind` is "ensure" or "calls".
    For cached (bodiless) functions there is no call_site: calls fall back to a text-based id with an empty slot.
    """
    stored = getattr(promise, "obligation_id", "")
    if stored:
        return stored, getattr(promise, "obligation_group", ""), getattr(promise, "obligation_slot", "")
    text_hash = _hash(promise.text)
    if kind == "ensure":
        # Occurrence among same-text ensures, not the absolute list index: prepending a different ensure
        # must not change this promise's identity (e.g. replace-fn --strict --allow-contract-change).
        occurrence = 0
        target = typed.functions.get(caller) if typed is not None else None
        if target is not None:
            for j, text in enumerate(target.ensures):
                if _hash(text) == text_hash:
                    if j == index:
                        break
                    occurrence += 1
        group = f"{caller}|ensure|{occurrence}|{text_hash}"
        return group, group, ""
    site = getattr(promise, "call_site", None)
    if site is None:
        group = f"{caller}|call|?|{index}|{text_hash}"
        return group, group, ""
    callee = site.callee
    clause = 0 if callee == "*" else _require_index(typed, callee, site.require_id)
    group = f"{caller}|call|{callee}|{clause}|{text_hash}"
    tf = typed.functions.get(caller)
    table = slots.slots(tf) if tf is not None and slots is not None else (clause_slots(tf) if tf is not None else {})
    slot = table.get(site.node_id, "")
    return (f"{group}|{slot}" if slot else group), group, slot


def _proven(entry: dict) -> bool:
    return bool(entry.get("proven")) and entry.get("reason", "proven") == "proven"


def _group_of(entry: dict) -> str:
    group = entry.get("obligation_group")
    if group:
        return group
    oid = entry.get("obligation_id") or entry.get("text", "")
    return oid.rsplit("|", 1)[0] if "|" in oid else oid


def _describe(name: str, kind: str, entry: dict) -> tuple[str, str, str]:
    return name, kind, entry.get("text", "")


def strict_losses(before: dict, after: dict) -> list[tuple[str, str, str]]:
    """Proven obligations of `before` that are no longer proven in `after`.

    Ensure clauses are matched by obligation_id (function, index, text hash).
    Call obligations are grouped by (caller, callee, clause, text hash). Within a group, exact structural slots
    are matched first; a matched slot must still be proven. Unmatched old proofs are only accepted when every
    unmatched new obligation in the same group is proven or there is none (a legitimate deletion). If an unmatched
    new obligation is unproven, the mapping is ambiguous and every unmatched old proof in that group is reported
    as lost (conservative: never silently accept a suspicious mapping).
    """
    after_entries: dict[tuple[str, str], list[dict]] = {}
    for fn in after.get("functions", ()):
        for kind in ("ensure", "calls"):
            after_entries.setdefault((fn["name"], kind), []).extend(fn.get(kind, ()))
    lost: list[tuple[str, str, str]] = []
    for fn in before.get("functions", ()):
        name = fn["name"]
        for kind in ("ensure", "calls"):
            old = fn.get(kind, ())
            new = after_entries.get((name, kind), [])
            if kind == "ensure":
                new_by_id = {e.get("obligation_id"): e for e in new if e.get("obligation_id")}
                for e in old:
                    if not _proven(e):
                        continue
                    match = new_by_id.get(e.get("obligation_id"))
                    if match is None or not _proven(match):
                        lost.append(_describe(name, kind, e))
                continue
            olds_by_group: dict[str, list[dict]] = {}
            news_by_group: dict[str, list[dict]] = {}
            for e in old:
                olds_by_group.setdefault(_group_of(e), []).append(e)
            for e in new:
                news_by_group.setdefault(_group_of(e), []).append(e)
            for group, olds in olds_by_group.items():
                news = news_by_group.get(group, [])
                claimed: set[int] = set()
                unmatched_old: list[dict] = []
                for e in olds:
                    if not _proven(e):
                        continue
                    oid = e.get("obligation_id")
                    match = next((i for i, n in enumerate(news) if i not in claimed and n.get("obligation_id") == oid and (n.get("obligation_slot", "") == e.get("obligation_slot", ""))), None)
                    if match is not None:
                        claimed.add(match)
                        if not _proven(news[match]):
                            lost.append(_describe(name, kind, e))
                    else:
                        unmatched_old.append(e)
                if not unmatched_old:
                    continue
                unmatched_new = [n for i, n in enumerate(news) if i not in claimed]
                suspicious = [n for n in unmatched_new if not _proven(n)]
                if suspicious:
                    # Conservative: an edited, moved or re-ordered call left an old proof unmatched while some
                    # obligation at a new slot is unproven. Refuse and name the unproven obligation too.
                    for e in unmatched_old:
                        lost.append(_describe(name, kind, e))
                # Otherwise the old calls were deleted or moved into slots that are all proven: no proof lost.
    return lost


def describe_loss(entry: tuple[str, str, str]) -> str:
    name, kind, text = entry
    return f"{name} ({kind}: {text})"
