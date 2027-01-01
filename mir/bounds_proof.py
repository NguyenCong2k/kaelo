"""Independent verifier for bounds-check evidence carried by MIR.

Evidence is only a claim.  Before a check may be omitted, this module checks the
certificate shape and re-derives the `loop_range_bounds` fact from the MIR CFG:
an unsigned loop counter initialised to 0 and only advanced by +1, a dominating
`counter < len` branch whose right side is the same sequence's length (or a length
proved equal by a dominating equality branch on stable sequences), the index
expression bounded by that counter (itself or a copy / `>>` / `&` / `/k` on it),
and no length-changing operation on the sequence in between.  If any step cannot
be checked, the claim is rejected (verifier) or downgraded to unproven (lowering).
"""
from __future__ import annotations

from core.types import slice_elem, vec_elem
from mir.ir import (
    Alias, Binary, Branch, Builtin, Call, Compare, Const, Copy, Invoke, Jump,
)

PROVEN_FACTS = frozenset({
    "status", "rule", "rule_version", "loop_var", "loop_range", "index_expr",
    "index_relation", "sequence", "length_relation",
})
UNPROVEN_FACTS = frozenset({"status", "rule", "reason"})
_SAFE_VEC_KINDS = frozenset({"lib_len", "__getitem", "__setitem", "__iter_item"})


def _writes(instr) -> set[int]:
    out: set[int] = set()
    dest = getattr(instr, "dest", None)
    if dest is not None:
        out.add(dest)
    if isinstance(instr, Call):
        out.update(lid for _i, lid in instr.inout)
    if isinstance(instr, Invoke):
        pass
    return out


def _successors(block) -> tuple[str, ...]:
    term = block.terminator
    if isinstance(term, Jump):
        return (term.target,)
    if isinstance(term, Branch):
        return (term.then_target, term.else_target)
    return ()


def _reachable(fn, start: str, skip: str | None = None) -> set[str]:
    blocks = fn.block_map()
    seen: set[str] = set()
    todo = [start]
    while todo:
        label = todo.pop()
        if label in seen or label == skip:
            continue
        seen.add(label)
        todo.extend(_successors(blocks[label]))
    return seen


def _dominators(fn, reachable: set[str]) -> dict[str, set[str]]:
    blocks = fn.block_map()
    preds: dict[str, set[str]] = {label: set() for label in blocks}
    for label in reachable:
        for target in _successors(blocks[label]):
            if target in preds:
                preds[target].add(label)
    dom = {label: (set(reachable) if label != fn.entry else {fn.entry}) for label in reachable}
    changed = True
    while changed:
        changed = False
        for label in reachable - {fn.entry}:
            incoming = [dom[p] for p in preds[label] if p in reachable]
            new = set.intersection(*incoming) if incoming else set()
            new.add(label)
            if new != dom[label]:
                dom[label] = new
                changed = True
    return dom


def _array_elem(typ: str | None) -> bool:
    return bool(typ) and typ.startswith("Array[")


def _is_sequence(typ: str | None) -> bool:
    return bool(typ) and (slice_elem(typ) is not None or vec_elem(typ) is not None or _array_elem(typ))


def _is_unsigned_usize(typ: str | None) -> bool:
    return typ == "usize"


def _shape_error(facts: dict[str, object]) -> str | None:
    status = facts.get("status")
    if status == "unproven":
        if set(facts) != UNPROVEN_FACTS or facts.get("rule") != "none" \
                or not isinstance(facts.get("reason"), str) or not facts.get("reason"):
            return "unproven evidence must have status=unproven, rule=none and a reason"
        return None
    if status != "proven_sema":
        return f"unknown evidence status {status!r}"
    if set(facts) != PROVEN_FACTS:
        missing = sorted(PROVEN_FACTS - set(facts))
        extra = sorted(set(facts) - PROVEN_FACTS)
        return f"proven evidence is not a complete certificate (missing {missing}, extra {extra})"
    if facts.get("rule") != "loop_range_bounds" or facts.get("rule_version") != 1:
        return "proven evidence names an unsupported rule or rule version"
    if facts.get("loop_range") != "0..<len":
        return "proven evidence has an unsupported loop range"
    for key in ("loop_var", "index_expr", "sequence"):
        if not isinstance(facts.get(key), str) or not facts.get(key):
            return f"proven evidence has malformed {key}"
    if facts.get("index_relation") not in ("direct", "derived_upper_bound"):
        return "proven evidence has malformed index_relation"
    if facts.get("length_relation") not in ("same_sequence", "equal_length_chain"):
        return "proven evidence has malformed length_relation"
    return None


class _Proof:
    def __init__(self, fn, ops, facts):
        self.fn = fn
        self.ops = ops
        self.facts = facts
        self.locals = fn.local_map()
        self.blocks = fn.block_map()
        self.order = [b.label for b in fn.blocks]
        self.block_at = {label: i for i, label in enumerate(self.order)}
        self.instr_at: dict[tuple[str, int], object] = {}
        self.defs: dict[int, list[tuple[str, int, object]]] = {}
        for block in fn.blocks:
            for pos, instr in enumerate(block.instructions):
                self.instr_at[(block.label, pos)] = instr
                for lid in _writes(instr):
                    self.defs.setdefault(lid, []).append((block.label, pos, instr))
        self.reachable = _reachable(fn, fn.entry)
        self.dom = _dominators(fn, self.reachable)

    def dominates(self, outer: str, inner: str) -> bool:
        return inner in self.reachable and outer in self.dom.get(inner, set())

    def _preds(self) -> dict[str, set[str]]:
        preds: dict[str, set[str]] = {label: set() for label in self.blocks}
        for label in self.reachable:
            for target in _successors(self.blocks[label]):
                if target in preds:
                    preds[target].add(label)
        return preds

    def _single_def(self, lid: int, *, where: str):
        defs = self.defs.get(lid, [])
        if len(defs) != 1:
            return None, f"{where}: local {lid} has {len(defs)} definitions"
        return defs[0], None

    def _const_int(self, lid: int, depth: int = 0) -> int | None:
        if depth > 8:
            return None
        one, err = self._single_def(lid, where="constant")
        if err:
            return None
        instr = one[2]
        if isinstance(instr, Const) and type(instr.value) is int:
            return instr.value
        if isinstance(instr, (Copy, Alias)):
            return self._const_int(instr.source, depth + 1)
        return None

    def _origin(self, lid: int, depth: int = 0) -> int | None:
        if depth > 32:
            return None
        defs = self.defs.get(lid, [])
        if len(defs) == 0:
            return lid
        if len(defs) != 1:
            return None
        instr = defs[0][2]
        if isinstance(instr, (Copy, Alias)):
            origin = self._origin(instr.source, depth + 1)
            return origin
        return lid

    def _closure(self, root: int) -> set[int]:
        return {lid for lid in self.locals if self._origin(lid) == root}

    def _stable_sequence(self, root: int, facts_errors: list[str]) -> bool:
        typ = self.locals[root].typ
        if not _is_sequence(typ):
            facts_errors.append(f"sequence root {root} has non-sequence type {typ}")
            return False
        closure = self._closure(root)
        # Every local in the alias/copy closure must have at most its one definition.
        root_defs = self.defs.get(root, [])
        if root in self.fn.params and root_defs:
            facts_errors.append(f"sequence parameter {root} is reassigned")
            return False
        if len(root_defs) > 1:
            facts_errors.append(f"sequence root {root} is reassigned")
            return False
        for lid in closure:
            if lid == root:
                continue
            defs = self.defs.get(lid, [])
            if len(defs) != 1:
                facts_errors.append(f"alias local {lid} is written more than once")
                return False
            instr = defs[0][2]
            if not isinstance(instr, (Copy, Alias)):
                facts_errors.append(f"alias local {lid} is not a copy/alias")
                return False
        is_vec = vec_elem(typ) is not None
        if is_vec:
            # A Vec may change length through a call or a length-changing builtin on any alias.
            for block in self.fn.blocks:
                for instr in block.instructions:
                    if isinstance(instr, (Call, Invoke)):
                        facts_errors.append("sequence length may change through a call")
                        return False
                    if isinstance(instr, Builtin) and any(a in closure for a in instr.args):
                        if instr.kind not in _SAFE_VEC_KINDS:
                            facts_errors.append(f"Vec length may change through builtin {instr.kind}")
                            return False
        # Slice and Array lengths are fixed; any Move/Copy/Drop of a closure member outside its
        # own alias definition is already rejected above (except root definitions).
        return True

    def _length_of(self, lid: int) -> tuple[int | None, str | None]:
        one, err = self._single_def(lid, where="length local")
        if err:
            return None, err
        instr = one[2]
        if not isinstance(instr, Builtin) or instr.kind != "lib_len" or not instr.has_receiver \
                or len(instr.args) != 1 or instr.result_typ != "usize":
            return None, "length local is not a lib_len result"
        recv = instr.args[0]
        root = self._origin(recv)
        if root is None:
            return None, "length receiver has no stable origin"
        typ = self.locals[root].typ
        if not _is_sequence(typ):
            return None, f"length receiver is not a sequence ({typ})"
        return root, None

    def _length_locals(self, root: int) -> set[int]:
        out = set()
        for block in self.fn.blocks:
            for instr in block.instructions:
                if isinstance(instr, Builtin) and instr.kind == "lib_len" and instr.has_receiver \
                        and len(instr.args) == 1 and instr.result_typ == "usize" \
                        and instr.dest is not None and self._origin(instr.args[0]) == root:
                    out.add(instr.dest)
        return out

    def _index_bound(self, lid: int, loop_var: int, op_block: str, op_pos: int,
                     true_target: str, seen: set[int]) -> str | None:
        if lid == loop_var:
            return "direct"
        if lid in seen:
            return None
        seen = seen | {lid}
        one, err = self._single_def(lid, where="index local")
        if err:
            return None
        block, pos, instr = one
        if not self.dominates(block, op_block):
            return None
        if block == op_block and pos >= op_pos:
            return None
        if not self.dominates(true_target, block):
            return None
        if isinstance(instr, (Copy, Alias)):
            return self._index_bound(instr.source, loop_var, op_block, op_pos, true_target, seen)
        if isinstance(instr, Binary):
            if instr.typ != "usize" or instr.op not in (">>", "&", "/"):
                return None
            left = self._index_bound(instr.left, loop_var, op_block, op_pos, true_target, seen)
            if left is None:
                return None
            if instr.op == "/":
                k = self._const_int(instr.right)
                if k is None or k < 1:
                    return None
            return "derived_upper_bound"
        return None

    def _loop_condition(self, op_block: str):
        """Find a dominating `<` loop-condition branch whose true branch reaches the op."""
        preds = self._preds()
        for label in self.order:
            if label not in self.reachable:
                continue
            block = self.blocks[label]
            term = block.terminator
            if not isinstance(term, Branch):
                continue
            if not self.dominates(label, op_block):
                continue
            true_target = term.then_target
            if not self.dominates(true_target, op_block):
                continue
            if not preds.get(true_target) or not preds[true_target] <= {label}:
                continue
            # The false branch must not reach the op without re-entering the condition.
            if op_block in _reachable(self.fn, term.else_target, skip=label):
                continue
            cond = self._single_def_pure(term.condition)
            if cond is None:
                continue
            cblock, cpos, cinstr = cond
            if cblock != label or cpos >= len(block.instructions):
                continue
            if not isinstance(cinstr, Compare) or cinstr.op != "<" \
                    or not _is_unsigned_usize(cinstr.operand_typ):
                continue
            yield label, term, cinstr

    def _single_def_pure(self, lid: int):
        defs = self.defs.get(lid, [])
        if len(defs) != 1:
            return None
        return defs[0]

    def _equality_proved(self, root_a: int, root_b: int, condition_block: str,
                         errors: list[str]) -> bool:
        if root_a == root_b:
            return True
        if not self._stable_sequence(root_a, errors):
            return False
        if not self._stable_sequence(root_b, errors):
            return False
        len_a = self._length_locals(root_a)
        len_b = self._length_locals(root_b)
        if not len_a or not len_b:
            return False
        preds = self._preds()
        for label in self.order:
            if label not in self.reachable or not self.dominates(label, condition_block):
                continue
            block = self.blocks[label]
            term = block.terminator
            if not isinstance(term, Branch):
                continue
            true_target = term.then_target
            if not self.dominates(true_target, condition_block):
                continue
            if not preds.get(true_target) or not preds[true_target] <= {label}:
                continue
            if condition_block in _reachable(self.fn, term.else_target, skip=label):
                continue
            cond = self._single_def_pure(term.condition)
            if cond is None or cond[0] != label:
                continue
            cinstr = cond[2]
            if not isinstance(cinstr, Compare) or cinstr.op != "==" \
                    or cinstr.operand_typ != "usize":
                continue
            left, right = cinstr.left, cinstr.right
            if (left in len_a and right in len_b) or (left in len_b and right in len_a):
                return True
        return False

    def prove(self) -> str | None:
        facts = self.facts
        if not self.ops:
            return "proven evidence has no check site instruction"
        # Every operation sharing this check site must satisfy the same proof.
        any_ok = False
        for block_label, pos, instr in self.ops:
            op_block = block_label
            recv = instr.args[0]
            idx = instr.args[1]
            if self.locals[idx].typ != "usize":
                return "index local is not usize"
            root = self._origin(recv)
            if root is None:
                return "receiver has no stable sequence origin"
            errors: list[str] = []
            if not self._stable_sequence(root, errors):
                return errors[0] if errors else "sequence length is not stable"
            matched = None
            for cond_label, term, cinstr in self._loop_condition(op_block):
                loop_var, length_local = cinstr.left, cinstr.right
                if self.locals[loop_var].typ != "usize":
                    continue
                if loop_var not in self.locals or not _is_unsigned_usize(self.locals[loop_var].typ):
                    continue
                # The loop counter starts at 0 and is only advanced by +1 after the body.
                init_writes, update_writes, other_writes = [], [], []
                for wblock, wpos, winstr in self.defs.get(loop_var, []):
                    if self.dominates(wblock, cond_label) and wblock != cond_label:
                        if isinstance(winstr, Copy) and self._const_int(winstr.source) == 0 \
                                and winstr.source != loop_var:
                            init_writes.append((wblock, wpos, winstr))
                            continue
                        if isinstance(winstr, Const) and type(winstr.value) is int and winstr.value == 0:
                            init_writes.append((wblock, wpos, winstr))
                            continue
                    if isinstance(winstr, Copy) and wblock != cond_label:
                        step_def = self._single_def_pure(winstr.source)
                        if step_def is not None:
                            sblock, spos, sinstr = step_def
                            if sblock == wblock and spos < wpos and isinstance(sinstr, Binary) \
                                    and sinstr.op == "+" and sinstr.typ == "usize" \
                                    and sinstr.left == loop_var \
                                    and self._const_int(sinstr.right) == 1 \
                                    and op_block not in _reachable(self.fn, wblock, skip=cond_label):
                                update_writes.append((wblock, wpos, winstr))
                                continue
                    other_writes.append((wblock, wpos, winstr))
                if other_writes or len(init_writes) != 1 or len(update_writes) > 1:
                    continue
                # Length local must be a single lib_len definition dominating the condition.
                len_def = self._single_def_pure(length_local)
                if len_def is None:
                    continue
                lblock = len_def[0]
                if not self.dominates(lblock, cond_label):
                    continue
                len_root, len_err = self._length_of(length_local)
                if len_err is not None or len_root is None:
                    continue
                relation = facts["length_relation"]
                if relation == "same_sequence":
                    if len_root != root:
                        continue
                else:
                    eq_errors: list[str] = []
                    if not self._equality_proved(len_root, root, cond_label, eq_errors):
                        continue
                actual = self._index_bound(idx, loop_var, op_block, pos, term.then_target, set())
                if actual is None or actual != facts["index_relation"]:
                    continue
                matched = (cond_label, len_root, loop_var, length_local)
                break
            if matched is None:
                return "MIR CFG does not prove the claimed loop range bound"
            any_ok = True
        return None if any_ok else "proven evidence has no check site instruction"


def site_ops(fn, site: int) -> list[tuple[str, int, object]]:
    out = []
    for block in fn.blocks:
        for pos, instr in enumerate(block.instructions):
            if isinstance(instr, Builtin) and instr.kind in ("__getitem", "__setitem") \
                    and dict(instr.meta).get("check_site") == site:
                out.append((block.label, pos, instr))
    return out


def certified_site(fn, site: int, facts: dict[str, object]) -> bool:
    """True only when `facts` is a complete, independently checked certificate for `site`."""
    if _shape_error(facts) is not None:
        return False
    if facts.get("status") != "proven_sema":
        return False
    ops = site_ops(fn, site)
    return _Proof(fn, ops, facts).prove() is None


def validate_evidence(fn, evidence: dict[int, dict[str, object]]) -> None:
    """Raise ValueError on malformed or unproven claims; used by the MIR verifier."""
    for site, facts in evidence.items():
        error = _shape_error(facts)
        if error is not None:
            raise ValueError(f"check_evidence for node {site}: {error}")
        if facts.get("status") == "proven_sema":
            ops = site_ops(fn, site)
            if not ops:
                raise ValueError(f"check_evidence for node {site}: proven evidence has no check site instruction")
            problem = _Proof(fn, ops, facts).prove()
            if problem is not None:
                raise ValueError(f"check_evidence for node {site}: {problem}")


def filter_proven_evidence(fn) -> tuple[tuple[int, tuple[tuple[str, object], ...]], ...]:
    """Keep only certificates independently proved from the MIR CFG; downgrade the rest safely."""
    if not fn.check_evidence:
        return fn.check_evidence
    out = []
    for site, pairs in fn.check_evidence:
        facts = dict(pairs)
        if facts.get("status") == "proven_sema" and not certified_site(fn, site, facts):
            facts = {"status": "unproven", "rule": "none", "reason": "sema_proof_not_certified_in_mir"}
        out.append((site, tuple((k, facts[k]) for k in sorted(facts))))
    return tuple(out)
