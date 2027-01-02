"""Independent verifier for bounds-check evidence carried by MIR.

Evidence is only a claim.  Before a check may be omitted, this module checks the
certificate shape and re-derives the `loop_range_bounds` fact from the MIR CFG:
an unsigned loop counter initialised to 0 and only advanced by +1, a dominating
`counter < len` branch whose right side is the same sequence's length (or a length
proved equal by a dominating equality branch on stable sequences), the index
expression bounded by that counter (itself or a copy / `>>` / `&` / `/k` on it),
and no length-changing operation on the sequence in between.  If any step cannot
be checked, the claim is rejected (verifier) or downgraded to unproven (lowering).

CFG facts (local map, definitions, reachability, dominators, predecessor sets) are
built once per unchanged `(locals, blocks, entry, params)` shape and shared between
lowering, the verifier and the LLVM pilot; per-site certificate results are cached
with the same key, so repeated checks on unchanged MIR do no extra CFG work.
"""
from __future__ import annotations

from collections import OrderedDict

from core.layout import INT_TYPES
from core.types import array_parts, slice_elem, vec_elem
from sema.common import int_bits, int_range, is_unsigned
from mir.ir import (
    Alias, Binary, Branch, Builtin, Call, Compare, Const, Copy, Invoke, Jump, Move, Return, Trap, Unary, Unreachable,
)

PROVEN_FACTS = frozenset({
    "status", "rule", "rule_version", "loop_var", "loop_range", "index_expr",
    "index_relation", "sequence", "length_relation",
})
UNPROVEN_FACTS = frozenset({"status", "rule", "reason"})
_SAFE_VEC_KINDS = frozenset({"lib_len", "__getitem", "__setitem", "__iter_item"})
_ANALYSIS_LIMIT = 64
_ANALYSIS_BUILDS = 0
_ANALYSIS_HITS = 0
_CERTIFICATE_HITS = 0


CONST_ARITH_FACTS = frozenset({
    "status", "rule", "rule_version", "guard", "op", "typ",
})
FNREF_FACTS = frozenset({"status", "rule", "rule_version", "callee"})
CONST_SLICE_FACTS = frozenset({"status", "rule", "rule_version", "index", "length"})
VEC_LITERAL_FACTS = CONST_SLICE_FACTS
_ARITH_GUARDS = frozenset({"overflow", "div", "shift"})


def _const_arith_shape(facts: dict[str, object]) -> str | None:
    if set(facts) != CONST_ARITH_FACTS:
        missing = sorted(CONST_ARITH_FACTS - set(facts))
        extra = sorted(set(facts) - CONST_ARITH_FACTS)
        return f"proven evidence is not a complete certificate (missing {missing}, extra {extra})"
    if facts.get("guard") not in _ARITH_GUARDS:
        return "arithmetic certificate has an unsupported guard"
    if not isinstance(facts.get("op"), str) or not facts.get("op"):
        return "arithmetic certificate has malformed op"
    typ = facts.get("typ")
    if not isinstance(typ, str) or not typ:
        return "arithmetic certificate has malformed typ"
    return None


def _fnref_shape(facts: dict[str, object]) -> str | None:
    if set(facts) != FNREF_FACTS:
        missing = sorted(FNREF_FACTS - set(facts))
        extra = sorted(set(facts) - FNREF_FACTS)
        return f"proven evidence is not a complete certificate (missing {missing}, extra {extra})"
    if not isinstance(facts.get("callee"), str) or not facts.get("callee"):
        return "null-guard certificate has malformed callee"
    return None


def _index_length_shape(facts: dict[str, object], fields: frozenset, what: str) -> str | None:
    if set(facts) != fields:
        missing = sorted(fields - set(facts))
        extra = sorted(set(facts) - fields)
        return f"proven evidence is not a complete certificate (missing {missing}, extra {extra})"
    index, length = facts.get("index"), facts.get("length")
    if type(index) is not int or type(length) is not int or index < 0 or length <= index:
        return f"{what} certificate has malformed index/length"
    return None


def _const_slice_shape(facts: dict[str, object]) -> str | None:
    return _index_length_shape(facts, CONST_SLICE_FACTS, "slice-guard")


def _vec_literal_shape(facts: dict[str, object]) -> str | None:
    return _index_length_shape(facts, VEC_LITERAL_FACTS, "vec-literal")


def _loop_range_shape(facts: dict[str, object]) -> str | None:
    if set(facts) != PROVEN_FACTS:
        missing = sorted(PROVEN_FACTS - set(facts))
        extra = sorted(set(facts) - PROVEN_FACTS)
        return f"proven evidence is not a complete certificate (missing {missing}, extra {extra})"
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


# Versioned certificate registry: every evidence rule declares supported
# versions, its required field shape and the independent CFG checker used to
# re-derive it.  Adding a new evidence kind is one entry here plus its checker
# (Phase 6 unified evidence contract).
CERTIFICATE_RULES = {
    "loop_range_bounds": {
        "versions": (1,),
        "shape": _loop_range_shape,
        "kind": "bounds",
    },
    "const_arith_safe": {
        "versions": (1,),
        "shape": _const_arith_shape,
        "kind": "overflow/shift/div",
    },
    "fnref_nonnull": {
        "versions": (1,),
        "shape": _fnref_shape,
        "kind": "null_guard",
    },
    "const_slice_guard": {
        "versions": (1,),
        "shape": _const_slice_shape,
        "kind": "slice_guard",
    },
    "vec_literal_guard": {
        "versions": (1,),
        "shape": _vec_literal_shape,
        "kind": "slice_guard",
    },
}


def supported_rules() -> dict[str, tuple[int, ...]]:
    return {rule: tuple(spec["versions"]) for rule, spec in CERTIFICATE_RULES.items()}


def _writes(instr) -> set[int]:
    out: set[int] = set()
    dest = getattr(instr, "dest", None)
    if dest is not None:
        out.add(dest)
    if isinstance(instr, Call):
        out.update(lid for _i, lid in instr.inout)
    return out


def _successors(block) -> tuple[str, ...]:
    term = block.terminator
    if isinstance(term, Jump):
        return (term.target,)
    if isinstance(term, Branch):
        return (term.then_target, term.else_target)
    return ()


def _array_elem(typ: str | None) -> bool:
    return bool(typ) and typ.startswith("Array[")


def _is_sequence(typ: str | None) -> bool:
    return bool(typ) and (slice_elem(typ) is not None or vec_elem(typ) is not None or _array_elem(typ))


def _is_unsigned_usize(typ: str | None) -> bool:
    return typ == "usize"


def _const_from_at(def_at, lid: int, label: str, pos: int, depth: int = 0) -> int | None:
    """The integer a local holds at (label, pos), from the single definition that reaches it."""
    if depth > 8:
        return None
    one = def_at(lid, label, pos)
    if one is None:
        return None
    dlabel, dpos, instr = one
    if isinstance(instr, Const) and type(instr.value) is int:
        return instr.value
    if isinstance(instr, (Copy, Alias)):
        return _const_from_at(def_at, instr.source, dlabel, dpos, depth + 1)
    return None


def _origin_from_at(def_at, lid: int, kinds, label: str, pos: int, depth: int = 0):
    """The defining instruction of `kinds` that a local holds at (label, pos), through copies and aliases."""
    if depth > 32:
        return None
    one = def_at(lid, label, pos)
    if one is None:
        return None
    dlabel, dpos, instr = one
    if isinstance(instr, kinds):
        return instr
    if isinstance(instr, (Copy, Alias)):
        return _origin_from_at(def_at, instr.source, kinds, dlabel, dpos, depth + 1)
    return None


def _shape_error(facts: dict[str, object]) -> str | None:
    status = facts.get("status")
    if status == "unproven":
        if set(facts) != UNPROVEN_FACTS or facts.get("rule") != "none" \
                or not isinstance(facts.get("reason"), str) or not facts.get("reason"):
            return "unproven evidence must have status=unproven, rule=none and a reason"
        return None
    if status != "proven_sema":
        return f"unknown evidence status {status!r}"
    core = {"status", "rule", "rule_version"}
    if not core <= set(facts):
        missing = sorted(core - set(facts))
        return f"proven evidence is not a complete certificate (missing {missing})"
    rule = facts.get("rule")
    spec = CERTIFICATE_RULES.get(rule)
    if spec is None:
        return "proven evidence names an unsupported rule or rule version"
    version = facts.get("rule_version")
    if type(version) is not int or version not in spec["versions"]:
        return "proven evidence names an unsupported rule or rule version"
    return spec["shape"](facts)


class _Analysis:
    """CFG facts for one unchanged function shape; cached and shared."""

    def __init__(self, fn):
        global _ANALYSIS_BUILDS
        _ANALYSIS_BUILDS += 1
        self._keep = (fn.locals, fn.blocks, fn.params, fn.entry)
        self.fn = fn
        self.params = frozenset(fn.params)
        self.locals = fn.local_map()
        self.blocks = fn.block_map()
        self.order = [b.label for b in fn.blocks]
        self.defs: dict[int, list[tuple[str, int, object]]] = {}
        self.site_instructions: dict[int, list[tuple[str, int, object]]] = {}
        self.check_ops: dict[int, list[tuple[str, int, object]]] = {}
        for block in fn.blocks:
            for pos, instr in enumerate(block.instructions):
                for lid in _writes(instr):
                    self.defs.setdefault(lid, []).append((block.label, pos, instr))
                site = getattr(instr, "site", None)
                if site is not None:
                    self.site_instructions.setdefault(site, []).append((block.label, pos, instr))
                if isinstance(instr, Builtin) and instr.kind in ("__getitem", "__setitem"):
                    check_site = dict(instr.meta).get("check_site")
                    if check_site is not None:
                        self.check_ops.setdefault(check_site, []).append((block.label, pos, instr))
        self.reachable: set[str] = set()
        todo = [fn.entry]
        while todo:
            label = todo.pop()
            if label in self.reachable or label not in self.blocks:
                continue
            self.reachable.add(label)
            todo.extend(_successors(self.blocks[label]))
        self.preds: dict[str, set[str]] = {label: set() for label in self.blocks}
        for label in self.reachable:
            for target in _successors(self.blocks[label]):
                if target in self.preds:
                    self.preds[target].add(label)
        self.dom: dict[str, set[str]] = {
            label: (set(self.reachable) if label != fn.entry else {fn.entry}) for label in self.reachable
        }
        changed = True
        while changed:
            changed = False
            for label in self.reachable - {fn.entry}:
                incoming = [self.dom[p] for p in self.preds[label] if p in self.reachable]
                new = set.intersection(*incoming) if incoming else set()
                new.add(label)
                if new != self.dom[label]:
                    self.dom[label] = new
                    changed = True
        self._origin_cache: dict[int, int | None] = {}
        self._origin_at_cache: dict[tuple[int, str, int], int | None] = {}
        self._const_at_cache: dict[tuple[int, str, int], int | None] = {}
        self._closure_cache: dict[int, set[int]] = {}
        self._length_locals_cache: dict[int, set[int]] = {}
        self._certified: dict[tuple, str | None] = {}

    def dominates(self, outer: str, inner: str) -> bool:
        return inner in self.reachable and outer in self.dom.get(inner, set())

    def instructions_at(self, site: int, kinds) -> list[tuple[str, int, object]]:
        return [(label, pos, instr) for label, pos, instr in self.site_instructions.get(site, ())
                if isinstance(instr, kinds)]

    def check_ops_at(self, site: int) -> list[tuple[str, int, object]]:
        return list(self.check_ops.get(site, ()))

    def reachable_without(self, start: str, skip: str) -> set[str]:
        seen: set[str] = set()
        todo = [start]
        while todo:
            label = todo.pop()
            if label in seen or label == skip or label not in self.blocks:
                continue
            seen.add(label)
            todo.extend(_successors(self.blocks[label]))
        return seen

    def single_def(self, lid: int):
        defs = self.defs.get(lid, [])
        return defs[0] if len(defs) == 1 else None

    def at_def(self, lid: int, label: str, pos: int):
        """The single write that gives `lid` its value at (label, pos), or None when that value is not determined there."""
        defs = self.defs.get(lid, [])
        if len(defs) != 1:
            return None
        one = defs[0]
        dlabel, dpos, _instr = one
        if not self.dominates(dlabel, label):
            return None
        if dlabel == label and dpos >= pos:
            return None
        return one

    def origin(self, lid: int, depth: int = 0) -> int | None:
        if lid in self._origin_cache:
            return self._origin_cache[lid]
        if depth > 32:
            return None
        defs = self.defs.get(lid, [])
        if len(defs) == 0:
            result = None if lid not in self.params else lid
        elif len(defs) == 1 and isinstance(defs[0][2], (Copy, Alias)) and lid not in self.params:
            result = self.origin(defs[0][2].source, depth + 1)
        else:
            result = None
        self._origin_cache[lid] = result
        return result

    def origin_at(self, lid: int, label: str, pos: int, depth: int = 0) -> int | None:
        key = (lid, label, pos)
        if key in self._origin_at_cache:
            return self._origin_at_cache[key]
        if depth > 32:
            return None
        defs = self.defs.get(lid, [])
        if not defs:
            result = lid if lid in self.params else None
        else:
            one = self.at_def(lid, label, pos)
            if one is not None and isinstance(one[2], (Copy, Alias)):
                result = self.origin_at(one[2].source, one[0], one[1], depth + 1)
            else:
                result = None
        self._origin_at_cache[key] = result
        return result

    def const_int_at(self, lid: int, label: str, pos: int, depth: int = 0) -> int | None:
        key = (lid, label, pos)
        if key in self._const_at_cache:
            return self._const_at_cache[key]
        if depth > 8:
            return None
        result = _const_from_at(self.at_def, lid, label, pos)
        self._const_at_cache[key] = result
        return result

    def closure(self, root: int) -> set[int]:
        if root not in self._closure_cache:
            self._closure_cache[root] = {lid for lid in self.locals if self.origin(lid) == root}
        return self._closure_cache[root]

    def length_locals(self, root: int) -> set[int]:
        if root not in self._length_locals_cache:
            out = set()
            for block in self.fn.blocks:
                for pos, instr in enumerate(block.instructions):
                    if isinstance(instr, Builtin) and instr.kind == "lib_len" and instr.has_receiver \
                            and len(instr.args) == 1 and instr.result_typ == "usize" \
                            and instr.dest is not None and self.origin_at(instr.args[0], block.label, pos) == root:
                        out.add(instr.dest)
            self._length_locals_cache[root] = out
        return self._length_locals_cache[root]


_ANALYSIS_CACHE: "OrderedDict[tuple, _Analysis]" = OrderedDict()


def _analysis_for(fn) -> _Analysis:
    global _ANALYSIS_HITS
    key = (id(fn.locals), id(fn.blocks), fn.entry, fn.params)
    found = _ANALYSIS_CACHE.get(key)
    if found is not None:
        _ANALYSIS_HITS += 1
        _ANALYSIS_CACHE.move_to_end(key)
        return found
    analysis = _Analysis(fn)
    _ANALYSIS_CACHE[key] = analysis
    while len(_ANALYSIS_CACHE) > _ANALYSIS_LIMIT:
        _ANALYSIS_CACHE.popitem(last=False)
    return analysis


def analysis_cache_info() -> dict:
    """Small diagnostic hook for tests/benchmarks: cached entries, builds and cache hits."""
    return {"functions": len(_ANALYSIS_CACHE),
            "certificates": sum(len(a._certified) for a in _ANALYSIS_CACHE.values()),
            "builds": _ANALYSIS_BUILDS,
            "analysis_hits": _ANALYSIS_HITS,
            "certificate_hits": _CERTIFICATE_HITS}


def clear_analysis_cache() -> None:
    _ANALYSIS_CACHE.clear()


class _Proof:
    def __init__(self, fn, ops, facts, analysis: _Analysis | None = None):
        self.fn = fn
        self.ops = ops
        self.facts = facts
        self.an = analysis or _analysis_for(fn)
        self.locals = self.an.locals
        self.blocks = self.an.blocks
        self.order = self.an.order
        self.defs = self.an.defs
        self.reachable = self.an.reachable

    def dominates(self, outer: str, inner: str) -> bool:
        return self.an.dominates(outer, inner)

    def _single_def(self, lid: int, *, where: str):
        defs = self.defs.get(lid, [])
        if len(defs) != 1:
            return None, f"{where}: local {lid} has {len(defs)} definitions"
        return defs[0], None

    def _const_int_at(self, lid: int, label: str, pos: int) -> int | None:
        return self.an.const_int_at(lid, label, pos)

    def _origin(self, lid: int, depth: int = 0) -> int | None:
        return self.an.origin(lid, depth)

    def _origin_at(self, lid: int, label: str, pos: int) -> int | None:
        return self.an.origin_at(lid, label, pos)

    def _closure(self, root: int) -> set[int]:
        return self.an.closure(root)

    def _stable_sequence(self, root: int, facts_errors: list[str]) -> bool:
        typ = self.locals[root].typ
        if not _is_sequence(typ):
            facts_errors.append(f"sequence root {root} has non-sequence type {typ}")
            return False
        closure = self._closure(root)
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
        if vec_elem(typ) is not None:
            for block in self.fn.blocks:
                for instr in block.instructions:
                    if isinstance(instr, (Call, Invoke)):
                        facts_errors.append("sequence length may change through a call")
                        return False
                    if isinstance(instr, Builtin) and any(a in closure for a in instr.args):
                        if instr.kind not in _SAFE_VEC_KINDS:
                            facts_errors.append(f"Vec length may change through builtin {instr.kind}")
                            return False
        return True

    def _length_of(self, lid: int) -> tuple[int | None, str | None]:
        one, err = self._single_def(lid, where="length local")
        if err:
            return None, err
        instr = one[2]
        if not isinstance(instr, Builtin) or instr.kind != "lib_len" or not instr.has_receiver \
                or len(instr.args) != 1 or instr.result_typ != "usize":
            return None, "length local is not a lib_len result"
        root = self._origin_at(instr.args[0], one[0], one[1])
        if root is None:
            return None, "length receiver has no stable origin"
        typ = self.locals[root].typ
        if not _is_sequence(typ):
            return None, f"length receiver is not a sequence ({typ})"
        return root, None

    def _length_locals(self, root: int) -> set[int]:
        return self.an.length_locals(root)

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
                k = self._const_int_at(instr.right, block, pos)
                if k is None or k < 1:
                    return None
            return "derived_upper_bound"
        return None

    def _loop_condition(self, op_block: str):
        """Find a dominating `<` loop-condition branch whose true branch reaches the op."""
        preds = self.an.preds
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
            if op_block in self.an.reachable_without(term.else_target, label):
                continue
            cond = self.an.single_def(term.condition)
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
        return self.an.single_def(lid)

    def _equality_proved(self, root_a: int, root_b: int, condition_block: str,
                         errors: list[str]) -> bool:
        if root_a == root_b:
            return True
        if not self._stable_sequence(root_a, errors):
            return False
        if not self._stable_sequence(root_b, errors):
            return False
        preds = self.an.preds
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
            if condition_block in self.an.reachable_without(term.else_target, label):
                continue
            cond = self.an.single_def(term.condition)
            if cond is None or cond[0] != label:
                continue
            cinstr = cond[2]
            if not isinstance(cinstr, Compare) or cinstr.op != "==" \
                    or cinstr.operand_typ != "usize":
                continue
            left_root, _ = self._length_of(cinstr.left)
            right_root, _ = self._length_of(cinstr.right)
            if left_root is None or right_root is None:
                continue
            if (left_root == root_a and right_root == root_b) or (left_root == root_b and right_root == root_a):
                return True
        return False

    def prove(self) -> str | None:
        facts = self.facts
        if not self.ops:
            return "proven evidence has no check site instruction"
        any_ok = False
        for block_label, pos, instr in self.ops:
            op_block = block_label
            recv = instr.args[0]
            idx = instr.args[1]
            if self.locals[idx].typ != "usize":
                return "index local is not usize"
            root = self._origin_at(recv, block_label, pos)
            if root is None:
                return "receiver has no stable sequence origin"
            errors: list[str] = []
            if not self._stable_sequence(root, errors):
                return errors[0] if errors else "sequence length is not stable"
            matched = None
            for cond_label, term, cinstr in self._loop_condition(op_block):
                loop_var, length_local = cinstr.left, cinstr.right
                if loop_var not in self.locals or not _is_unsigned_usize(self.locals[loop_var].typ):
                    continue
                init_writes, update_writes, other_writes = [], [], []
                for wblock, wpos, winstr in self.defs.get(loop_var, []):
                    if self.dominates(wblock, cond_label) and wblock != cond_label:
                        if isinstance(winstr, Copy) and self._const_int_at(winstr.source, wblock, wpos) == 0 \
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
                                    and self._const_int_at(sinstr.right, sblock, spos) == 1 \
                                    and op_block not in self.an.reachable_without(wblock, cond_label):
                                update_writes.append((wblock, wpos, winstr))
                                continue
                    other_writes.append((wblock, wpos, winstr))
                if other_writes or len(init_writes) != 1 or len(update_writes) > 1:
                    continue
                len_def = self._single_def_pure(length_local)
                if len_def is None or not self.dominates(len_def[0], cond_label):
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
    return _analysis_for(fn).check_ops_at(site)


def _site_instructions(fn, site: int, kinds) -> list[tuple[str, int, object]]:
    return _analysis_for(fn).instructions_at(site, kinds)


def _int_type(typ) -> bool:
    return isinstance(typ, str) and typ in INT_TYPES


def _arith_safe(instr, guard: str, const_of) -> bool:
    """Re-derive that a checked integer operation cannot trap."""
    if not _int_type(getattr(instr, "typ", None)):
        return False
    if isinstance(instr, Binary):
        op, typ = instr.op, instr.typ
        if guard == "overflow":
            if op not in ("+", "-", "*"):
                return False
            a, b = const_of(instr.left), const_of(instr.right)
            if a is None or b is None:
                return False
            value = a + b if op == "+" else (a - b if op == "-" else a * b)
            lo, hi = int_range(typ)
            return lo <= value <= hi
        if guard == "div":
            if op not in ("/", "%"):
                return False
            b = const_of(instr.right)
            if b is None or b == 0:
                return False
            if is_unsigned(typ) or b != -1:
                return True
            a = const_of(instr.left)
            return a is not None and a != -(1 << (int_bits(typ) - 1))
        if guard == "shift":
            if op not in ("<<", ">>"):
                return False
            b = const_of(instr.right)
            return b is not None and 0 <= b < int_bits(typ)
        return False
    if isinstance(instr, Unary) and guard == "overflow" and instr.op == "-":
        a = const_of(instr.operand)
        if a is None:
            return False
        lo, hi = int_range(instr.typ)
        return lo <= -a <= hi
    return False


def _check_const_arith(fn, site: int, facts: dict, analysis: _Analysis) -> str | None:
    candidates = [(label, pos, ins) for label, pos, ins in _site_instructions(fn, site, (Binary, Unary))
                  if ins.op == facts.get("op") and ins.typ == facts.get("typ")]
    if len(candidates) != 1:
        return "arithmetic certificate site does not match exactly one MIR instruction"
    label, pos, ins = candidates[0]
    if not _arith_safe(ins, facts.get("guard"), lambda lid: analysis.const_int_at(lid, label, pos)):
        return "MIR CFG does not prove the claimed arithmetic guard"
    return None


def _check_fnref(fn, site: int, facts: dict, analysis: _Analysis) -> str | None:
    invokes = _site_instructions(fn, site, (Invoke,))
    if not invokes:
        return "null-guard certificate has no Invoke instruction at this site"
    from mir.ir import FnRef
    for label, pos, inv in invokes:
        target = _origin_instruction_at(analysis, inv.func, (FnRef,), label, pos)
        if target is None or target.callee != facts.get("callee"):
            return "MIR CFG does not prove the function pointer is a non-null FnRef of this callee"
    return None


def _origin_instruction_at(analysis: _Analysis, lid: int, kinds, label: str, pos: int):
    return _origin_from_at(analysis.at_def, lid, kinds, label, pos)


_LOCAL_FIELDS = frozenset({"dest", "source", "left", "right", "operand", "func", "local", "obj"})
_LOCAL_TUPLES = frozenset({"args", "fields", "items", "keep"})


def _instr_locals(instr) -> set[int]:
    out: set[int] = set()
    for name in instr.__dataclass_fields__:
        value = getattr(instr, name)
        if name in _LOCAL_FIELDS and type(value) is int:
            out.add(value)
        elif name in _LOCAL_TUPLES and isinstance(value, (tuple, list)):
            out.update(x for x in value if type(x) is int)
        elif name == "inout" and isinstance(value, (tuple, list)):
            out.update(x[1] for x in value if isinstance(x, tuple) and len(x) == 2 and type(x[1]) is int)
    return out


def _vec_literal_length(fn, site_instr, defs_of) -> int | None:
    """Length of a Vec literal at `site_instr`: vec_new + pushes in one straight-line block."""
    if len(fn.blocks) != 1:
        return None
    block = fn.blocks[0]
    if block.label != fn.entry or not isinstance(block.terminator, (Return, Trap, Unreachable)):
        return None
    if not site_instr.has_receiver or len(site_instr.args) < 2:
        return None
    site_pos = next((i for i, ins in enumerate(block.instructions) if ins is site_instr), None)
    if site_pos is None:
        return None

    def root_of(lid):
        seen = set()
        use_pos = site_pos
        while lid not in seen:
            seen.add(lid)
            defs = defs_of(lid)
            if len(defs) != 1:
                return None
            _label, dpos, ins = defs[0]
            if not 0 <= dpos < use_pos:
                return None
            if isinstance(ins, (Alias, Move)):
                lid, use_pos = ins.source, dpos
                continue
            if isinstance(ins, Builtin) and ins.kind == "vec_new" and ins.dest == lid and ins.result_typ:
                return lid, dpos, ins
            return None
        return None

    found = root_of(site_instr.args[0])
    if found is None:
        return None
    root_lid, root_pos, root_instr = found
    if root_pos >= site_pos:
        return None
    locals_by_id = fn.local_map()
    recv = locals_by_id.get(site_instr.args[0])
    if recv is None or recv.typ != root_instr.result_typ or not root_instr.result_typ.startswith("Vec["):
        return None
    roots = {root_lid}
    pushes = 0
    for prev in block.instructions[:site_pos]:
        if prev is root_instr:
            continue
        if isinstance(prev, Alias):
            if prev.source in roots:
                roots.add(prev.dest)
            elif prev.dest in roots:
                return None
            continue
        if isinstance(prev, Move):
            if prev.source in roots:
                roots.discard(prev.source)
                roots.add(prev.dest)
            elif prev.dest in roots:
                return None
            continue
        if isinstance(prev, Builtin) and prev.has_receiver and prev.args and prev.args[0] in roots:
            if prev.dest is not None and prev.dest in roots:
                return None
            if prev.kind == "vec_push":
                if prev.dest is not None or len(prev.args) != 2 or any(a in roots for a in prev.args[1:]):
                    return None
                pushes += 1
                continue
            if prev.kind in ("lib_len", "__iter_item", "__getitem", "vec_capacity"):
                if any(a in roots for a in prev.args[1:]):
                    return None
                continue
            return None
        if _instr_locals(prev) & roots:
            return None
    if any(a in roots for a in site_instr.args[1:]):
        return None
    return pushes


def _check_constant_index(ops, length_at, facts: dict, analysis: _Analysis, missing: str, what: str) -> str | None:
    if not ops:
        return missing
    for label, pos, instr in ops:
        length, problem = length_at(label, pos, instr)
        if length is None:
            return problem
        index = analysis.const_int_at(instr.args[1], label, pos)
        if length != facts.get("length") or index is None or index != facts.get("index"):
            return f"{what} certificate does not match the constant length/index"
        if not 0 <= index < length:
            return "constant index is out of range"
    return None


def _check_vec_literal(fn, site: int, facts: dict, analysis: _Analysis) -> str | None:
    def length_at(_label, _pos, instr):
        length = _vec_literal_length(fn, instr, lambda lid: analysis.defs.get(lid, []))
        return length, None if length is not None else "MIR CFG does not prove the vector literal length at this check site"

    return _check_constant_index(site_ops(fn, site), length_at, facts, analysis,
                                 "vec-literal certificate has no check site instruction", "vec-literal")


def _check_const_slice(fn, site: int, facts: dict, analysis: _Analysis) -> str | None:
    def length_at(label, pos, instr):
        seq = _origin_instruction_at(analysis, instr.args[0], (Builtin,), label, pos)
        if seq is None or seq.kind not in ("__const_seq", "array_of"):
            return None, "slice-guard receiver is not a constant sequence in the MIR CFG"
        if seq.kind == "__const_seq":
            return len(seq.args), None
        ap = array_parts(seq.result_typ or "")
        if ap is None or ap[1] != len(seq.args):
            return None, "constant array length does not match its type"
        meta_len = dict(seq.meta).get("len")
        if meta_len is not None and meta_len != ap[1]:
            return None, "constant array metadata length does not match its type"
        return ap[1], None

    return _check_constant_index(site_ops(fn, site), length_at, facts, analysis,
                                 "slice-guard certificate has no check site instruction", "slice-guard")


def _proof_problem(fn, site: int, facts: dict[str, object]) -> str | None:
    global _CERTIFICATE_HITS
    if _shape_error(facts) is not None:
        return _shape_error(facts)
    if facts.get("status") != "proven_sema":
        return "evidence is not a proven certificate"
    analysis = _analysis_for(fn)
    key = (site, tuple(sorted(facts.items())))
    if key in analysis._certified:
        _CERTIFICATE_HITS += 1
        return analysis._certified[key]
    rule = facts.get("rule")
    version = facts.get("rule_version")
    if version != 1:
        problem = f"no independent checker for rule {rule!r} version {version!r}"
    elif rule == "loop_range_bounds":
        ops = site_ops(fn, site)
        if not ops:
            problem = "proven evidence has no check site instruction"
        else:
            problem = _Proof(fn, ops, facts, analysis).prove()
    elif rule == "const_arith_safe":
        problem = _check_const_arith(fn, site, facts, analysis)
    elif rule == "fnref_nonnull":
        problem = _check_fnref(fn, site, facts, analysis)
    elif rule == "const_slice_guard":
        problem = _check_const_slice(fn, site, facts, analysis)
    elif rule == "vec_literal_guard":
        problem = _check_vec_literal(fn, site, facts, analysis)
    else:
        problem = f"no independent checker for rule {rule!r} version {version!r}"
    analysis._certified[key] = problem
    return problem


def certified_site(fn, site: int, facts: dict[str, object]) -> bool:
    """True only when `facts` is a complete, independently checked certificate for `site`."""
    if facts.get("status") != "proven_sema":
        return False
    if _shape_error(facts) is not None:
        return False
    return _proof_problem(fn, site, facts) is None


def validate_evidence(fn, evidence: dict[int, dict[str, object]]) -> None:
    """Raise ValueError on malformed or unproven claims; used by the MIR verifier.

    CFG analysis is built lazily only for a ``proven_sema`` certificate, so
    functions without evidence (or with only unproven evidence) pay no CFG
    proof cost during verification (audit finding at 3819840).
    """
    for site, facts in evidence.items():
        error = _shape_error(facts)
        if error is not None:
            raise ValueError(f"check_evidence for node {site}: {error}")
        if facts.get("status") == "proven_sema":
            problem = _proof_problem(fn, site, facts)
            if problem is not None:
                raise ValueError(f"check_evidence for node {site}: {problem}")


def static_guard_evidence(fn) -> tuple[tuple[int, tuple[tuple[str, object], ...]], ...]:
    """Derive certificates for statically safe arithmetic/null/slice guards.

    These are claims proposed from the lowered CFG; the verifier still
    re-checks each one through the versioned rule registry before trusting it.
    """
    from mir.ir import FnRef
    defs: dict[int, list] = {}
    for block in fn.blocks:
        for pos, ins in enumerate(block.instructions):
            for lid in _writes(ins):
                defs.setdefault(lid, []).append((block.label, pos, ins))
    analysis = None

    def dominates(outer: str, inner: str) -> bool:
        nonlocal analysis
        if analysis is None:
            analysis = _analysis_for(fn)
        return analysis.dominates(outer, inner)

    def def_at(lid: int, label: str, pos: int):
        ds = defs.get(lid, [])
        if len(ds) != 1:
            return None
        one = ds[0]
        if one[0] == label:
            return one if one[1] < pos else None
        return one if dominates(one[0], label) else None

    found: dict[int, dict[str, object] | None] = {}

    def propose(site: int, facts: dict[str, object]) -> None:
        if site in found:
            found[site] = None   # ambiguous site: never guess
        else:
            found[site] = facts

    single_block = len(fn.blocks) == 1
    defs_pos = lambda lid: defs.get(lid, []) if single_block else []
    for block in fn.blocks:
        for pos, instr in enumerate(block.instructions):
            label = block.label

            def const_of(lid, label=label, pos=pos):
                return _const_from_at(def_at, lid, label, pos)

            if isinstance(instr, Binary) and instr.site is not None:
                op = instr.op
                guard = ("overflow" if op in ("+", "-", "*")
                         else "div" if op in ("/", "%")
                         else "shift" if op in ("<<", ">>") else None)
                if guard and _arith_safe(instr, guard, const_of):
                    propose(instr.site, {
                        "status": "proven_sema", "rule": "const_arith_safe",
                        "rule_version": 1, "guard": guard, "op": op, "typ": instr.typ,
                    })
            elif isinstance(instr, Unary) and instr.site is not None and instr.op == "-":
                if _arith_safe(instr, "overflow", const_of):
                    propose(instr.site, {
                        "status": "proven_sema", "rule": "const_arith_safe",
                        "rule_version": 1, "guard": "overflow", "op": "-", "typ": instr.typ,
                    })
            elif isinstance(instr, Invoke) and instr.site is not None:
                target = _origin_from_at(def_at, instr.func, (FnRef,), label, pos)
                if target is not None:
                    propose(instr.site, {
                        "status": "proven_sema", "rule": "fnref_nonnull",
                        "rule_version": 1, "callee": target.callee,
                    })
            elif isinstance(instr, Builtin) and instr.kind in ("__getitem", "__setitem"):
                site = dict(instr.meta).get("check_site")
                if type(site) is not int or len(instr.args) < 2:
                    continue
                seq = _origin_from_at(def_at, instr.args[0], (Builtin,), label, pos)
                if seq is not None and seq.kind in ("__const_seq", "array_of"):
                    if seq.kind == "__const_seq":
                        length = len(seq.args)
                    else:
                        ap = array_parts(seq.result_typ or "")
                        length = ap[1] if ap is not None and ap[1] == len(seq.args) else None
                    rule = "const_slice_guard"
                    if type(length) is not int:
                        continue
                elif single_block:
                    length = _vec_literal_length(fn, instr, defs_pos)
                    rule = "vec_literal_guard"
                    if length is None:
                        continue
                else:
                    continue
                index = const_of(instr.args[1])
                if index is not None and 0 <= index < length:
                    propose(site, {
                        "status": "proven_sema", "rule": rule,
                        "rule_version": 1, "index": index, "length": length,
                    })
    out = []
    for site, facts in sorted(found.items()):
        if facts is not None:
            out.append((site, tuple((k, facts[k]) for k in sorted(facts))))
    return tuple(out)


def filter_proven_evidence(fn) -> tuple[tuple[int, tuple[tuple[str, object], ...]], ...]:
    """Keep only certificates independently proved from the MIR CFG; downgrade the rest safely."""
    if not fn.check_evidence:
        return fn.check_evidence
    scripts = []
    for site, pairs in fn.check_evidence:
        facts = dict(pairs)
        if facts.get("status") == "proven_sema" and not certified_site(fn, site, facts):
            facts = {"status": "unproven", "rule": "none", "reason": "sema_proof_not_certified_in_mir"}
        scripts.append((site, tuple((k, facts[k]) for k in sorted(facts))))
    return tuple(scripts)
