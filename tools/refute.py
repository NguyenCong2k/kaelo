"""For which input is a promise broken that tools/prove.py could not prove?

The prover says what is true where it is in doubt, and `tools/linear.py` finds numbers for that. They become arguments of
the function: numbers, lists of that length with those elements, structures. What the prover does not follow it holds for
possible, so such an input may be a good one after all: only a call that was run and broke the promise is ever shown.
"""
from __future__ import annotations

from core.layout import FLOAT_TYPES, INT_TYPES
from core.types import args_of, is_a, list_elem, split_tuple_types
import math
from sema.common import int_range
from sema.facts.effects import reached, what_runs
from tools.autotest import AutoTest, Finding, Struct, Variant, on_deep_stack
from tools.floats import FVal
from tools.prove import Obj, Promise, Prover

ANSWERS = 36     # so many inputs for each place that is in doubt
LONGEST = 200    # a longer list is not made
MADE_UP = 30     # so many other inputs are tried, for what the prover does not follow
CALL = 5_000     # statements of one call
ALL = 200_000    # statements after which no other input is tried: a count, so that the same program always gets the same answer


class _TooLong(Exception):
    pass


class _Input:
    """The arguments that belong to one answer of the arithmetic."""
    def __init__(self, walk, values, numbers):
        self.walk, self.typed, self.values, self.numbers = walk, walk.typed, values, numbers

    def number(self, x):
        return x[1] + sum(k * self.numbers.get(a, 0) for a, k in x[0])

    def true(self, f):
        return self.number(f[1]) <= 0 if f[0] == "le" else (all if f[0] == "and" else any)(map(self.true, f[1]))

    def certain(self, x) -> bool:
        """Does the answer say something about it?"""
        return isinstance(x, (Obj, FVal)) or all(a in self.numbers for a, _ in (x if isinstance(x[0], tuple) else x[1])[0])

    def value(self, x, t):
        """The value of type `t` that the prover knows as `x`."""
        if x is None or isinstance(x, FVal):
            return self.values.make(t, 0)
        if t in INT_TYPES:
            low, high = int_range(t)
            return min(high, max(low, self.number(x)))
        if t == "bool":
            return self.true(x)
        parts, kinds = x.parts, split_tuple_types(t)
        if kinds:
            return tuple(self.value(parts.get(i), k) for i, k in enumerate(kinds))
        if t in ("String", "Str"):
            return "a" * self.length(parts)
        elem = list_elem(t)
        if elem:
            return self.elements(parts, elem, int(args_of(t)[1]) if is_a(t, "Array") else None)
        if t in self.typed.structs:
            return Struct(t, tuple(self.value(parts.get(name), f) for name, f in self.typed.structs[t]))
        if t in self.typed.enums and "tag" in parts:
            name, payload = self.typed.enums[t][self.number(parts["tag"])]
            return Variant(t, name, tuple(self.value(parts.get((name, i)), p) for i, p in enumerate(payload)))
        return self.values.make(t, 0)

    def length(self, parts) -> int:
        n = self.number(parts["len"]) if "len" in parts else 0
        if n > LONGEST:
            raise _TooLong
        return n

    def elements(self, parts, elem, count) -> list:
        """An element that nobody asked about is like the one before it: that keeps a list in order."""
        known = [(self.number(i), x) for i, (x, _) in parts.get(("seen", 0), {}).items()]
        if ("at", 0) in parts:
            known.append((self.number(self.walk.at), parts["at", 0]))
        known.sort(key=lambda known: not self.certain(known[1]))
        found = {}
        for i, x in known:
            found.setdefault(i, x)
        n = count or max(self.length(parts), 0 if "len" in parts else 1 + max(found, default=-1))
        if n > LONGEST:
            raise _TooLong
        last = next((found[i] for i in sorted(found) if 0 <= i < n), None)
        out = []
        for i in range(n):
            last = found.get(i, last)
            out.append(self.value(last, elem))
        return out


def in_doubt(prover: Prover, name: str) -> list[Promise]:
    return [p for promises in prover.promises(name) for p in promises if not p.proven]


def _float_candidates(fv: FVal | None, typ: str) -> list[float]:
    """Targeted IEEE 754 boundary values inside a prover float interval `fv`."""
    is_f32 = typ == "f32"
    lo = fv.lo if isinstance(fv, FVal) else -math.inf
    hi = fv.hi if isinstance(fv, FVal) else math.inf
    may_nan = fv.may_nan if isinstance(fv, FVal) else True
    raw: list[float] = []
    if may_nan:
        raw.append(math.nan)
    if lo <= 0.0 <= hi:
        raw.extend([-0.0, 0.0])
    if math.isfinite(lo):
        raw.append(lo)
    if math.isfinite(hi):
        raw.append(hi)
    if math.isfinite(lo) and math.isfinite(hi) and lo < hi:
        mid = lo + (hi - lo) * 0.5
        if math.isfinite(mid):
            raw.append(mid)
    if math.isinf(hi) and hi > 0:
        raw.append(math.inf)
    if math.isinf(lo) and lo < 0:
        raw.append(-math.inf)
    probes = (
        (1.0, -1.0, 0.5, 1e-40, 1e-20, 16777217.0, 1e20, 1e30, -1e30)
        if is_f32 else
        (1.0, -1.0, 0.5, 1e-310, 1e-200, 9007199254740993.0, 1e20, 1e200, -1e200)
    )
    for v in probes:
        if lo <= v <= hi:
            raw.append(v)
    seen, out = set(), []
    for v in raw:
        key = ("nan",) if math.isnan(v) else (v, math.copysign(1.0, v) < 0 if v == 0.0 else False)
        if key not in seen:
            seen.add(key)
            out.append(v)
    return out


def inputs(prover: Prover, name: str, values) -> list[list]:
    """Argument lists that may break what `name` promises, or the `require` of a function it calls."""
    if not in_doubt(prover, name):
        return []
    walk, out = prover.walks[name], {}
    fn = walk.tf.ast
    param_types = [walk.tf.param_types.get(p.node_id, p.type) for p in fn.params]
    float_idxs = [i for i, t in enumerate(param_types) if t in FLOAT_TYPES]
    for numbers in walk.where_in_doubt(ANSWERS):
        one = _Input(walk, values, numbers)
        try:
            args = [one.value(walk.entry.env[p.node_id], t) for p, t in zip(fn.params, param_types)]
        except _TooLong:
            continue
        out.setdefault(repr(args), args)
    if float_idxs and len(out) < ANSWERS:
        base_args = next(iter(out.values()), None)
        if base_args is None:
            one = _Input(walk, values, {})
            try:
                base_args = [one.value(walk.entry.env[p.node_id], t) for p, t in zip(fn.params, param_types)]
            except _TooLong:
                base_args = [values.make(t, 0) for t in param_types]
        cands = {
            i: _float_candidates(walk._narrow_f(walk.entry.env.get(fn.params[i].node_id), walk.entry), param_types[i])
            for i in float_idxs
        }
        # Single-parameter boundary sweeps first, then pairwise extreme combinations (absorption/underflow).
        for i in float_idxs:
            for v in cands[i]:
                trial = list(base_args)
                trial[i] = v
                out.setdefault(repr(trial), trial)
                if len(out) >= ANSWERS:
                    break
            if len(out) >= ANSWERS:
                break
        if len(float_idxs) >= 2 and len(out) < ANSWERS:
            i0, i1 = float_idxs[0], float_idxs[1]
            for v0 in cands[i0][:8]:
                for v1 in cands[i1][:6]:
                    trial = list(base_args)
                    trial[i0], trial[i1] = v0, v1
                    out.setdefault(repr(trial), trial)
                    if len(out) >= ANSWERS:
                        break
                if len(out) >= ANSWERS:
                    break
    return list(out.values())


def hints(typed):
    """What `autotest.find` tries first: the inputs that the prover is in doubt about."""
    prover = Prover(typed)
    return lambda name, values: inputs(prover, name, values)


def refuted(typed, path, prover: Prover, names) -> dict[str, list[tuple[Promise, Finding]]]:
    """{function: the promises that a call really broke, each with that call}"""
    test = AutoTest(typed, path, seconds=60.0, steps=CALL, patience=10.0, only_looks=True)
    found, own = {}, set(names)

    def entry_in_doubt():
        if "main" not in own:
            return False
        for name in own & reached({"main"}, what_runs(typed)):
            ensures, calls = prover.promises(name)
            if any(not p.proven for p in calls) or name == "main" and any(not p.proven for p in ensures):
                return True
        return False

    def work():
        # main has no generated arguments. A violation reached here is a real failing run,
        # even if the offending call belongs to a helper several frames below main.
        entry = test.findings.pop() if entry_in_doubt() and test.look([("main", [])], True) else None
        for name in names:
            tf, open_ = typed.functions[name], in_doubt(prover, name)
            if not open_:
                continue

            def breaks(promise):
                if promise.call_site is not None:
                    if entry and entry.call_site == promise.call_site:
                        return entry
                    return next((f for f in test.findings if f.call_site == promise.call_site), None)
                return next((f for f in test.findings if f.clause == f"ensure {promise.text}"), None)

            if name == "main" and entry:
                test.findings.append(entry)
            if name != "main" and test.usable(tf):
                kinds = test.kinds(tf)
                for args in inputs(prover, name, test.values) or [[]] * (not kinds):
                    if test.spent > ALL or all(map(breaks, open_)):
                        break
                    test.look([(name, args)], False)
                for size in range(MADE_UP * bool(kinds)):
                    if test.spent > ALL or all(map(breaks, open_)):
                        break
                    test.look([(name, [test.values.make(k, min(size, 6)) for k in kinds])], False)
            found[name] = [(p, breaks(p)) for p in open_ if breaks(p)]
            test.findings.clear()
    on_deep_stack(work)
    return found
