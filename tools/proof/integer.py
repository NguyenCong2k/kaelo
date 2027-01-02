"""Integer bounds and McCormick envelope facts mixed into the symbolic walker."""
from __future__ import annotations

from tools.linear import le, number, plus, times


class IntegerProofs:
    def _sum_bounds(self, x, state) -> tuple[int | None, int | None]:
        """Sound constant bounds `(lo, hi)` for a linear sum from top-level facts in `state`."""
        terms, off = x
        atom_lo: dict[int, int] = {}
        atom_hi: dict[int, int] = {}
        stack = [f for f in state.facts if f[0] != "wide"]
        while stack:
            f = stack.pop()
            if f[0] == "and":
                stack.extend(f[1])
            elif f[0] == "le":
                fact_terms, c = f[1]
                if len(fact_terms) != 1:
                    continue
                v, k = fact_terms[0]
                if k > 0:
                    b = (-c) // k
                    atom_hi[v] = min(atom_hi[v], b) if v in atom_hi else b
                elif k < 0:
                    m = -k
                    b = (c + m - 1) // m
                    atom_lo[v] = max(atom_lo[v], b) if v in atom_lo else b
        lo, hi = off, off
        for v, k in terms:
            range_lo, range_hi = self.ranges.get(v, (None, None))
            if range_lo is not None and abs(range_lo) > 1_000_000_000:
                range_lo = None
            if range_hi is not None and abs(range_hi) > 1_000_000_000:
                range_hi = None
            if v in atom_lo:
                range_lo = atom_lo[v] if range_lo is None else max(range_lo, atom_lo[v])
            if v in atom_hi:
                range_hi = atom_hi[v] if range_hi is None else min(range_hi, atom_hi[v])
            if k > 0:
                lo = None if lo is None or range_lo is None else lo + k * range_lo
                hi = None if hi is None or range_hi is None else hi + k * range_hi
            else:
                lo = None if lo is None or range_hi is None else lo + k * range_hi
                hi = None if hi is None or range_lo is None else hi + k * range_lo
        if lo is not None and abs(lo) > 1_000_000_000:
            lo = None
        if hi is not None and abs(hi) > 1_000_000_000:
            hi = None
        if lo is not None and hi is not None and lo > hi:
            return None, None
        return lo, hi

    def _mccormick(self, a, b, r, state) -> list:
        """Exact McCormick bilinear envelope inequalities for integer `r == a * b` over `[la, ua] x [lb, ub]`."""
        la, ua = self._sum_bounds(a, state)
        lb, ub = self._sum_bounds(b, state)
        if la is None and ua is None and lb is None and ub is None:
            return []
        out = []
        if la is not None and lb is not None:
            out.append(le(plus(plus(times(a, lb), times(b, la)), number(-la * lb)), r))
        if ua is not None and ub is not None:
            out.append(le(plus(plus(times(a, ub), times(b, ua)), number(-ua * ub)), r))
        if la is not None and ub is not None:
            out.append(le(r, plus(plus(times(a, ub), times(b, la)), number(-la * ub))))
        if ua is not None and lb is not None:
            out.append(le(r, plus(plus(times(a, lb), times(b, ua)), number(-ua * lb))))
        if la is not None and ua is not None and lb is not None and ub is not None:
            corners = (la * lb, la * ub, ua * lb, ua * ub)
            out += [le(number(min(corners)), r), le(r, number(max(corners)))]
        return out
