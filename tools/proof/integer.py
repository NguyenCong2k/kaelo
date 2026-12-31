"""Integer bounds and McCormick envelope facts mixed into the symbolic walker."""
from __future__ import annotations

from tools.linear import le, number, plus, times


class IntegerProofs:
    def _sum_bounds(self, x, state) -> tuple[int | None, int | None]:
        """Fast sound constant bounds `(lo, hi)` for a 1-atom linear sum from top-level facts in `state`."""
        terms, off = x
        if len(terms) != 1:
            return None, None
        v, k = terms[0]
        lo_v, hi_v = self.ranges.get(v, (None, None))
        if lo_v is not None and abs(lo_v) > 1_000_000_000:
            lo_v = None
        if hi_v is not None and abs(hi_v) > 1_000_000_000:
            hi_v = None
        stack = [f for f in state.facts if f[0] != "wide"]
        while stack:
            f = stack.pop()
            if f[0] == "and":
                stack.extend(f[1])
            elif f[0] == "le" and len(f[1][0]) == 1:
                (v2, ck), c = f[1][0][0], f[1][1]
                if v2 == v:
                    if ck > 0:
                        b = (-c) // ck
                        hi_v = b if hi_v is None else min(hi_v, b)
                    else:
                        m = -ck
                        b = (c + m - 1) // m
                        lo_v = b if lo_v is None else max(lo_v, b)
        lo = (None if lo_v is None else k * lo_v + off) if k > 0 else (None if hi_v is None else k * hi_v + off)
        hi = (None if hi_v is None else k * hi_v + off) if k > 0 else (None if lo_v is None else k * lo_v + off)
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
