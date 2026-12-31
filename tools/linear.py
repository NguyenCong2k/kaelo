"""Can these statements about whole numbers all be true, and for which numbers? The arithmetic behind `tools/prove.py`.

A sum is `(((atom, factor), ...), constant)`. A formula is ("le", sum), which says sum <= 0, or ("and", parts) or ("or", parts).
"""
from __future__ import annotations

from fractions import Fraction
from itertools import islice
from math import gcd, lcm

TRUE, FALSE = ("and", ()), ("or", ())
WAYS = 24  # so many ways to make the choices are looked at for numbers
WISHES = (lambda n: 0, lambda n: 1, lambda n: 2, lambda n: n, lambda n: -n, lambda n: 5)  # for the n-th atom, if it may be that number


class GiveUp(Exception):
    """It takes too long, or the program does something that is not followed."""


class Fuel:
    """A count of steps, not of seconds: the same program always gets the same answer."""
    def __init__(self, steps):
        self.left = steps

    def part(self, steps):
        """Fuel for one question. What it burns is gone here too."""
        return _Part(self, steps)

    def burn(self, steps=1):
        self.left -= steps
        if self.left < 0:
            raise GiveUp("it takes too many steps")


class _Part(Fuel):
    def __init__(self, whole, steps):
        super().__init__(min(steps, whole.left))
        self.whole = whole

    def burn(self, steps=1):
        self.whole.burn(steps)
        super().burn(steps)


def is_number(v) -> bool:
    return isinstance(v, tuple) and isinstance(v[0], tuple)


def number(n):
    return (), n


def atom(a):
    return ((a, 1),), 0


def plus(x, y, factor=1):
    """x + factor * y"""
    terms = dict(x[0])
    for a, k in y[0]:
        terms[a] = terms.get(a, 0) + factor * k
    return tuple(sorted((a, k) for a, k in terms.items() if k)), x[1] + factor * y[1]


def times(x, k):
    return plus(number(0), x, k)


def le(x, y):
    """x <= y"""
    s = plus(x, y, -1)
    return s[1] <= 0 and TRUE or FALSE if not s[0] else ("le", s)


def lt(x, y):
    return le(plus(x, number(1)), y)


def eq(x, y):
    return both(le(x, y), le(y, x))


def both(*parts):
    flat = list(dict.fromkeys(q for p in parts for q in (p[1] if p[0] == "and" else (p,))))
    return FALSE if FALSE in flat else flat[0] if len(flat) == 1 else ("and", tuple(flat))


def either(*parts):
    flat = list(dict.fromkeys(q for p in parts for q in (p[1] if p[0] == "or" else (p,))))
    return TRUE if TRUE in flat else flat[0] if len(flat) == 1 else ("or", tuple(flat))


def negated(f):
    if f[0] == "le":
        return lt(number(0), f[1])
    return (either if f[0] == "and" else both)(*map(negated, f[1]))


def impossible(formulas, fuel) -> bool:
    """True: no whole numbers make all of them true. False: some may."""
    sums, choices = {}, []
    if not _take(formulas, sums, choices) or _no_solution(sums, fuel):
        return True
    if not choices:
        return False
    choices.reverse()
    choices = list(dict.fromkeys(choices))
    if len(choices) <= 2:
        return next(_search(sums, choices, fuel), None) is None
    return _cdcl_unsat(sums, choices, fuel)


def solutions(formulas, fuel):
    """{atom: number} that make all of them true: small numbers on every way first, then others. There may be more that
    are not found."""
    ways = []
    try:
        for sums in islice(_ways(formulas, fuel), WAYS):
            removed = []
            _no_solution(sums, fuel, removed)
            ways.append(removed)
    except GiveUp:
        pass  # those that were found are good
    for wish in WISHES:
        for removed in ways:
            found = _numbers(removed, wish)
            if found is not None:
                yield found


def _ways(formulas, fuel):
    """The sums that are left when every choice is made, for each way to make them that seems possible."""
    sums, choices = {}, []
    if not _take(formulas, sums, choices) or _no_solution(sums, fuel):
        return iter(())
    choices.reverse()  # what is asked stands at the end, and what the program did last is closest to it
    return _search(sums, list(dict.fromkeys(choices)), fuel)


def _take(formulas, sums, choices) -> bool:
    """Sorts them into sums and choices; False when one of them cannot be true."""
    for f in formulas:
        if f[0] == "or":
            if not f[1]:
                return False
            choices.append(f)
        elif f[0] == "and":
            if not _take(f[1], sums, choices):
                return False
        elif not _add(sums, f[1]):
            return False
    return True


def _add(sums, s) -> bool:
    """Of two statements about the same atoms only the stronger one is kept."""
    return _insert(sums, s)[0]


def _insert(sums, s) -> tuple[bool, bool]:
    """Return (consistent, strengthened) for the normalized integer row."""
    terms, constant = s
    if not terms:
        return constant <= 0, False
    d = gcd(*(k for _, k in terms))
    if d > 1:  # 2x + 1 <= 0 says x + 1 <= 0: the atoms are whole numbers
        terms, constant = tuple((a, k // d) for a, k in terms), -(-constant // d)
    strengthened = constant > sums.get(terms, constant - 1)
    if strengthened:
        sums[terms] = constant
    against = sums.get(tuple((a, -k) for a, k in terms))
    return (against is None or against + constant <= 0), strengthened


def _search(sums, choices, fuel):
    """`sums` alone are known to have a solution. What becomes of them once each choice is made?"""
    while choices:
        fuel.burn()
        best, waiting, learned = None, [], False
        todo = choices[::-1]
        while todo:
            c = todo.pop()
            alive = _alive(sums, c, fuel)
            if alive is None:
                continue  # it is true already
            if not alive:
                return
            if len(alive) == 1:  # no choice at all: what it says helps with those that follow
                sums, more = alive[0]
                todo += more[::-1]
                learned = True
                continue
            waiting.append(c)
            if best is None or len(alive) < len(best[1]):
                best = c, alive
        if best is not None and not learned:
            waiting.remove(best[0])
            for s, more in best[1]:
                yield from _search(s, more + waiting, fuel)
            return
        choices = waiting
    yield sums


def _alive(sums, choice, fuel):
    """(sums, further choices) for each part that is still possible; None when one of them is true already."""
    taken = []
    for part in choice[1]:
        s, more = dict(sums), []
        if _take((part,), s, more):
            if not more and s == sums:
                return None
            taken.append((s, more))
    return [x for x in taken if not _no_solution(_touched(x[0], sums), fuel)]


def _touched(sums, before) -> dict:
    """Those of `sums` that what is new since `before` can reach through the atoms that they share. `before` has a solution, so
    the others have one, whatever comes out here."""
    new = [t for t, c in sums.items() if before.get(t) != c]
    standing = {}
    for t in sums:
        for a, _ in t:
            standing.setdefault(a, []).append(t)
    found, seen = dict.fromkeys(new), set()
    while new:
        for a, _ in new.pop():
            if a not in seen:
                seen.add(a)
                for t in standing[a]:
                    if t not in found:
                        found[t] = None
                        new.append(t)
    return {t: c for t, c in sums.items() if t in found}


def _numbers(removed, wish) -> dict | None:
    """A number for each atom, the one removed last first: what it was removed from says between which it lies."""
    found = {}
    for a, sums in reversed(removed):
        low, high = None, None
        for terms, constant in sums:
            k = dict(terms)[a]
            rest = constant + sum(n * found.setdefault(b, 0) for b, n in terms if b != a)
            if k > 0:
                high = -rest // k if high is None else min(high, -rest // k)
            else:
                low = -(-rest // -k) if low is None else max(low, -(-rest // -k))
        x = wish(len(found))
        x = x if low is None else max(x, low)
        found[a] = x if high is None else min(x, high)
        if low is not None and found[a] < low:
            return None  # only a fraction lies between them
    return found


def _dbm_and_equalities(sums: dict, lo: dict, hi: dict, fuel) -> tuple[dict[int, tuple[int, int]], bool]:
    """Sparse Difference Bound Matrix (DBM) over `u - v <= d` constraints:
    - Detects every negative cycle in O(V*E) via Bellman-Ford (super-source 0).
    - Closes unary bounds through the difference graph to a fixed point (`lo`/`hi` are updated in place).
    - Extracts all implied difference equalities (including transitive zero cycles) from
      strongly connected components of tight (zero reduced-cost) edges as a union-find map
      `a -> (root, offset)` meaning `x_a == x_root + offset`.
    Returns (rep_map, True if impossible)."""
    edges: dict[tuple[int, int], int] = {}
    nodes: set[int] = set()
    for terms, c in sums.items():
        if len(terms) == 2:
            (a, ka), (b, kb) = terms
            if ka == 1 and kb == -1:
                u, v, d = a, b, -c  # a - b <= -c
            elif ka == -1 and kb == 1:
                u, v, d = b, a, -c  # b - a <= -c
            else:
                continue
            nodes.add(u)
            nodes.add(v)
            if (u, v) not in edges or d < edges[u, v]:
                edges[u, v] = d
    if not edges:
        return {}, False
    edge_list = list(edges.items())
    node_list = list(nodes)
    # Bellman-Ford potential p: p[u] <= p[v] + d for every constraint x_u - x_v <= d.
    # A relaxation on the n-th pass is exactly a negative cycle -> no integer solution.
    p = dict.fromkeys(node_list, 0)
    for step in range(len(node_list)):
        changed = False
        fuel.burn(len(edge_list))
        for (u, v), d in edge_list:
            if p[u] > p[v] + d:
                p[u] = p[v] + d
                changed = True
        if not changed:
            break
        if step == len(node_list) - 1:
            return {}, True
    # Propagate unary bounds to a fixed point. Without a negative cycle, simple paths have
    # at most len(nodes)-1 edges, so this many passes is complete for difference constraints.
    if lo or hi:
        for _ in range(max(1, len(node_list))):
            changed = False
            fuel.burn(len(edge_list))
            for (u, v), d in edge_list:
                if v in hi:
                    b = hi[v] + d
                    if u not in hi or b < hi[u]:
                        hi[u] = b
                        changed = True
                        if u in lo and lo[u] > b:
                            return {}, True
                if u in lo:
                    b = lo[u] - d
                    if v not in lo or b > lo[v]:
                        lo[v] = b
                        changed = True
                        if v in hi and b > hi[v]:
                            return {}, True
            if not changed:
                break
    # Tight edges (zero reduced cost) form non-negative weights; an equality holds exactly
    # between atoms in the same strongly connected component of tight edges.
    tight = {n: [] for n in node_list}
    for (u, v), d in edge_list:
        if d + p[v] - p[u] == 0:
            tight[v].append(u)  # standard edge v -> u
    rev = {n: [] for n in node_list}
    for u in node_list:
        for v in tight[u]:
            rev[v].append(u)
    seen: set = set()
    order: list = []
    for start in node_list:
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, 0)]
        while stack:
            u, i = stack[-1]
            if i < len(tight[u]):
                stack[-1] = (u, i + 1)
                v = tight[u][i]
                if v not in seen:
                    seen.add(v)
                    stack.append((v, 0))
            else:
                order.append(u)
                stack.pop()
    rep: dict[int, tuple[int, int]] = {}
    seen.clear()
    for start in reversed(order):
        if start in seen:
            continue
        seen.add(start)
        comp, stack = [], [start]
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in rev[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(comp) < 2:
            continue
        root = min(comp)
        for a in comp:
            if a != root:
                rep[a] = (root, p[a] - p[root])
    return rep, False

def _tighten(sums: dict, fuel) -> tuple[dict, dict[int, int], dict[int, int], bool]:
    """Fast integer interval propagation, sparse DBM closure, and pinned/difference-equality substitution before Fourier-Motzkin.
    Returns (possibly simplified sums, lo, hi, True if definitely impossible)."""
    lo: dict[int, int] = {}
    hi: dict[int, int] = {}
    for terms, c in sums.items():
        if len(terms) == 1:
            a, k = terms[0]
            if k == 1:
                hi[a] = -c if a not in hi else min(hi[a], -c)
            else:
                lo[a] = c if a not in lo else max(lo[a], c)
            if a in lo and a in hi and lo[a] > hi[a]:
                return sums, lo, hi, True
    rep, bad = _dbm_and_equalities(sums, lo, hi, fuel)
    if bad:
        return sums, lo, hi, True
    if lo or hi:
        for _ in range(3):
            changed = False
            fuel.burn(len(sums))
            for terms, c in sums.items():
                if len(terms) <= 1:
                    continue
                missing = 0
                miss_a = miss_k = 0
                total = c
                for a, k in terms:
                    b = lo.get(a) if k > 0 else hi.get(a)
                    if b is None:
                        missing += 1
                        if missing > 1:
                            break
                        miss_a, miss_k = a, k
                    else:
                        total += k * b
                if missing > 1:
                    continue
                if missing == 0:
                    if total > 0:
                        return sums, lo, hi, True
                    for a, k in terms:
                        rest = total - k * (lo[a] if k > 0 else hi[a])
                        if k > 0:
                            bound = (-rest) // k
                            if a not in hi or bound < hi[a]:
                                hi[a] = bound
                                changed = True
                                if a in lo and lo[a] > bound:
                                    return sums, lo, hi, True
                        else:
                            m = -k
                            bound = (rest + m - 1) // m
                            if a not in lo or bound > lo[a]:
                                lo[a] = bound
                                changed = True
                                if a in hi and bound > hi[a]:
                                    return sums, lo, hi, True
                else:
                    if miss_k > 0:
                        bound = (-total) // miss_k
                        if miss_a not in hi or bound < hi[miss_a]:
                            hi[miss_a] = bound
                            changed = True
                            if miss_a in lo and lo[miss_a] > bound:
                                return sums, lo, hi, True
                    else:
                        m = -miss_k
                        bound = (total + m - 1) // m
                        if miss_a not in lo or bound > lo[miss_a]:
                            lo[miss_a] = bound
                            changed = True
                            if miss_a in hi and bound > hi[miss_a]:
                                return sums, lo, hi, True
            if not changed:
                break
    pinned = {a: v for a, v in lo.items() if hi.get(a) == v}
    if not pinned and not rep:
        return sums, lo, hi, False
    reduced: dict = {}
    for terms, c in sums.items():
        acc: dict[int, int] = {}
        const = c
        for a, k in terms:
            if a in pinned:
                const += k * pinned[a]
            elif a in rep:
                r, off = rep[a]
                if r in pinned:
                    const += k * (pinned[r] + off)
                else:
                    acc[r] = acc.get(r, 0) + k
                    const += k * off
            else:
                acc[a] = acc.get(a, 0) + k
        rest_terms = tuple(sorted((a, k) for a, k in acc.items() if k))
        if not _add(reduced, (rest_terms, const)):
            return reduced, {}, {}, True
    new_lo: dict[int, int] = {}
    new_hi: dict[int, int] = {}
    for a, v in lo.items():
        if a in pinned:
            continue
        r, off = rep.get(a, (a, 0))
        if r not in pinned:
            b = v - off
            new_lo[r] = b if r not in new_lo else max(new_lo[r], b)
    for a, v in hi.items():
        if a in pinned:
            continue
        r, off = rep.get(a, (a, 0))
        if r not in pinned:
            b = v - off
            new_hi[r] = b if r not in new_hi else min(new_hi[r], b)
    for a in new_lo:
        if a in new_hi and new_lo[a] > new_hi[a]:
            return reduced, new_lo, new_hi, True
    return reduced, new_lo, new_hi, False


def _mir_cuts(sums: dict, lo: dict[int, int], hi: dict[int, int], fuel) -> tuple[bool, bool]:
    """Exact super-additive integer MIR / Chvatal-Gomory cuts on bounded multi-term rows.
    For `sum w_k u_k <= b` (`u_k >= 0` int, `w_k >= 0`), any divisor `d >= 2` with
    `b = q0 * d + r0` (`0 < r0 < d`, `s = d - r0`) yields valid integer cut
    `sum ((w_k // d) * s + max(0, (w_k % d) - r0)) * u_k <= q0 * s`.
    Returns (added_any, True if definitely impossible)."""
    if not (lo or hi) or not any(abs(k) > 1 for t in sums for _, k in t):
        return False, False
    added, budget = False, 24
    for terms, c in list(sums.items()):
        if budget <= 0:
            break
        if not (2 <= len(terms) <= 8):
            continue
        b = -c
        ok = True
        divs: list[int] = []
        for a, k in terms:
            bnd = lo.get(a) if k > 0 else hi.get(a)
            if bnd is None or abs(bnd) > 1_000_000_000_000:
                ok = False
                break
            b -= k * bnd
            w = k if k > 0 else -k
            if w >= 2 and w not in divs and len(divs) < 4:
                divs.append(w)
        if not ok or not divs:
            continue
        if b < 0:
            return added, True
        if b == 0:
            continue
        for d in divs:
            if budget <= 0:
                break
            q0, r0 = divmod(b, d)
            if r0 == 0:
                continue
            s = d - r0
            new_terms = []
            new_c = -q0 * s
            for a, k in terms:
                w = k if k > 0 else -k
                g = (w // d) * s + max(0, (w % d) - r0)
                if g == 0:
                    continue
                if k > 0:
                    new_terms.append((a, g))
                    new_c -= g * lo[a]
                else:
                    new_terms.append((a, -g))
                    new_c += g * hi[a]
            if not new_terms:
                if new_c > 0:
                    return added, True
                continue
            fuel.burn()
            consistent, strengthened = _insert(sums, (tuple(new_terms), new_c))
            if not consistent:
                return True, True
            if strengthened:
                added = True
                budget -= 1
    return added, False


def _certify_farkas_int(rows: list, lo: dict[int, int], hi: dict[int, int], y_int: list[int]) -> bool:
    """100% exact Python-integer Farkas certificate verifier.
    Each row `(terms, c)` states `sum(k * x_a) + c <= 0`, and `lo[a] <= x_a <= hi[a]`.
    For any `y_int[i] >= 0`, summing `y_i * (row_i)` proves `net_c + sum(rc_a * x_a) <= 0`.
    Lower-bounding every `rc_a * x_a` via `lo`/`hi` proves `0 >= bound`; if `bound > 0`, UNSAT.
    A malformed certificate (wrong length or a negative multiplier) is rejected, never repaired."""
    if len(y_int) != len(rows) or any(y < 0 for y in y_int):
        return False
    net_c = 0
    rc: dict[int, int] = {}
    for yv, (terms, c) in zip(y_int, rows):
        if yv == 0:
            continue
        net_c += yv * c
        for a, k in terms:
            rc[a] = rc.get(a, 0) + yv * k
    for a, r in rc.items():
        if r > 0:
            if a not in lo:
                return False
            net_c += r * lo[a]
        elif r < 0:
            if a not in hi:
                return False
            net_c += r * hi[a]
    return net_c > 0


def _farkas_unsat(sums: dict, lo: dict[int, int], hi: dict[int, int], fuel) -> bool:
    """Pure-Python Phase-I Primal Simplex oracle + exact integer Farkas dual certification.
    Never trusts floating-point Simplex directly: returns True ONLY when `_certify_farkas_int`
    proves `0 >= bound > 0` in exact arbitrary-precision Python integers."""
    rows = list(sums.items())
    m = len(rows)
    if m < 3 or m > 80:
        return False
    atoms = sorted({a for t, _ in rows for a, _ in t})
    if not atoms or len(atoms) > 50:
        return False
    # Map each atom to shifted non-negative variable(s) u >= 0
    col_map: dict[int, tuple] = {}
    p = 0
    for a in atoms:
        if a in lo and abs(lo[a]) <= 1_000_000_000_000:
            col_map[a] = ("lo", p, lo[a])
            p += 1
        elif a in hi and abs(hi[a]) <= 1_000_000_000_000:
            col_map[a] = ("hi", p, hi[a])
            p += 1
        else:
            col_map[a] = ("free", p, p + 1)
            p += 2
    t_col = p
    s_start = p + 1
    rhs_col = p + 1 + m
    ncols = rhs_col + 1
    # Build Phase-I tableau: A u - t + I s = b, minimize z = t  (obj: z - t = 0)
    tab = [[0.0] * ncols for _ in range(m + 1)]
    min_b, pivot_r = 0.0, -1
    for i, (terms, c) in enumerate(rows):
        row = tab[i]
        rhs = float(-c)
        for a, k in terms:
            spec = col_map[a]
            if spec[0] == "lo":
                row[spec[1]] += float(k)
                rhs -= float(k * spec[2])
            elif spec[0] == "hi":
                row[spec[1]] -= float(k)
                rhs -= float(k * spec[2])
            else:
                row[spec[1]] += float(k)
                row[spec[2]] -= float(k)
        row[t_col] = -1.0
        row[s_start + i] = 1.0
        row[rhs_col] = rhs
        if rhs < min_b:
            min_b, pivot_r = rhs, i
    if pivot_r < 0 or min_b >= -1e-9:
        return False  # u = 0 is already real-feasible
    tab[m][t_col] = -1.0
    basis = [s_start + i for i in range(m)]

    def pivot(pr: int, pc: int) -> None:
        prow = tab[pr]
        inv = 1.0 / prow[pc]
        for j in range(ncols):
            prow[j] *= inv
        prow[pc] = 1.0
        for i in range(m + 1):
            if i == pr:
                continue
            r = tab[i]
            fac = r[pc]
            if abs(fac) <= 1e-15:
                continue
            for j in range(ncols):
                r[j] -= fac * prow[j]
            r[pc] = 0.0
        basis[pr] = pc

    pivot(pivot_r, t_col)
    max_pivots = min(180, 4 * (m + p))
    bland_at = max_pivots // 2
    for step in range(max_pivots):
        if tab[m][rhs_col] <= 1e-9:
            return False  # real-feasible
        obj = tab[m]
        enter = -1
        if step < bland_at:
            best_v = 1e-9
            for j in range(rhs_col):
                if obj[j] > best_v:
                    best_v, enter = obj[j], j
        else:
            for j in range(rhs_col):
                if obj[j] > 1e-9:
                    enter = j
                    break
        if enter < 0:
            break  # optimal!
        leave = -1
        best_ratio = float("inf")
        best_var = ncols
        for i in range(m):
            a_ic = tab[i][enter]
            if a_ic > 1e-9:
                ratio = tab[i][rhs_col] / a_ic
                if ratio < best_ratio - 1e-11 or (abs(ratio - best_ratio) <= 1e-11 and basis[i] < best_var):
                    best_ratio, leave, best_var = ratio, i, basis[i]
        if leave < 0:
            return False
        fuel.burn(m)
        pivot(leave, enter)
    if tab[m][rhs_col] <= 1e-9:
        return False
    y_f = [max(0.0, -tab[m][s_start + i]) for i in range(m)]
    if not any(v > 1e-11 for v in y_f):
        return False
    # Exact certification attempt 1: rational reconstruction (handles unbounded variables too)
    fracs = [Fraction(v).limit_denominator(10_000) if v > 1e-11 else Fraction(0) for v in y_f]
    den = 1
    for f in fracs:
        den = lcm(den, f.denominator)
        if den > 1_000_000_000_000:
            den = 0
            break
    if den and _certify_farkas_int(rows, lo, hi, [int(f * den) for f in fracs]):
        return True
    # Exact certification attempt 2: fixed-point 2^20 integer dual scaling
    scale = 1 << 20
    return _certify_farkas_int(rows, lo, hi, [max(0, round(v * scale)) for v in y_f])


def _cdcl_unsat(base_sums: dict, choices: list, fuel) -> bool:
    """Conflict-driven clause learning & non-chronological backjumping for `impossible()`.
    Tracks exact decision-level dependencies for every active branch and unit implication,
    learns sound nogoods (subsets of decision literals mutually inconsistent with `base_sums`),
    and backjumps over irrelevant decisions."""
    nogoods: list[frozenset] = []
    nogood_set: set[frozenset] = set()
    dec_lits: dict[int, tuple] = {}

    def learn(core_levels: frozenset[int]) -> None:
        if not (1 <= len(core_levels) <= 6) or len(nogoods) >= 128:
            return
        if not all(l in dec_lits for l in core_levels):
            return
        ng = frozenset(dec_lits[l] for l in core_levels)
        if 1 <= len(ng) <= 6 and ng not in nogood_set:
            nogood_set.add(ng)
            nogoods.append(ng)

    def _choice_unsat(trail: list[tuple[tuple, frozenset[int]]], keep: frozenset[int], choice) -> bool:
        s0 = dict(base_sums)
        for lit, d in trail:
            if d <= keep and not _take((lit,), s0, []):
                return True
        if _no_solution(_touched(s0, base_sums), fuel):
            return True
        for part in choice[1]:
            s = dict(s0)
            if _take((part,), s, []) and not _no_solution(_touched(s, s0), fuel):
                return False
        return True

    def minimize_conflict(trail: list[tuple[tuple, frozenset[int]]], origin: frozenset[int],
                          all_deps: frozenset[int], choice) -> frozenset[int]:
        removable = sorted(all_deps - origin, reverse=True)
        if not removable or len(all_deps) > 12:
            return all_deps
        core = set(all_deps)
        for lvl in removable:
            trial = frozenset(core - {lvl})
            if _choice_unsat(trail, trial, choice):
                core.discard(lvl)
        return frozenset(core)

    def solve(sums: dict, waiting_items: list[tuple[tuple, frozenset[int]]],
              trail: list[tuple[tuple, frozenset[int]]], active_deps: dict[tuple, frozenset[int]],
              level: int) -> tuple[bool, frozenset[int]]:
        """Returns (is_unsat, conflict_decision_levels)."""
        cur_sums = sums
        cur_trail = list(trail)
        cur_active = dict(active_deps)
        items = list(waiting_items)
        while items:
            fuel.burn()
            # Check if any learned nogood is already fully active
            for ng in nogoods:
                if ng <= cur_active.keys():
                    return True, frozenset().union(*(cur_active[lit] for lit in ng))
            best = None  # (idx_item, alive_list, dead_deps_union)
            next_items: list[tuple[tuple, frozenset[int]]] = []
            learned_unit = False
            todo = items[::-1]
            while todo:
                c, origin = todo.pop()
                alive = []
                dead_deps = origin
                satisfied = False
                for part in c[1]:
                    # Fast nogood prune on candidate branch `part`
                    pruned = False
                    for ng in nogoods:
                        if part in ng and len(ng) <= len(cur_active) + 1:
                            if all(lit == part or lit in cur_active for lit in ng):
                                dead_deps |= frozenset().union(*(cur_active[lit] for lit in ng if lit != part))
                                pruned = True
                                break
                    if pruned:
                        continue
                    s, more = dict(cur_sums), []
                    if not _take((part,), s, more):
                        if cur_trail:
                            dead_deps |= frozenset().union(*(d for _, d in cur_trail))
                        continue
                    if not more and s == cur_sums:
                        satisfied = True
                        break
                    if _no_solution(_touched(s, cur_sums), fuel):
                        if cur_trail:
                            dead_deps |= frozenset().union(*(d for _, d in cur_trail))
                        continue
                    alive.append((part, s, more))
                if satisfied:
                    continue
                if not alive:
                    if level >= 2 and len(dead_deps) >= 2:
                        dead_deps = minimize_conflict(cur_trail, origin, dead_deps, c)
                    learn(dead_deps)
                    return True, dead_deps
                if len(alive) == 1:
                    part, s, more = alive[0]
                    cur_sums = s
                    cur_trail.append((part, dead_deps))
                    if part not in cur_active or len(dead_deps) < len(cur_active[part]):
                        cur_active[part] = dead_deps
                    for mc in reversed(more):
                        todo.append((mc, dead_deps))
                    learned_unit = True
                    continue
                next_items.append((c, origin))
                if best is None or len(alive) < len(best[1]):
                    best = ((c, origin), alive, dead_deps)
            if best is not None and not learned_unit:
                chosen_item, alive, pre_dead_deps = best
                next_items.remove(chosen_item)
                next_lvl = level + 1
                combined = pre_dead_deps
                for part, s, more in alive:
                    dec_lits[next_lvl] = part
                    lvl_dep = frozenset((next_lvl,))
                    child_trail = [*cur_trail, (part, lvl_dep)]
                    child_active = {**cur_active, part: lvl_dep}
                    child_items = [(mc, lvl_dep) for mc in more] + next_items
                    unsat, core = solve(s, child_items, child_trail, child_active, next_lvl)
                    dec_lits.pop(next_lvl, None)
                    if not unsat:
                        return False, frozenset()
                    if next_lvl not in core:
                        # Non-chronological backjump: this conflict did not depend on `next_lvl`!
                        return True, core
                    combined |= core - lvl_dep
                learn(combined)
                return True, combined
            items = next_items
        return False, frozenset()

    unsat, _ = solve(base_sums, [(c, frozenset()) for c in choices], [], {}, 0)
    return unsat


def _no_solution(sums, fuel, removed=None) -> bool:
    """Fourier and Motzkin: remove one atom after the other. What is left contradicts itself, or not.
    `removed` gets each atom with the sums it stood in."""
    sums = dict(sums)
    lo: dict[int, int] = {}
    hi: dict[int, int] = {}
    tried_farkas = False
    if removed is None:
        sums, lo, hi, bad = _tighten(sums, fuel)
        if bad:
            return True
        if sums:
            added, bad = _mir_cuts(sums, lo, hi, fuel)
            if bad:
                return True
            if added:
                sums, lo, hi, bad = _tighten(sums, fuel)
                if bad:
                    return True
    while sums:
        fuel.burn(len(sums))
        same = next(((t, c) for t, c in sums.items() if sums.get(tuple((a, -k) for a, k in t)) == -c and any(abs(k) == 1 for _, k in t)), None)
        if same:  # an equation tells what one atom is
            terms, constant = same
            a, k = next((a, k) for a, k in terms if abs(k) == 1)
            value = times((tuple(x for x in terms if x[0] != a), constant), -k)
            if removed is not None:
                removed.append((a, [x for x in sums.items() if a in dict(x[0])]))
            inside, sums = _parted(sums, a)
            if not all(_add(sums, plus((tuple(x for x in t if x[0] != a), c), value, n)) for n, (t, c) in inside):
                return True
            continue
        up, down = {}, {}
        for t in sums:
            for a, k in t:
                side = up if k > 0 else down
                side[a] = side.get(a, 0) + 1
        a = min(up.keys() | down.keys(), key=lambda a: (up.get(a, 0) * down.get(a, 0) - up.get(a, 0) - down.get(a, 0), a))
        fill = up.get(a, 0) * down.get(a, 0)
        if removed is None and not tried_farkas and fill > 12 and len(sums) >= 8:
            tried_farkas = True
            cur_lo, cur_hi = {}, {}
            for t, c in sums.items():
                if len(t) == 1:
                    va, vk = t[0]
                    if vk == 1:
                        cur_hi[va] = -c if va not in cur_hi else min(cur_hi[va], -c)
                    else:
                        cur_lo[va] = c if va not in cur_lo else max(cur_lo[va], c)
            if _farkas_unsat(sums, cur_lo, cur_hi, fuel):
                return True
        fuel.burn(fill)
        inside, sums = _parted(sums, a)
        if removed is not None:
            removed.append((a, [x for _, x in inside]))
        below = [x for x in inside if x[0] < 0]
        for n, x in inside:
            if n > 0 and not all(_add(sums, plus(times(x, -m), y, n)) for m, y in below):
                return True
    return False


def _parted(sums, a):
    """The sums in which the atom `a` stands, each with its factor, and the others."""
    inside, others = [], {}
    for t, c in sums.items():
        n = next((k for b, k in t if b == a), None)
        if n is None:
            others[t] = c
        else:
            inside.append((n, (t, c)))
    return inside, others
