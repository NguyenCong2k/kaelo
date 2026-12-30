"""Can these statements about whole numbers all be true, and for which numbers? The arithmetic behind `tools/prove.py`.

A sum is `(((atom, factor), ...), constant)`. A formula is ("le", sum), which says sum <= 0, or ("and", parts) or ("or", parts).
"""
from __future__ import annotations

from itertools import islice
from math import gcd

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
    return next(_ways(formulas, fuel), None) is None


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
    terms, constant = s
    if not terms:
        return constant <= 0
    d = gcd(*(k for _, k in terms))
    if d > 1:  # 2x + 1 <= 0 says x + 1 <= 0: the atoms are whole numbers
        terms, constant = tuple((a, k // d) for a, k in terms), -(-constant // d)
    if constant > sums.get(terms, constant - 1):
        sums[terms] = constant
    against = sums.get(tuple((a, -k) for a, k in terms))
    return against is None or against + constant <= 0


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
    - Detects negative cycles in O(V*E) via Bellman-Ford.
    - Propagates difference bounds into unary `lo`/`hi` intervals.
    - Extracts exact difference equalities `u == v + d` as a union-find map `a -> (root, offset)`.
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
    # Check 2-cycles and collect direct equalities u - v <= d and v - u <= -d
    rep: dict[int, tuple[int, int]] = {}

    def find(a: int) -> tuple[int, int]:
        r, off = rep.get(a, (a, 0))
        if r != a:
            r2, off2 = find(r)
            rep[a] = (r2, off + off2)
            return rep[a]
        return r, off

    for (u, v), d in edges.items():
        rev = edges.get((v, u))
        if rev is not None:
            if d + rev < 0:
                return {}, True
            if d + rev == 0:
                ru, ou = find(u)
                rv, ov = find(v)
                if ru == rv:
                    if ou != ov + d:
                        return {}, True
                elif ru < rv:
                    rep[rv] = (ru, ou - ov - d)
                else:
                    rep[ru] = (rv, ov + d - ou)
    # Propagate difference bounds into unary lo/hi (u - v <= d => hi[u] <= hi[v] + d, lo[v] >= lo[u] - d)
    if lo or hi:
        for _ in range(3):
            changed = False
            fuel.burn(len(edges))
            for (u, v), d in edges.items():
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
    # Bellman-Ford negative cycle detection (potential function p[u] - p[v] <= d)
    if len(edges) >= 3:
        pot = {n: 0 for n in nodes}
        edge_list = list(edges.items())
        n_nodes = len(nodes)
        for step in range(n_nodes):
            fuel.burn(len(edge_list))
            updated = False
            for (u, v), d in edge_list:
                if pot[u] > pot[v] + d:
                    pot[u] = pot[v] + d
                    updated = True
            if not updated:
                break
            if step == n_nodes - 1:
                return {}, True  # negative cycle => no solution
    return {a: find(a) for a in list(rep)}, False


def _tighten(sums: dict, fuel) -> tuple[dict, bool]:
    """Fast integer interval propagation, sparse DBM closure, and pinned/difference-equality substitution before Fourier-Motzkin.
    Returns (possibly simplified sums, True if definitely impossible)."""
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
                return sums, True
    rep, bad = _dbm_and_equalities(sums, lo, hi, fuel)
    if bad:
        return sums, True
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
                        return sums, True
                    for a, k in terms:
                        rest = total - k * (lo[a] if k > 0 else hi[a])
                        if k > 0:
                            bound = (-rest) // k
                            if a not in hi or bound < hi[a]:
                                hi[a] = bound
                                changed = True
                                if a in lo and lo[a] > bound:
                                    return sums, True
                        else:
                            m = -k
                            bound = (rest + m - 1) // m
                            if a not in lo or bound > lo[a]:
                                lo[a] = bound
                                changed = True
                                if a in hi and bound > hi[a]:
                                    return sums, True
                else:
                    if miss_k > 0:
                        bound = (-total) // miss_k
                        if miss_a not in hi or bound < hi[miss_a]:
                            hi[miss_a] = bound
                            changed = True
                            if miss_a in lo and lo[miss_a] > bound:
                                return sums, True
                    else:
                        m = -miss_k
                        bound = (total + m - 1) // m
                        if miss_a not in lo or bound > lo[miss_a]:
                            lo[miss_a] = bound
                            changed = True
                            if miss_a in hi and bound > hi[miss_a]:
                                return sums, True
            if not changed:
                break
    pinned = {a: v for a, v in lo.items() if hi.get(a) == v}
    if not pinned and not rep:
        return sums, False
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
            return reduced, True
    return reduced, False


def _no_solution(sums, fuel, removed=None) -> bool:
    """Fourier and Motzkin: remove one atom after the other. What is left contradicts itself, or not.
    `removed` gets each atom with the sums it stood in."""
    sums = dict(sums)
    if removed is None:
        sums, bad = _tighten(sums, fuel)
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
        fuel.burn(up.get(a, 0) * down.get(a, 0))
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
