"""Independent mathematical oracles for the prover's arithmetic.

These tests intentionally do not reuse the prover's own algorithms:
- float intervals are checked against exact-rational IEEE rounding and independently sampled
  values (including NaN, infinities, signed zero, subnormals and overflow);
- linear/DBM/Farkas/MIR routines are checked against brute-force integer models and an
  independent exact certificate verifier;
- CDCL/boolean choices are checked against exhaustive truth evaluation.
"""
import itertools
import math
import random
import struct
import unittest
from fractions import Fraction

from tools import floats as fl
from tools import linear as lin


F32_MAX = struct.unpack("<f", struct.pack("<f", 3.4028234663852886e+38))[0]
F64_MAX = 1.7976931348623157e+308
F32_MIN_SUB = 2.0 ** -149
F64_MIN_SUB = 5e-324


def _nearest_f32(q: Fraction) -> float:
    """Independent round-to-nearest-even binary32 conversion for an exact rational."""
    if q == 0:
        return 0.0
    sign = -1.0 if q < 0 else 1.0
    q = abs(q)
    n, d = q.numerator, q.denominator
    e = n.bit_length() - d.bit_length()
    if e >= 0:
        if (n >> e) < d:
            e -= 1
    elif (n << (-e)) < d:
        e -= 1
    if e > 127:
        return sign * math.inf
    if e < -126:
        scale = Fraction(1, 1 << 149)
    else:
        scale = Fraction(1 << (e - 23), 1) if e >= 23 else Fraction(1, 1 << (23 - e))
    units = q / scale
    low = units.numerator // units.denominator
    rest = units - low
    if rest > Fraction(1, 2) or (rest == Fraction(1, 2) and low & 1):
        low += 1
    if e == 127 and low >= (1 << 24):
        return sign * math.inf
    return sign * float(low * scale)


def _nearest(q: Fraction, typ: str) -> float:
    if typ == "f32":
        return _nearest_f32(q)
    try:
        return float(q)
    except OverflowError:
        return math.inf if q > 0 else -math.inf


def _f32(x: float) -> float:
    if math.isnan(x):
        return math.nan
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError:
        return math.copysign(math.inf, x)


def _finite_result(op: str, a: float, b: float, typ: str) -> float:
    q = {"+": lambda: Fraction(a) + Fraction(b),
         "-": lambda: Fraction(a) - Fraction(b),
         "*": lambda: Fraction(a) * Fraction(b),
         "/": lambda: Fraction(a) / Fraction(b)}[op]()
    # Fraction has no negative zero. Preserve the IEEE sign for exact zero results.
    if q == 0:
        if op in ("*", "/"):
            return math.copysign(0.0, math.copysign(1.0, a) * math.copysign(1.0, b))
        return a + b if op == "+" else a - b
    return _nearest(q, typ)


def _oracle_op(op: str, a: float, b: float, typ: str) -> float:
    """IEEE 754 result for one concrete pair, independent of tools/floats.py."""
    if math.isnan(a) or math.isnan(b):
        return math.nan
    if op in ("+", "-"):
        if math.isinf(a) and math.isinf(b):
            if (op == "+" and a == -b) or (op == "-" and a == b):
                return math.nan
            return a + b if op == "+" else a - b
        if math.isinf(a) or math.isinf(b):
            return a + b if op == "+" else a - b
        return _finite_result(op, a, b, typ)
    if op == "*":
        if (a == 0.0 and math.isinf(b)) or (b == 0.0 and math.isinf(a)):
            return math.nan
        if math.isinf(a) or math.isinf(b):
            return math.copysign(math.inf, (-1 if a < 0 else 1) * (-1 if b < 0 else 1))
        return _finite_result("*", a, b, typ)
    if b == 0.0:
        if a == 0.0 or math.isnan(a):
            return math.nan
        return math.copysign(math.inf, math.copysign(1.0, a) * math.copysign(1.0, b))
    if math.isinf(a) and math.isinf(b):
        return math.nan
    if math.isinf(a):
        return math.copysign(math.inf, math.copysign(1.0, a) * math.copysign(1.0, b))
    if math.isinf(b):
        return math.copysign(0.0, math.copysign(1.0, a) * math.copysign(1.0, b))
    return _finite_result("/", a, b, typ)


def _contains(fv: fl.FVal, value: float) -> bool:
    if math.isnan(value):
        return fv.may_nan
    if math.isnan(fv.lo) or math.isnan(fv.hi):
        return False
    return fv.lo <= value <= fv.hi


def _sample(interval: tuple[float, float], typ: str, may_nan: bool, rng: random.Random) -> float:
    if may_nan and rng.random() < 0.08:
        return math.nan
    lo, hi = interval
    if lo == hi:
        return lo
    k = rng.randrange(4)
    if k == 0:
        return lo
    if k == 1:
        return hi
    if math.isfinite(lo) and math.isfinite(hi):
        if k == 2:
            return _nearest((Fraction(lo) + Fraction(hi)) / 2, typ)
        q = Fraction(rng.randint(1, 999), 1000)
        return _nearest(Fraction(lo) + (Fraction(hi) - Fraction(lo)) * q, typ)
    if lo == -math.inf and hi == math.inf:
        return rng.choice([-1.0, 0.0, 1.0, lo, hi])
    if lo == -math.inf:
        return rng.choice([lo, hi, hi - max(1.0, abs(hi))])
    return rng.choice([lo, hi, lo + max(1.0, abs(lo))])


def _rand_float(typ: str, rng: random.Random) -> float:
    r = rng.random()
    if r < 0.08:
        return rng.choice([0.0, -0.0, math.inf, -math.inf])
    if r < 0.28:
        return rng.choice([1.0, -1.0, 0.5, -0.5, 2.0, -2.0,
                           F32_MAX if typ == "f32" else F64_MAX,
                           -(F32_MAX if typ == "f32" else F64_MAX),
                           F32_MIN_SUB if typ == "f32" else F64_MIN_SUB,
                           -(F32_MIN_SUB if typ == "f32" else F64_MIN_SUB)])
    value = rng.uniform(-1.0, 1.0) * 10.0 ** rng.uniform(-18.0, 18.0)
    return _f32(value) if typ == "f32" else value


def _rand_interval(typ: str, rng: random.Random) -> tuple[float, float]:
    while True:
        lo, hi = _rand_float(typ, rng), _rand_float(typ, rng)
        if typ == "f32":
            lo, hi = _f32(lo), _f32(hi)
        if math.isnan(lo) or math.isnan(hi):
            continue
        if lo > hi:
            lo, hi = hi, lo
        return lo, hi


def _finite_op_oracle(op: str, x: float, y: float) -> float:
    if op in ("==", "!=", "<", "<=", ">", ">="):
        return {"==": x == y, "!=": x != y, "<": x < y, "<=": x <= y,
                ">": x > y, ">=": x >= y}[op]
    raise AssertionError(op)


def _eval_formula(f, at: dict[int, int]) -> bool:
    if f[0] == "le":
        return sum(k * at.get(a, 0) for a, k in f[1][0]) + f[1][1] <= 0
    if f[0] == "and":
        return all(_eval_formula(p, at) for p in f[1])
    return any(_eval_formula(p, at) for p in f[1])


class ProverMathOracles(unittest.TestCase):
    def test_float_intervals_against_independent_ieee_oracle(self):
        """Directed-rounding intervals contain independently computed IEEE results on f32/f64 corners, NaN and random values."""
        for typ in ("f32", "f64"):
            for op, x, y, sign in (("*", -0.0, 1.0, -1), ("/", 0.0, -1.0, -1),
                                   ("+", -0.0, -0.0, -1), ("-", -0.0, 0.0, -1),
                                   ("-", -1.0, -1.0, 1)):
                value = _oracle_op(op, x, y, typ)
                self.assertEqual(0.0, value)
                self.assertEqual(sign, math.copysign(1.0, value), (typ, op, x, y))
        rng = random.Random(20261231)
        checked = 0
        for _ in range(500):
            typ = rng.choice(("f32", "f64"))
            ia, ib = _rand_interval(typ, rng), _rand_interval(typ, rng)
            nan_a, nan_b = rng.random() < 0.08, rng.random() < 0.08
            a = fl.FVal(typ, ("a", 1), ia[0], ia[1], nan_a)
            b = fl.FVal(typ, ("b", 2), ib[0], ib[1], nan_b)
            for op in ("+", "-", "*", "/"):
                result = fl.binary(op, a, b)
                for _ in range(3):
                    x = _sample(ia, typ, nan_a, rng)
                    y = _sample(ib, typ, nan_b, rng)
                    self.assertTrue(_contains(result, _oracle_op(op, x, y, typ)),
                                    (typ, op, ia, ib, nan_a, nan_b, x, y, result))
                checked += 1
            # Methods: abs and min/max are exact; sqrt is checked against exact squared bounds;
            # sin/cos/exp use host libm samples to check containment, not exact rounding.
            for name in ("abs", "sqrt", "sin", "cos", "exp"):
                result = fl.method(name, a)
                for _ in range(3):
                    x = _sample(ia, typ, nan_a, rng)
                    if name == "abs":
                        self.assertTrue(_contains(result, abs(x)), (typ, name, ia, x, result))
                    elif name == "sqrt":
                        if math.isnan(x) or x < 0:
                            self.assertTrue(result.may_nan, (typ, name, ia, x, result))
                        elif math.isinf(x):
                            self.assertTrue(_contains(result, math.inf), (typ, name, ia, x, result))
                        else:
                            self.assertGreaterEqual(result.lo, 0.0)
                            self.assertLessEqual(Fraction(result.lo) ** 2, Fraction(x), (typ, ia, x, result))
                            if math.isinf(result.hi):
                                pass
                            else:
                                self.assertGreaterEqual(Fraction(result.hi) ** 2, Fraction(x), (typ, ia, x, result))
                    elif name in ("sin", "cos"):
                        if math.isnan(x) or math.isinf(x):
                            self.assertTrue(result.may_nan)
                        else:
                            self.assertTrue(-1.0 <= result.lo <= result.hi <= 1.0)
                            y = math.sin(x) if name == "sin" else math.cos(x)
                            self.assertTrue(_contains(result, _f32(y) if typ == "f32" else y),
                                            (typ, name, ia, x, result))
                    else:
                        if math.isnan(x):
                            self.assertTrue(result.may_nan)
                        else:
                            self.assertGreaterEqual(result.lo, 0.0)
                            try:
                                y = math.exp(x)
                            except OverflowError:
                                y = math.inf
                            self.assertTrue(_contains(result, _f32(y) if typ == "f32" else y),
                                            (typ, name, ia, x, result))
                checked += 1
            for name in ("min", "max"):
                result = fl.method(name, a, b)
                for _ in range(3):
                    x = _sample(ia, typ, nan_a, rng)
                    y = _sample(ib, typ, nan_b, rng)
                    if name == "max":
                        value = y if y > x or math.isnan(x) else x
                    else:
                        value = y if y < x or math.isnan(x) else x
                    self.assertTrue(_contains(result, value), (typ, name, ia, ib, x, y, result))
                checked += 1
        self.assertGreater(checked, 1000)

        # Comparisons and refinements must agree with concrete IEEE truth values.
        for _ in range(250):
            typ = rng.choice(("f32", "f64"))
            ia, ib = _rand_interval(typ, rng), _rand_interval(typ, rng)
            nan_a, nan_b = rng.random() < 0.1, rng.random() < 0.1
            a = fl.FVal(typ, ("a", 1), ia[0], ia[1], nan_a)
            b = fl.FVal(typ, ("b", 2), ib[0], ib[1], nan_b)
            pairs = [(_sample(ia, typ, nan_a, rng), _sample(ib, typ, nan_b, rng)) for _ in range(6)]
            for op in ("==", "!=", "<", "<=", ">", ">="):
                decided = fl.compare(op, a, b)
                if decided is not None:
                    for x, y in pairs:
                        self.assertEqual(decided, _finite_op_oracle(op, x, y), (typ, op, ia, ib, x, y))
                for truth in (True, False):
                    refined = fl.refine_compare(op, a, b, truth)
                    if decided is not None and decided != truth:
                        self.assertIsNone(refined)
                        continue
                    if refined is None:
                        self.assertFalse(any(_finite_op_oracle(op, x, y) == truth for x, y in pairs),
                                         (typ, op, truth, ia, ib, pairs))
                        continue
                    ra, rb = refined
                    for x, y in pairs:
                        if _finite_op_oracle(op, x, y) == truth:
                            self.assertTrue(_contains(ra, x), (typ, op, truth, ia, ib, x, y, ra))
                            self.assertTrue(_contains(rb, y), (typ, op, truth, ia, ib, x, y, rb))

    def test_linear_dbm_mir_and_farkas_oracles(self):
        """DBM closure/equalities, MIR cuts and Farkas certificates agree with brute force and independent exact checks."""
        # Transitive zero-cycle equalities: x1 - x2 <= 0, x2 - x3 <= 0, x3 - x1 <= 0.
        cycle = [lin.le(lin.plus(lin.atom(1), lin.times(lin.atom(2), -1)), lin.number(0)),
                 lin.le(lin.plus(lin.atom(2), lin.times(lin.atom(3), -1)), lin.number(0)),
                 lin.le(lin.plus(lin.atom(3), lin.times(lin.atom(1), -1)), lin.number(0))]
        sums: dict = {}
        for f in cycle:
            lin._add(sums, f[1])
        rep, bad = lin._dbm_and_equalities(dict(sums), {}, {}, lin.Fuel(100_000))
        self.assertFalse(bad)
        self.assertEqual({2: (1, 0), 3: (1, 0)}, rep)

        # Weighted zero cycle: x1 == x2 - 2, x2 == x3 + 1.
        weighted = [lin.le(lin.plus(lin.atom(1), lin.times(lin.atom(2), -1)), lin.number(-2)),
                    lin.le(lin.plus(lin.atom(2), lin.times(lin.atom(3), -1)), lin.number(1)),
                    lin.le(lin.plus(lin.atom(3), lin.times(lin.atom(1), -1)), lin.number(1))]
        sums = {}
        for f in weighted:
            lin._add(sums, f[1])
        rep, bad = lin._dbm_and_equalities(dict(sums), {}, {}, lin.Fuel(100_000))
        self.assertFalse(bad)
        self.assertEqual({2: (1, 2), 3: (1, 1)}, rep)

        # Long unary-bound chain must close to a fixed point regardless of edge insertion order.
        n = 10
        chain = [lin.le(lin.plus(lin.atom(i + 1), lin.times(lin.atom(i), -1)), lin.number(-1)) for i in range(1, n)]
        sums = {}
        for f in reversed(chain):
            lin._add(sums, f[1])
        hi = {1: 0}
        rep, bad = lin._dbm_and_equalities(dict(sums), {}, hi, lin.Fuel(100_000))
        self.assertFalse(bad)
        self.assertEqual(-(n - 1), hi[n])
        self.assertEqual({}, rep)
        tight = [lin.le(lin.atom(1), lin.number(0)), *chain,
                 lin.le(lin.number(0), lin.atom(n))]
        for order in (tight, list(reversed(tight))):
            sums = {}
            for f in order:
                lin._add(sums, f[1])
            _s, _lo, _hi, impossible = lin._tighten(dict(sums), lin.Fuel(200_000))
            self.assertTrue(impossible)

        # Random bounded integer models: no false UNSAT from _tighten/DBM, and every extracted
        # equality relation holds on every feasible point.
        rng = random.Random(20261232)
        for _ in range(400):
            nvars = rng.randint(2, 4)
            variables = list(range(1, nvars + 1))
            box = ([lin.le(lin.number(-4), lin.atom(v)) for v in variables]
                   + [lin.le(lin.atom(v), lin.number(4)) for v in variables])
            constraints = list(box)
            for _ in range(rng.randint(1, 6)):
                if rng.random() < 0.25:
                    v, d = rng.choice(variables), rng.randint(-3, 3)
                    constraints.append(lin.le(lin.atom(v), lin.number(d)) if rng.random() < 0.5
                                       else lin.le(lin.number(d), lin.atom(v)))
                else:
                    a, b = rng.sample(variables, 2)
                    constraints.append(lin.le(lin.plus(lin.atom(a), lin.times(lin.atom(b), -1)), lin.number(rng.randint(-3, 3))))
            sums = {}
            for f in constraints:
                lin._add(sums, f[1])
            feasible = [pt for pt in itertools.product(range(-4, 5), repeat=nvars)
                        if all(sum(k * dict(zip(variables, pt))[a] for a, k in t) + c <= 0 for t, c in sums.items())]
            _s, lo, hi, tight_bad = lin._tighten(dict(sums), lin.Fuel(100_000))
            rep, dbm_bad = lin._dbm_and_equalities(dict(sums), {}, {}, lin.Fuel(100_000))
            if feasible:
                self.assertFalse(tight_bad, constraints)
                self.assertFalse(dbm_bad, constraints)
                for a, (root, offset) in rep.items():
                    for pt in feasible:
                        self.assertEqual(pt[a - 1], pt[root - 1] + offset, (constraints, rep, pt))

        # MIR/Chvatal-Gomory cuts: never declare a feasible row set impossible, and every
        # strengthened row is valid for all feasible integer points.
        for _ in range(350):
            nvars = rng.randint(2, 3)
            variables = list(range(1, nvars + 1))
            lo = {v: rng.randint(-3, 0) for v in variables}
            hi = {v: rng.randint(0, 3) for v in variables}
            sums = {}
            for _ in range(rng.randint(1, 3)):
                terms = tuple((v, k) for v in variables if (k := rng.randint(-4, 4)))
                if not terms:
                    continue
                lin._add(sums, (terms, rng.randint(-8, 8)))
            before = dict(sums)
            points = [pt for pt in itertools.product(*[range(lo[v], hi[v] + 1) for v in variables])
                      if all(sum(k * dict(zip(variables, pt))[a] for a, k in t) + c <= 0 for t, c in before.items())]
            added, cut_bad = lin._mir_cuts(sums, dict(lo), dict(hi), lin.Fuel(100_000))
            if cut_bad:
                self.assertEqual([], points, before)
            for t, c in sums.items():
                if before.get(t) != c:
                    for pt in points:
                        self.assertLessEqual(sum(k * dict(zip(variables, pt))[a] for a, k in t) + c, 0,
                                             (before, t, c, pt))

        # Independent exact Farkas certificate checker: identical accept/reject decisions,
        # and any accepted certificate really excludes every integer point in the bounds.
        def independent_cert(rows, lo, hi, ys):
            if len(ys) != len(rows) or any(y < 0 for y in ys):
                return False
            constant, residual = 0, {}
            for y, (terms, c) in zip(ys, rows):
                if not y:
                    continue
                constant += y * c
                for a, k in terms:
                    residual[a] = residual.get(a, 0) + y * k
            for a, r in residual.items():
                if r > 0:
                    if a not in lo:
                        return False
                    constant += r * lo[a]
                elif r < 0:
                    if a not in hi:
                        return False
                    constant += r * hi[a]
            return constant > 0

        for _ in range(300):
            nvars = rng.randint(1, 3)
            variables = list(range(1, nvars + 1))
            rows = []
            for _ in range(rng.randint(1, 4)):
                terms = tuple((v, k) for v in variables if (k := rng.randint(-2, 2)))
                if terms:
                    rows.append((terms, rng.randint(-4, 4)))
            if not rows:
                continue
            lo = {v: rng.randint(-3, 2) for v in variables}
            hi = {v: v + rng.randint(0, 3) for v in variables}
            ys = [rng.randint(-1, 3) for _ in rows]
            certified = lin._certify_farkas_int(rows, lo, hi, ys)
            self.assertEqual(independent_cert(rows, lo, hi, ys), certified, (rows, lo, hi, ys))
            if certified:
                for pt in itertools.product(*[range(lo[v], hi[v] + 1) for v in variables]):
                    at = dict(zip(variables, pt))
                    self.assertFalse(all(sum(k * at[a] for a, k in terms) + c <= 0 for terms, c in rows),
                                     (rows, lo, hi, ys, at))

        # Full _farkas_unsat must also never report a bounded feasible model as UNSAT.
        for _ in range(120):
            variables = [1, 2, 3]
            lo = {v: 0 for v in variables}
            hi = {v: 3 for v in variables}
            sums = {}
            for _ in range(rng.randint(3, 5)):
                terms = tuple((v, k) for v in variables if (k := rng.randint(-2, 2)))
                if terms:
                    lin._add(sums, (terms, rng.randint(-5, 6)))
            feasible = [pt for pt in itertools.product(range(4), repeat=3)
                        if all(sum(k * pt[a - 1] for a, k in t) + c <= 0 for t, c in sums.items())]
            if feasible:
                self.assertFalse(lin._farkas_unsat(dict(sums), dict(lo), dict(hi), lin.Fuel(100_000)))

    def test_cdcl_boolean_and_negation_oracles(self):
        """Nested OR/CDCL choices never claim UNSAT with a brute-force witness; solutions satisfy every formula."""
        rng = random.Random(20261233)

        def literal(vs):
            s = lin.number(rng.randint(-7, 7))
            for v in vs:
                if rng.random() < 0.8:
                    k = rng.randint(-4, 4)
                    if k:
                        s = lin.plus(s, lin.times(lin.atom(v), k))
            return lin.le(s, lin.number(0))

        def clause(vs, depth=0, *, nested=False):
            if nested:
                # Keep the inner OR intact when either() flattens its arguments.
                return lin.either(literal(vs), lin.both(literal(vs), clause(vs, depth + 1)))
            if depth < 1 and rng.random() < 0.35:
                return lin.either(clause(vs, depth + 1), clause(vs, depth + 1))
            return lin.either(*(literal(vs) for _ in range(rng.choice((2, 2, 3, 4)))))

        unsat_hits = sat_hits = tested = 0
        for case in range(360):
            nvars = rng.randint(2, 4)
            variables = list(range(1, nvars + 1))
            lo, hi = rng.randint(-3, 0), rng.randint(1, 3)
            box = ([lin.le(lin.number(lo), lin.atom(v)) for v in variables]
                   + [lin.le(lin.atom(v), lin.number(hi)) for v in variables])
            formulas = [*box,
                        *[literal(variables) for _ in range(rng.randint(0, 2))],
                        *[clause(variables, nested=case >= 280) for _ in range(rng.randint(3, 7))]]
            points = itertools.product(range(lo, hi + 1), repeat=nvars)
            witness = any(all(_eval_formula(f, dict(zip(variables, pt))) for f in formulas) for pt in points)
            fuel = lin.Fuel(300_000)
            try:
                never = lin.impossible(formulas, fuel)
            except lin.GiveUp:
                continue
            tested += 1
            self.assertFalse(never and witness, formulas)
            unsat_hits += bool(never)
            if witness:
                sat_hits += 1
            if case % 7 == 0:
                for solution in itertools.islice(lin.solutions(formulas, lin.Fuel(300_000)), 4):
                    self.assertTrue(all(_eval_formula(f, solution) for f in formulas), (formulas, solution))
            if case % 5 == 0:
                f = formulas[-1]
                for pt in itertools.product(range(lo, hi + 1), repeat=nvars):
                    at = dict(zip(variables, pt))
                    self.assertEqual(not _eval_formula(f, at), _eval_formula(lin.negated(f), at), (f, at))
                self.assertTrue(lin.impossible([f, lin.negated(f)], lin.Fuel(100_000)), f)
        self.assertGreater(tested, 180)
        self.assertGreater(unsat_hits, 30)
        self.assertGreater(sat_hits, 30)


if __name__ == "__main__":
    unittest.main()
