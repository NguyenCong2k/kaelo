"""Directed-rounding IEEE 754 interval arithmetic and structural float expressions for `tools/prove.py`.

Every operation uses exact rational (`fractions.Fraction`) directed rounding for `f64` and `f32`,
tracking `may_nan` and infinities conservatively so no proven claim can ever fail due to rounding,
`NaN`, `-0.0`, `±inf`, or subnormals.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import struct

F32_MAX = struct.unpack("<f", struct.pack("<f", 3.4028234663852886e+38))[0]
F64_MAX = 1.7976931348623157e+308
_MAX = {"f32": F32_MAX, "f64": F64_MAX}
_UNIT_ROUNDOFF = {"f32": Fraction(1, 1 << 24), "f64": Fraction(1, 1 << 53)}
_INF = math.inf


@dataclass(frozen=True)
class FVal:
    """One symbolic float value with a conservative IEEE 754 interval `[lo, hi]` and `may_nan` flag.
    `lo > hi` with `may_nan=True` means the value is definitely `NaN`; `lo > hi` with `may_nan=False` is empty (impossible)."""
    typ: str
    expr: tuple
    lo: float
    hi: float
    may_nan: bool = True

    @property
    def empty(self) -> bool:
        return self.lo > self.hi and not self.may_nan

    @property
    def must_nan(self) -> bool:
        return self.lo > self.hi and self.may_nan

    @property
    def is_finite(self) -> bool:
        return not self.may_nan and self.lo <= self.hi and math.isfinite(self.lo) and math.isfinite(self.hi)


def _to_f32(x: float) -> float:
    if math.isnan(x):
        return math.nan
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError:
        return _INF if x > 0 else -_INF


def _next_f32(x: float, toward: float) -> float:
    if math.isnan(x) or x == toward:
        return x
    if math.isinf(x):
        if (x > 0 and toward < x) or (x < 0 and toward > x):
            return F32_MAX if x > 0 else -F32_MAX
        return x
    bits = struct.unpack("<I", struct.pack("<f", x))[0]
    if x == 0.0:
        return struct.unpack("<f", struct.pack("<I", 1 if toward > 0 else 0x80000001))[0]
    inc = (toward > x) == (x > 0)
    bits = (bits + 1) if inc else (bits - 1)
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def _round_down(q: Fraction, typ: str) -> float:
    """Largest IEEE 754 `typ` float <= exact rational `q`."""
    try:
        f = float(q)
    except OverflowError:
        f = _INF if q > 0 else -_INF
    if typ == "f32":
        f = _to_f32(f)
        if f == _INF:
            return F32_MAX
        if f == -_INF:
            return -_INF
        return _next_f32(f, -_INF) if Fraction(f) > q else f
    if f == _INF:
        return F64_MAX
    if f == -_INF:
        return -_INF
    return math.nextafter(f, -_INF) if Fraction(f) > q else f


def _round_up(q: Fraction, typ: str) -> float:
    """Smallest IEEE 754 `typ` float >= exact rational `q`."""
    try:
        f = float(q)
    except OverflowError:
        f = _INF if q > 0 else -_INF
    if typ == "f32":
        f = _to_f32(f)
        if f == -_INF:
            return -F32_MAX
        if f == _INF:
            return _INF
        return _next_f32(f, _INF) if Fraction(f) < q else f
    if f == -_INF:
        return -F64_MAX
    if f == _INF:
        return _INF
    return math.nextafter(f, _INF) if Fraction(f) < q else f


def _step_down(x: float, typ: str) -> float:
    return _next_f32(x, -_INF) if typ == "f32" else math.nextafter(x, -_INF)


def _step_up(x: float, typ: str) -> float:
    return _next_f32(x, _INF) if typ == "f32" else math.nextafter(x, _INF)


def unknown(typ: str, atom_id: int) -> FVal:
    return FVal(typ, ("atom", atom_id), -_INF, _INF, True)


def const(v: float, typ: str) -> FVal:
    if typ == "f32":
        v = _to_f32(v)
    if math.isnan(v):
        return FVal(typ, ("nan",), _INF, -_INF, True)
    # Keep sign bit of zero in `expr` so `1.0 / (-0.0)` and `1.0 / (+0.0)` never alias structurally.
    return FVal(typ, ("lit", 0.0 if v == 0.0 else v, math.copysign(1.0, v) < 0), v, v, False)


def from_int_range(lo: int | None, hi: int | None, typ: str, atom_id: int) -> FVal:
    f_lo = -_INF if lo is None else _round_down(Fraction(lo), typ)
    f_hi = _INF if hi is None else _round_up(Fraction(hi), typ)
    return FVal(typ, ("atom", atom_id), f_lo, f_hi, False)


def cast(v: FVal, to: str) -> FVal:
    if v.typ == to:
        return v
    if v.must_nan:
        return FVal(to, ("cast", to, v.expr), _INF, -_INF, True)
    lo = -_INF if v.lo == -_INF else (_INF if v.lo == _INF else _round_down(Fraction(v.lo), to))
    hi = _INF if v.hi == _INF else (-_INF if v.hi == -_INF else _round_up(Fraction(v.hi), to))
    return FVal(to, ("cast", to, v.expr), lo, hi, v.may_nan)


def meet(a: FVal, b: FVal) -> FVal:
    """Intersection of two bounds on the same value."""
    lo = max(a.lo, b.lo)
    hi = min(a.hi, b.hi)
    may_nan = a.may_nan and b.may_nan
    return FVal(a.typ, a.expr, lo, hi, may_nan)


def hull(values: list[FVal], atom_id: int) -> FVal:
    """Over-approximation covering every value in `values`."""
    first = values[0]
    expr = first.expr if all(v.expr == first.expr for v in values) else ("atom", atom_id)
    non_nan = [v for v in values if not v.must_nan]
    lo = min((v.lo for v in non_nan), default=_INF)
    hi = max((v.hi for v in non_nan), default=-_INF)
    return FVal(first.typ, expr, lo, hi, any(v.may_nan for v in values))


def neg(a: FVal) -> FVal:
    if a.must_nan:
        return FVal(a.typ, ("neg", a.expr), _INF, -_INF, True)
    return FVal(a.typ, ("neg", a.expr), -a.hi, -a.lo, a.may_nan)


def _add_pair(x: float, y: float, typ: str) -> tuple[float, float, bool]:
    if (x == _INF and y == -_INF) or (x == -_INF and y == _INF):
        return _INF, -_INF, True
    if math.isinf(x) or math.isinf(y):
        r = x + y
        return r, r, False
    q = Fraction(x) + Fraction(y)
    return _round_down(q, typ), _round_up(q, typ), False


def _mul_pair(x: float, y: float, typ: str) -> tuple[float, float, bool]:
    if (x == 0.0 and math.isinf(y)) or (y == 0.0 and math.isinf(x)):
        return _INF, -_INF, True
    if math.isinf(x) or math.isinf(y):
        r = x * y
        return r, r, False
    q = Fraction(x) * Fraction(y)
    return _round_down(q, typ), _round_up(q, typ), False


def _div_pair(x: float, y: float, typ: str) -> tuple[float, float, bool]:
    if y == 0.0:
        return -_INF, _INF, True
    if math.isinf(x) and math.isinf(y):
        return _INF, -_INF, True
    if math.isinf(x):
        r = x / y
        return r, r, False
    if math.isinf(y):
        return 0.0, 0.0, False
    q = Fraction(x) / Fraction(y)
    return _round_down(q, typ), _round_up(q, typ), False


def _sq_bounds(x: float, typ: str) -> tuple[float, float]:
    if math.isinf(x):
        return _INF, _INF
    q = Fraction(x) * Fraction(x)
    return _round_down(q, typ), _round_up(q, typ)


def binary(op: str, a: FVal, b: FVal) -> FVal:
    typ = a.typ
    expr = (op, a.expr, b.expr)
    if a.must_nan or b.must_nan:
        return FVal(typ, expr, _INF, -_INF, True)
    may_nan = a.may_nan or b.may_nan
    if op == "+":
        inf_cancel = (a.lo == -_INF and b.hi == _INF) or (a.hi == _INF and b.lo == -_INF)
        lo, _, n1 = _add_pair(a.lo, b.lo, typ)
        _, hi, n2 = _add_pair(a.hi, b.hi, typ)
        if n1 or n2 or inf_cancel:
            may_nan = True
        if n1 or n2:
            lo, hi = -_INF, _INF
        return FVal(typ, expr, lo, hi, may_nan)
    if op == "-":
        if a.expr == b.expr and a.is_finite:
            return FVal(typ, ("lit", 0.0, False), 0.0, 0.0, False)
        return _sub(expr, a, b, may_nan)
    if op == "*":
        if a.expr == b.expr:
            l1, h1 = _sq_bounds(a.lo, typ)
            l2, h2 = _sq_bounds(a.hi, typ)
            lo = 0.0 if a.lo <= 0.0 <= a.hi else min(l1, l2)
            hi = max(h1, h2)
            return FVal(typ, expr, lo, hi, may_nan)
        los, his = [], []
        for x in (a.lo, a.hi):
            for y in (b.lo, b.hi):
                l, h, n = _mul_pair(x, y, typ)
                if n:
                    may_nan = True
                if l <= h:
                    los.append(l)
                    his.append(h)
        if (a.lo <= 0.0 <= a.hi and (b.lo == -_INF or b.hi == _INF)) or \
                (b.lo <= 0.0 <= b.hi and (a.lo == -_INF or a.hi == _INF)):
            may_nan = True
        return FVal(typ, expr, min(los, default=-_INF), max(his, default=_INF), may_nan)
    if op == "/":
        if b.lo <= 0.0 <= b.hi:
            # Divisor may be +0.0 or -0.0: result can be ±inf, and NaN if numerator can be 0 or inf.
            nan = may_nan or (a.lo <= 0.0 <= a.hi) or math.isinf(a.lo) or math.isinf(a.hi)
            return FVal(typ, expr, -_INF, _INF, nan)
        los, his = [], []
        for x in (a.lo, a.hi):
            for y in (b.lo, b.hi):
                l, h, n = _div_pair(x, y, typ)
                if n:
                    may_nan = True
                if l <= h:
                    los.append(l)
                    his.append(h)
        return FVal(typ, expr, min(los, default=-_INF), max(his, default=_INF), may_nan)
    return FVal(typ, expr, -_INF, _INF, True)


def _sub(expr: tuple, a: FVal, b: FVal, may_nan: bool) -> FVal:
    typ = a.typ
    inf_cancel = (a.lo == -_INF and b.lo == -_INF) or (a.hi == _INF and b.hi == _INF)
    lo, _, n1 = _add_pair(a.lo, -b.hi, typ)
    _, hi, n2 = _add_pair(a.hi, -b.lo, typ)
    if n1 or n2 or inf_cancel:
        may_nan = True
    if n1 or n2:
        lo, hi = -_INF, _INF
    return FVal(typ, expr, lo, hi, may_nan)


def method(name: str, a: FVal, b: FVal | None = None, *, opaque_id: int | None = None) -> FVal:
    typ = a.typ
    expr = ("gpu", opaque_id) if opaque_id is not None else ((name, a.expr) if b is None else (name, a.expr, b.expr))
    if name == "abs":
        if a.must_nan:
            return FVal(typ, expr, _INF, -_INF, True)
        lo = 0.0 if a.lo <= 0.0 <= a.hi else min(abs(a.lo), abs(a.hi))
        hi = max(abs(a.lo), abs(a.hi))
        return FVal(typ, expr, lo, hi, a.may_nan)
    if name == "sqrt":
        if a.must_nan or a.hi < 0.0:
            return FVal(typ, expr, _INF, -_INF, True)
        may_nan = a.may_nan or a.lo < 0.0
        lo_in = max(0.0, a.lo)
        lo = _sqrt_down(lo_in, typ)
        hi = _sqrt_up(a.hi, typ)
        return FVal(typ, expr, lo, hi, may_nan)
    if name in ("max", "min") and b is not None:
        # Kaelo's float min/max returns the non-NaN operand if only one is NaN (see codegen/numbers.py).
        if a.must_nan:
            return FVal(typ, expr, b.lo, b.hi, b.may_nan)
        if b.must_nan:
            return FVal(typ, expr, a.lo, a.hi, a.may_nan)
        may_nan = a.may_nan and b.may_nan
        if name == "max":
            lo = max(a.lo, b.lo)
            if a.may_nan:
                lo = min(lo, b.lo)
            if b.may_nan:
                lo = min(lo, a.lo)
            hi = max(a.hi, b.hi)
        else:
            lo = min(a.lo, b.lo)
            hi = min(a.hi, b.hi)
            if a.may_nan:
                hi = max(hi, b.hi)
            if b.may_nan:
                hi = max(hi, a.hi)
        return FVal(typ, expr, lo, hi, may_nan)
    if name in ("sin", "cos"):
        if a.is_finite:
            return FVal(typ, expr, -1.0, 1.0, False)
        return FVal(typ, expr, -1.0, 1.0, True)
    if name == "exp":
        if a.must_nan:
            return FVal(typ, expr, _INF, -_INF, True)
        return FVal(typ, expr, 0.0, _INF, a.may_nan)
    return FVal(typ, expr, -_INF, _INF, True)


def _sqrt_down(x: float, typ: str) -> float:
    if x == 0.0:
        return 0.0
    if x == _INF:
        return _INF
    r = math.sqrt(x)
    if typ == "f32":
        r = _to_f32(r)
        return _next_f32(r, -_INF) if Fraction(r) * Fraction(r) > Fraction(x) else r
    return math.nextafter(r, -_INF) if Fraction(r) * Fraction(r) > Fraction(x) else r


def _sqrt_up(x: float, typ: str) -> float:
    if x == 0.0:
        return 0.0
    if x == _INF:
        return _INF
    r = math.sqrt(x)
    if typ == "f32":
        r = _to_f32(r)
        return _next_f32(r, _INF) if Fraction(r) * Fraction(r) < Fraction(x) else r
    return math.nextafter(r, _INF) if Fraction(r) * Fraction(r) < Fraction(x) else r


def sum_error_bound(typ: str, n_max: int, m_init: float, m_elem: float) -> tuple[float, float] | None:
    """Exact Higham (2002, Thm 4.2) IEEE 754 error bound between ANY two summation orders
    of `init` plus up to `n_max` finite terms bounded by `|v_i| <= m_elem`.

    Because IEEE 754 addition/subtraction never suffers subnormal underflow error,
    if `n_max * u < 1/2` and `2 * A * (1 + gamma) <= F_MAX` (no overflow in either sum
    or their difference), then for any two parenthesizations `s1, s2`:
        |fl(s1 - s2)| <= round_up(2 * gamma * A * (1 + u))
    where `gamma = (n_max * u) / (1 - n_max * u)` and `A = m_init + n_max * m_elem`.
    Returns `(eps_bound, sum_mag_bound)` rounded up in `typ`, or `None` if uncertified.
    """
    if n_max < 0 or not (math.isfinite(m_init) and math.isfinite(m_elem)) or m_init < 0.0 or m_elem < 0.0:
        return None
    if n_max == 0:
        return 0.0, m_init
    u = _UNIT_ROUNDOFF[typ]
    nu = n_max * u
    if nu >= Fraction(1, 2):
        return None
    gamma = nu / (1 - nu)
    total_abs = Fraction(m_init) + n_max * Fraction(m_elem)
    s_max = total_abs * (1 + gamma)
    if 2 * s_max > Fraction(_MAX[typ]):
        return None
    delta = 2 * gamma * total_abs * (1 + u)
    eps = _round_up(delta, typ)
    val_bound = _round_up(s_max, typ)
    if not (math.isfinite(eps) and math.isfinite(val_bound)):
        return None
    return eps, val_bound


def test_pred(kind: str, a: FVal) -> bool | None:
    """Decide `a.is_nan()`, `a.is_finite()`, or `a.is_inf()`; None if unknown."""
    if kind == "is_nan":
        if not a.may_nan:
            return False
        if a.must_nan:
            return True
        return None
    if kind == "is_finite":
        if a.is_finite:
            return True
        if a.must_nan or a.lo == _INF or a.hi == -_INF:
            return False
        return None
    if kind == "is_inf":
        if not a.must_nan and math.isfinite(a.lo) and math.isfinite(a.hi):
            return False
        if not a.may_nan and (a.lo == _INF or a.hi == -_INF):
            return True
        return None
    return None


def refine_pred(kind: str, a: FVal, truth: bool) -> FVal | None:
    """Refine `a` assuming `a.<kind>() == truth`; None if contradictory."""
    dec = test_pred(kind, a)
    if dec is not None:
        return a if dec == truth else None
    if kind == "is_nan":
        return FVal(a.typ, a.expr, _INF, -_INF, True) if truth else FVal(a.typ, a.expr, a.lo, a.hi, False)
    if kind == "is_finite" and truth:
        cap = _MAX[a.typ]
        lo, hi = max(a.lo, -cap), min(a.hi, cap)
        return None if lo > hi else FVal(a.typ, a.expr, lo, hi, False)
    return a


def compare(op: str, a: FVal, b: FVal) -> bool | None:
    """Decide `a <op> b` over all IEEE 754 values in `a` and `b`; None if both True and False are possible."""
    if op == "!=":
        eq_res = compare("==", a, b)
        return None if eq_res is None else (not eq_res)
    if a.must_nan or b.must_nan:
        return False  # <, <=, >, >=, == are all False when either operand is NaN
    both_real = not a.may_nan and not b.may_nan
    if op == "==":
        if a.expr == b.expr and both_real:
            return True
        if a.hi < b.lo or b.hi < a.lo:
            return False
        if both_real and a.lo == a.hi == b.lo == b.hi:
            return True
        return None
    if op == "<":
        if both_real and a.hi < b.lo:
            return True
        if a.lo >= b.hi:
            return False
        return None
    if op == "<=":
        if both_real and (a.expr == b.expr or a.hi <= b.lo):
            return True
        if a.lo > b.hi:
            return False
        return None
    if op == ">":
        return compare("<", b, a)
    if op == ">=":
        return compare("<=", b, a)
    return None


def refine_compare(op: str, a: FVal, b: FVal, truth: bool) -> tuple[FVal, FVal] | None:
    """Refine `(a, b)` assuming `(a <op> b) == truth`; None if contradictory."""
    dec = compare(op, a, b)
    if dec is not None:
        return (a, b) if dec == truth else None
    if op == "!=":
        return refine_compare("==", a, b, not truth)
    if truth:
        # Any ordered comparison or == being True guarantees NEITHER operand is NaN.
        a = FVal(a.typ, a.expr, a.lo, a.hi, False)
        b = FVal(b.typ, b.expr, b.lo, b.hi, False)
        if op == "==":
            lo, hi = max(a.lo, b.lo), min(a.hi, b.hi)
            if lo > hi:
                return None
            return FVal(a.typ, a.expr, lo, hi, False), FVal(b.typ, b.expr, lo, hi, False)
        if op == "<":
            a_hi = min(a.hi, _step_down(b.hi, a.typ))
            b_lo = max(b.lo, _step_up(a.lo, b.typ))
            if a.lo > a_hi or b_lo > b.hi:
                return None
            return FVal(a.typ, a.expr, a.lo, a_hi, False), FVal(b.typ, b.expr, b_lo, b.hi, False)
        if op == "<=":
            a_hi = min(a.hi, b.hi)
            b_lo = max(b.lo, a.lo)
            if a.lo > a_hi or b_lo > b.hi:
                return None
            return FVal(a.typ, a.expr, a.lo, a_hi, False), FVal(b.typ, b.expr, b_lo, b.hi, False)
        if op == ">":
            res = refine_compare("<", b, a, True)
            return None if res is None else (res[1], res[0])
        if op == ">=":
            res = refine_compare("<=", b, a, True)
            return None if res is None else (res[1], res[0])
    else:
        # Negating an ordered comparison: `not (a < b)` means `a >= b OR a is NaN OR b is NaN`.
        # Only refine numeric bounds safely while keeping `may_nan` intact (unless b is known non-NaN).
        if op == "==" and a.expr == b.expr:
            # `not (x == x)` means `x` MUST be NaN!
            return (FVal(a.typ, a.expr, _INF, -_INF, True), FVal(b.typ, b.expr, _INF, -_INF, True)) if a.may_nan else None
        if not b.may_nan:
            if op == "<":
                a_lo = max(a.lo, b.lo)
                a2 = FVal(a.typ, a.expr, a_lo, a.hi, a.may_nan)
                return None if a2.empty else (a2, b)
            if op == "<=":
                a_lo = max(a.lo, _step_up(b.lo, a.typ))
                a2 = FVal(a.typ, a.expr, a_lo, a.hi, a.may_nan)
                return None if a2.empty else (a2, b)
            if op == ">":
                a_hi = min(a.hi, b.hi)
                a2 = FVal(a.typ, a.expr, a.lo, a_hi, a.may_nan)
                return None if a2.empty else (a2, b)
            if op == ">=":
                a_hi = min(a.hi, _step_down(b.hi, a.typ))
                a2 = FVal(a.typ, a.expr, a.lo, a_hi, a.may_nan)
                return None if a2.empty else (a2, b)
    return a, b
