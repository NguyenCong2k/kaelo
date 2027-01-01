"""Reference scalar semantics shared by the MIR interpreter and verifier helpers.

The arithmetic rules mirror `interp/machine.py` for integer, floating-point and boolean values:
checked integer `+ - *` trap on overflow, `+% -% *%` wrap, integer division truncates toward zero
and traps on zero (or signed min / -1), shifts check their amount, explicit casts follow the
language's numeric conversion rules, and f32 operations round to IEEE binary32 at every step.
"""
from __future__ import annotations

import math
import operator
import struct

from core.layout import FLOAT_TYPES, INT_TYPES
from sema.common import int_bits, int_range, is_unsigned, wrap_int


class MirTrap(Exception):
    """A runtime stop of a MIR program (overflow, bad division/shift, bad cast, unreachable path)."""


NUMERIC_TYPES = INT_TYPES | FLOAT_TYPES
FLOAT_BINARY_OPS = frozenset(("+", "-", "*", "/"))
INT_BINARY_OPS = frozenset(("+", "-", "*", "/", "%", "+%", "-%", "*%", "&", "|", "^", "<<", ">>"))
COMPARE_OPS = frozenset(("==", "!=", "<", "<=", ">", ">="))
UNARY_OPS = frozenset(("-", "~", "not"))
BINARY = {"+": operator.add, "-": operator.sub, "*": operator.mul}
COMPARE = {"==": operator.eq, "!=": operator.ne, "<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge}


def to_f32(value) -> float:
    """Round to nearest f32, with a single rounding step for wide integers (same as interp/library.py)."""
    if type(value) is int and abs(value) >> 24:
        shift = abs(value).bit_length() - 24
        q, rest = divmod(abs(value), 1 << shift)
        half = 1 << (shift - 1)
        q += rest > half or (rest == half and q & 1)
        value = q << shift if value > 0 else -(q << shift)
    try:
        return struct.unpack("<f", struct.pack("<f", float(value)))[0]
    except OverflowError:
        return math.copysign(math.inf, value)


def ieee_div(a: float, b: float) -> float:
    a, b = float(a), float(b)
    if math.isnan(a) or math.isnan(b):
        return math.nan
    if b == 0.0:
        if a == 0.0:
            return math.nan
        sign = math.copysign(1.0, a) * math.copysign(1.0, b)
        return math.copysign(math.inf, sign)
    if math.isinf(a) and math.isinf(b):
        return math.nan
    try:
        return a / b
    except OverflowError:
        sign = math.copysign(1.0, a) * math.copysign(1.0, b)
        return math.copysign(math.inf, sign)


def _trunc_div(a: int, b: int) -> int:
    if b == 0:
        raise MirTrap("division by zero")
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def _trunc_rem(a: int, b: int) -> int:
    q = _trunc_div(a, b)
    return a - q * b


def _float_binary(op: str, a, b, typ: str):
    if op not in FLOAT_BINARY_OPS:
        raise MirTrap(f"unsupported {typ} operator {op!r}")
    if typ == "f32":
        a, b = to_f32(a), to_f32(b)
        if op == "+":
            return to_f32(a + b)
        if op == "-":
            return to_f32(a - b)
        if op == "*":
            return to_f32(a * b)
        return to_f32(ieee_div(a, b))
    a, b = float(a), float(b)
    if op == "+":
        return a + b
    if op == "-":
        return a - b
    if op == "*":
        return a * b
    return ieee_div(a, b)


def binary(op: str, a, b, typ: str):
    if typ in FLOAT_TYPES:
        return _float_binary(op, a, b, typ)
    if typ not in INT_TYPES:
        raise MirTrap(f"binary operator {op!r} on {typ}")
    if op not in INT_BINARY_OPS:
        raise MirTrap(f"unsupported integer operator {op!r}")
    a, b = int(a), int(b)
    if op in BINARY:
        raw = BINARY[op](a, b)
        lo, hi = int_range(typ)
        if not lo <= raw <= hi:
            raise MirTrap(f"{a} {op} {b} does not fit in {typ}")
        return raw
    width = int_bits(typ)
    signed = not is_unsigned(typ)
    if op in ("+%", "-%", "*%"):
        raw = a + b if op == "+%" else (a - b if op == "-%" else a * b)
        return wrap_int(raw, typ)
    if op == "&":
        return wrap_int(a & b, typ)
    if op == "|":
        return wrap_int(a | b, typ)
    if op == "^":
        return wrap_int(a ^ b, typ)
    if op in ("/", "%"):
        if b == 0:
            raise MirTrap("division by zero")
        if signed and a == -(1 << (width - 1)) and b == -1:
            raise MirTrap("the result does not fit")
        return wrap_int(_trunc_div(a, b) if op == "/" else _trunc_rem(a, b), typ)
    # "<<", ">>"
    if signed and b < 0:
        raise MirTrap(f"negative {typ} shift amount {b}")
    if b < 0 or b >= width:
        raise MirTrap(f"shift amount {b} out of range for {typ}")
    if op == "<<":
        return wrap_int(a << b, typ)
    if signed:
        return wrap_int(a >> b, typ)
    return wrap_int((a & ((1 << width) - 1)) >> b, typ)


def unary(op: str, value, typ: str):
    if op == "not":
        if typ != "bool" or type(value) is not bool:
            raise MirTrap("not expects bool")
        return not value
    if op == "-":
        if typ == "f32":
            return to_f32(-float(value))
        if typ == "f64":
            return -float(value)
        if typ in INT_TYPES:
            return binary("-", 0, value, typ)
        raise MirTrap(f"unary '-' on {typ}")
    if op == "~":
        if typ not in INT_TYPES:
            raise MirTrap(f"unary '~' on {typ}")
        return wrap_int(~int(value), typ)
    raise MirTrap(f"unsupported unary operator {op!r}")


def compare(op: str, a, b) -> bool:
    if op not in COMPARE:
        raise MirTrap(f"unsupported comparison {op!r}")
    return bool(COMPARE[op](a, b))


def cast(value, from_typ: str, to_typ: str, checked: bool):
    if from_typ not in NUMERIC_TYPES or to_typ not in NUMERIC_TYPES:
        raise MirTrap(f"cast {from_typ} -> {to_typ} is not between numeric types")
    if from_typ == to_typ:
        return value
    if to_typ in FLOAT_TYPES:
        if to_typ == "f32":
            return to_f32(int(value)) if from_typ in INT_TYPES else to_f32(float(value))
        return float(int(value)) if from_typ in INT_TYPES else float(value)
    if from_typ in FLOAT_TYPES:
        x = float(value)
        width = int_bits(to_typ)
        if not math.isfinite(x):
            raise MirTrap(f"{x} does not fit in {to_typ}")
        if is_unsigned(to_typ):
            if not (x >= 0.0 and x < float(1 << width)):
                raise MirTrap(f"{x} does not fit in {to_typ}")
            return wrap_int(int(math.trunc(x)), to_typ)
        lo = -(1 << (width - 1))
        hi_excl = 1 << (width - 1)
        if not (x >= float(lo) and x < float(hi_excl)):
            raise MirTrap(f"{x} does not fit in {to_typ}")
        return wrap_int(int(math.trunc(x)), to_typ)
    wrapped = wrap_int(int(value), to_typ)
    if checked and wrapped != value:
        raise MirTrap(f"{value} does not fit in {to_typ}")
    return wrapped


def coerce_argument(value, typ: str):
    """Coerce a value passed from outside into a MIR parameter, matching interp/machine.py::_coerce."""
    if type(value) is int and typ in INT_TYPES:
        return wrap_int(value, typ)
    if typ == "bool":
        if type(value) is not bool:
            raise MirTrap(f"argument is not bool: {value!r}")
        return value
    if typ == "f32":
        if isinstance(value, bool) or not isinstance(value, (int, float)):
            raise MirTrap(f"argument is not f32: {value!r}")
        try:
            return to_f32(float(value))
        except OverflowError as wrong:
            raise MirTrap(f"argument {value} is outside f32") from wrong
    if typ == "f64":
        if isinstance(value, bool) or not isinstance(value, (int, float)):
            raise MirTrap(f"argument is not f64: {value!r}")
        try:
            return float(value)
        except OverflowError as wrong:
            raise MirTrap(f"argument {value} is outside f64") from wrong
    if typ in INT_TYPES:
        if isinstance(value, bool) or not isinstance(value, int):
            raise MirTrap(f"argument is not {typ}: {value!r}")
        return wrap_int(value, typ)
    raise MirTrap(f"argument type {typ!r} is not scalar")


def scalar_const(value, typ: str):
    """The runtime value of a MIR Const, rounding f32 constants to binary32."""
    if typ == "f32":
        return to_f32(value)
    if typ == "f64":
        return float(value)
    return value

# ---- pure numeric methods (same results as interp/library.py::FLOATS and bits) ----

_FLOAT_UNARY = frozenset(("sqrt", "floor", "ceil", "round", "sin", "cos", "exp", "ln", "abs"))
_FLOAT_BINARY = frozenset(("pow", "min", "max"))
_FLOAT_PREDICATE = frozenset(("is_nan", "is_inf", "is_finite"))
_INT_UNARY = frozenset(("abs", "popcnt", "ctz", "clz"))
_INT_BINARY = frozenset(("min", "max"))


def method_result(name: str, operand_typ: str, argc: int) -> str | None:
    """The result type of the numeric method `name(argc args)` on `operand_typ`, or None if unknown."""
    if operand_typ in FLOAT_TYPES:
        if name in _FLOAT_UNARY and argc == 1:
            return operand_typ
        if name in _FLOAT_BINARY and argc == 2:
            return operand_typ
        if name in _FLOAT_PREDICATE and argc == 1:
            return "bool"
        return None
    if operand_typ in INT_TYPES:
        if name in _INT_UNARY and argc == 1:
            return "i64" if name in ("popcnt", "ctz", "clz") else operand_typ
        if name in _INT_BINARY and argc == 2:
            return operand_typ
    return None


def _c_sqrt(x: float) -> float:
    return math.sqrt(x) if x >= 0 or x == 0 else math.nan


def _c_log(x: float) -> float:
    return math.log(x) if x > 0 else -math.inf if x == 0 else math.nan


def _c_exp(x: float) -> float:
    try:
        return math.exp(x)
    except OverflowError:
        return math.inf


def _c_trig(f, x: float) -> float:
    return f(x) if math.isfinite(x) else math.nan


def _c_pow(x: float, y: float) -> float:
    try:
        return math.pow(x, y)
    except (ValueError, OverflowError):
        odd = y == math.floor(y) and math.fmod(y, 2.0) != 0
        if x < 0 and y != math.floor(y):
            return math.nan
        return math.copysign(math.inf, x) if odd else math.inf


def _c_whole(f, x: float) -> float:
    return math.copysign(float(f(x)), x) if math.isfinite(x) else x


def _larger(a: float, b: float) -> float:
    """The first of two equal ones, as 0.0 and -0.0 are, and a number before what is none."""
    return b if b > a or a != a else a


def _smaller(a: float, b: float) -> float:
    return b if b < a or a != a else a


def _c_round(x: float) -> float:
    if math.isnan(x) or math.isinf(x) or x == 0.0:
        return x
    ax = abs(x)
    t = math.trunc(ax)
    if ax - t >= 0.5:
        t += 1.0
    return math.copysign(t, x)


def _bits(name: str, x: int, width: int) -> int:
    x &= (1 << width) - 1
    if name == "popcnt":
        return x.bit_count()
    if not x:
        return width
    return (x & -x).bit_length() - 1 if name == "ctz" else width - x.bit_length()


def number_method(name: str, args, operand_typ: str, result_typ: str):
    """Evaluate a pure numeric method with the same semantics as the AST interpreter."""
    expected = method_result(name, operand_typ, len(args))
    if expected is None or expected != result_typ:
        raise MirTrap(f"unsupported numeric method {name!r} for {operand_typ}")
    if operand_typ in FLOAT_TYPES:
        values = [float(a) for a in args]
        if name == "is_nan":
            return math.isnan(values[0])
        if name == "is_inf":
            return math.isinf(values[0])
        if name == "is_finite":
            return math.isfinite(values[0])
        if name == "sqrt":
            result = _c_sqrt(values[0])
        elif name == "floor":
            result = _c_whole(math.floor, values[0])
        elif name == "ceil":
            result = _c_whole(math.ceil, values[0])
        elif name == "round":
            result = _c_round(values[0])
        elif name == "sin":
            result = _c_trig(math.sin, values[0])
        elif name == "cos":
            result = _c_trig(math.cos, values[0])
        elif name == "exp":
            result = _c_exp(values[0])
        elif name == "ln":
            result = _c_log(values[0])
        elif name == "abs":
            result = abs(values[0])
        elif name == "min":
            result = _smaller(values[0], values[1])
        elif name == "max":
            result = _larger(values[0], values[1])
        elif name == "pow":
            result = _c_pow(values[0], values[1])
        else:
            raise MirTrap(f"unsupported float method {name!r}")
        return to_f32(result) if operand_typ == "f32" else float(result)
    values = [int(a) for a in args]
    if name == "abs":
        x = values[0]
        return binary("-", 0, x, operand_typ) if x < 0 else x
    if name == "min":
        return min(values)
    if name == "max":
        return max(values)
    if name in ("popcnt", "ctz", "clz"):
        return _bits(name, values[0], int_bits(operand_typ))
    raise MirTrap(f"unsupported integer method {name!r}")
