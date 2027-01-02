"""The methods of numbers in LLVM: `x.abs()`, `x.max(y)`, `x.sqrt()`, `x.popcnt()`."""
from __future__ import annotations

from sema.common import int_bits, is_unsigned

INTRINSIC = {"abs": "fabs", "ln": "log"}
BITS = {"popcnt": "ctpop", "ctz": "cttz", "clz": "ctlz"}
FLOAT_CMP = {"==": "oeq", "!=": "une", "<": "olt", "<=": "ole", ">": "ogt", ">=": "oge"}
INT_CMP_SIGNED = {"==": "eq", "!=": "ne", "<": "slt", "<=": "sle", ">": "sgt", ">=": "sge"}
INT_CMP_UNSIGNED = {"==": "eq", "!=": "ne", "<": "ult", "<=": "ule", ">": "ugt", ">=": "uge"}


def lower_number(g, name: str, typ: str, args: list[str], at) -> str:
    ll = g.ll_type(typ)
    if name in BITS:
        more = "" if name == "popcnt" else ", i1 false"
        count = g.let(f"call {ll} @llvm.{BITS[name]}.{ll}({ll} {args[0]}{more})")
        width = int_bits(typ)
        return count if width == 64 else g.let(f"{'zext' if width < 64 else 'trunc'} {ll} {count} to i64")
    if typ[0] == "f":
        if name == "is_nan":
            return g.let(f"fcmp uno {ll} {args[0]}, {args[0]}")
        if name in ("is_inf", "is_finite"):
            size = lower_number(g, "abs", typ, args, at)
            return g.let(f"fcmp {'oeq' if name == 'is_inf' else 'olt'} {ll} {size}, 0x7FF0000000000000")
        if name in ("min", "max"):
            # The first of two equal ones, and a number before what is none. `llvm.maxnum` may give either zero for 0.0 and -0.0:
            # then a program would write "0" in one build and "-0" in another. This is as fast.
            a, b = args
            better, none = g.let(f"fcmp {'ogt' if name == 'max' else 'olt'} {ll} {b}, {a}"), g.let(f"fcmp uno {ll} {a}, {a}")
            return g.let(f"select i1 {none}, {ll} {b}, {ll} {g.let(f'select i1 {better}, {ll} {b}, {ll} {a}')}")
        return g.let(f"call {ll} @llvm.{INTRINSIC.get(name, name)}.{typ}({', '.join(f'{ll} {x}' for x in args)})")
    sign = "u" if is_unsigned(typ) else "s"
    if name != "abs":
        return g.let(f"call {ll} @llvm.{sign}{name}.{ll}({ll} {args[0]}, {ll} {args[1]})")
    if sign == "u":
        return args[0]
    below = g.let(f"icmp slt {ll} {args[0]}, 0")
    return g.let(f"select i1 {below}, {ll} {g.emit_binary('-', '0', args[0], typ, at)}, {ll} {args[0]}")
