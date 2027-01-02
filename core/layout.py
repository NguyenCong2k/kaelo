"""Single Source of Truth for Kaelo primitive types, struct/enum/tuple layouts, and C ABI mappings."""
from __future__ import annotations

import os
import sys

from .types import args_of, is_a, is_fn_ptr_type, is_ptr, is_shared, symbol, type_node

PRIMITIVES = {"u8", "f32", "f64", "i32", "i64", "u64", "usize", "bool"}
INT_TYPES = {"u8", "i32", "i64", "u64", "usize"}
FLOAT_TYPES = {"f32", "f64"}
SIGNED_INTS = {"i32", "i64"}
NUM_TYPES = INT_TYPES | FLOAT_TYPES
FLOAT_MAX = {"f32": 3.4028234663852886e+38, "f64": 1.7976931348623157e+308}


def round_float(value, typ: str):
    """Round a number to the IEEE value of `typ` (f32 rounds once, even for wide integers)."""
    import math
    import struct
    if typ != "f32":
        return float(value)
    if type(value) is int and abs(value) >> 24:
        shift = abs(value).bit_length() - 24
        q, rest = divmod(abs(value), 1 << shift)
        half = 1 << (shift - 1)
        q += rest > half or (rest == half and q & 1)
        value = q << shift if value > 0 else -(q << shift)
    try:
        return struct.unpack("<f", struct.pack("<f", float(value)))[0]
    except OverflowError:
        return math.copysign(math.inf, float(value))


def float_fits(value: float, typ: str) -> bool:
    """Whether a finite float value fits in `typ` after IEEE rounding without becoming infinity."""
    import math
    if not math.isfinite(value):
        return False
    if typ == "f32":
        return math.isfinite(round_float(value, "f32"))
    return True

PRIM_SIZES: dict[str, int] = {
    "u8": 1, "bool": 1, "i32": 4, "f32": 4, "f64": 8, "i64": 8, "u64": 8, "usize": 8,
}
PRIM_ALIGNS: dict[str, int] = {
    "u8": 1, "bool": 1, "i32": 4, "f32": 4, "f64": 8, "i64": 8, "u64": 8, "usize": 8,
}
PRIM_LL: dict[str, str] = {
    "u8": "i8", "f32": "float", "f64": "double", "i32": "i32", "i64": "i64",
    "u64": "i64", "usize": "i64", "bool": "i1",
}
CS_TYPES: dict[str, str] = {
    "u8": "byte", "i32": "int", "i64": "long", "u64": "ulong",
    "usize": "ulong", "f32": "float", "f64": "double", "bool": "bool",
}
CT_TYPES: dict[str, str] = {
    "u8": "ctypes.c_uint8", "i32": "ctypes.c_int32", "i64": "ctypes.c_int64",
    "u64": "ctypes.c_uint64", "usize": "ctypes.c_size_t", "f32": "ctypes.c_float",
    "f64": "ctypes.c_double", "bool": "ctypes.c_bool",
}


for _t, _bits, _cs, _ct in (
    ("i8", 8, "sbyte", "c_int8"), ("i16", 16, "short", "c_int16"),
    ("u16", 16, "ushort", "c_uint16"), ("u32", 32, "uint", "c_uint32"),
    ("isize", 64, "nint", "c_ssize_t"), ("i128", 128, None, None),
    ("u128", 128, None, None),
):
    PRIMITIVES.add(_t)
    INT_TYPES.add(_t)
    NUM_TYPES.add(_t)
    if _t.startswith("i"):
        SIGNED_INTS.add(_t)
    PRIM_SIZES[_t] = PRIM_ALIGNS[_t] = _bits // 8
    PRIM_LL[_t] = f"i{_bits}"
    if _cs:
        CS_TYPES[_t], CT_TYPES[_t] = _cs, "ctypes." + _ct

TRIPLES = {"win64": "x86_64-pc-windows-msvc", "linux-x64": "x86_64-unknown-linux-gnu", "linux-arm64": "aarch64-unknown-linux-gnu", "macos-arm64": "arm64-apple-macosx11.0.0"}


def host_target() -> str | None:
    """The build target for the machine this process runs on, or None if unsupported."""
    if sys.platform == "win32":
        return "win64"
    arm = hasattr(os, "uname") and os.uname().machine.lower() in ("arm64", "aarch64")
    return {"darwin": "macos-arm64" if arm else None, "linux": "linux-arm64" if arm else "linux-x64"}.get(sys.platform)


def public(target: str) -> str:
    """The mark of a function that a library shows to others."""
    return "dllexport " if target == "win64" else "default "


def in_box(t, structs):
    """The type of the value that a `__Box` of std/lists.klo holds. A box is one pointer, although the checker sees a list."""
    fields = structs.get(t, ()) if structs else ()
    return args_of(fields[0][1])[0] if len(fields) == 1 and fields[0][0] == "__held" else None


def is_pointer(t, structs, enums) -> bool:
    """An optional box needs no tag: the empty pointer is None."""
    return is_a(t, "Option") and bool(enums) and t in enums and in_box(enums[t][0][1][0], structs) is not None


def in_memory(t, structs, enums) -> bool:
    """Whether a value of type `t` can be of any size, because a list of fixed length lies in it."""
    if is_a(t, "Array"):
        return True
    if t in structs:
        return not in_box(t, structs) and any(in_memory(part, structs, enums) for _, part in structs[t])
    if t in enums:
        return not is_pointer(t, structs, enums) and any(in_memory(part, structs, enums) for _, payload in enums[t] for part in payload)
    return t.startswith("(") and any(in_memory(part, structs, enums) for part in args_of(t))


def ll_type(t, structs=(), enums=()):
    if t in PRIM_LL:
        return PRIM_LL[t]
    if is_fn_ptr_type(t) or is_ptr(t):
        return "ptr"
    if t in ("Str", "String", "Rng") or is_shared(t):
        return "i64"
    if t == "Arena":
        return "%arena"
    if t in structs:
        return "%struct." + t
    if t in enums:
        return "%enum." + symbol(t)
    node = type_node(t)
    if node.head in ("HashMap", "HashSet"):
        return "i64"
    if node.head == "tuple":
        return "{ " + ", ".join(ll_type(et, structs, enums) for et in args_of(t)) + " }"
    if node.head == "Slice":
        return "{ ptr, i64 }"
    if node.head == "Array":
        elem, count = args_of(t)
        return f"[{count} x {ll_type(elem, structs, enums)}]"
    if node.head == "Vec":
        return f"%vec.{symbol(args_of(t)[0])}"
    raise ValueError(f"no LLVM type for {t}")


def sizeof_bytes(t, structs, enums=None):
    return type_size_align(t, structs, enums)[0]


def flat_slot_len(typ: str, structs: dict, enums=None) -> int:
    return (sizeof_bytes(typ, structs, enums) + 7) // 8


def enum_slot_count(enum_name: str, enums: dict, structs: dict) -> int:
    best = 0
    for _vname, payload in enums.get(enum_name, ()):
        total = sum(flat_slot_len(p, structs, enums) for p in payload)
        if total > best:
            best = total
    return best


def type_size_align(typ: str, structs: dict, enums: dict | None = None) -> tuple[int, int]:
    """Unified byte size and alignment for primitives, structs, enums, tuples, caps, and handles."""
    if typ in PRIM_SIZES:
        return PRIM_SIZES[typ], PRIM_ALIGNS[typ]
    if typ in ("String", "Str") or is_fn_ptr_type(typ):
        return 8, 8
    if typ == "Arena" or is_a(typ, "Vec"):
        return 24, 8
    if is_a(typ, "Slice"):
        return 16, 8
    if is_a(typ, "Array"):
        elem, count = args_of(typ)
        size, align = type_size_align(elem, structs, enums)
        return int(count) * size, align
    if typ.startswith("("):
        off, al = 0, 1
        for et in args_of(typ):
            sz, fa = type_size_align(et, structs, enums)
            off = ((off + fa - 1) // fa) * fa + sz
            al = max(al, fa)
        return ((off + al - 1) // al) * al, al
    if in_box(typ, structs) or is_pointer(typ, structs, enums):
        return 8, 8
    if typ in structs:
        off, al = 0, 1
        for _fn, ft in structs[typ]:
            sz, fa = type_size_align(ft, structs, enums)
            off = ((off + fa - 1) // fa) * fa + sz
            al = max(al, fa)
        return ((off + al - 1) // al) * al, al
    if enums and typ in enums:
        slots = enum_slot_count(typ, enums, structs)
        if not slots:
            return 4, 4
        raw = 4 + 8 * slots
        return ((raw + 7) // 8) * 8, (8 if slots else 4)
    return 8, 8
