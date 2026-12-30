"""How C passes a structure by value on Windows x64, System V x86-64 and ARM64."""
from __future__ import annotations

from dataclasses import dataclass

from core.layout import FLOAT_TYPES, ll_type, type_size_align
from .types import args_of, is_a

# C callers and callees rely on small integers being extended to 32 bits.
_EXTENDED = {"bool": "zeroext ", "u8": "zeroext ", "u16": "zeroext ", "i8": "signext ", "i16": "signext "}
REGISTERS = {"linux-x64": (6, 8)}  # for whole numbers and for floats; elsewhere LLVM counts them


def c_ext(typ: str | None) -> str:
    return _EXTENDED.get(typ, "")


@dataclass(frozen=True)
class Passed:
    """A structure in registers is cut into pieces that stand 8 bytes apart. Without pieces it stays in memory."""
    type: str
    size: int
    align: int
    pieces: tuple[str, ...]
    copied: bool = False  # a structure in memory lies among the arguments; otherwise C gets its address

    @property
    def parameters(self) -> list[str]:
        return list(self.pieces) or [f"ptr byval({self.type}) align {self.align}" if self.copied else "ptr"]

    @property
    def result(self) -> str:
        """What the C function returns; `void` if the caller says where the result goes."""
        return "void" if not self.pieces else self.pieces[0] if len(self.pieces) == 1 else "{ " + ", ".join(self.pieces) + " }"

    @property
    def result_place(self) -> str:
        return f"ptr sret({self.type}) align {self.align}"


def passed(typ: str, target: str, structs) -> Passed:
    size, align = type_size_align(typ, structs)
    whole = (f"i{size * 8}",) if size in (1, 2, 4, 8) else ()
    if target == "win64":
        pieces = whole
    elif target == "linux-x64":
        pieces = _eightbytes(_scalars(typ, structs), size) if size <= 16 else ()
    else:
        floats = [t for _, _, t in _scalars(typ, structs)]
        if len(floats) <= 4 and set(floats) in ({"f32"}, {"f64"}) and size == len(floats) * (4 if floats[0] == "f32" else 8):
            pieces = (f"[{len(floats)} x {'float' if floats[0] == 'f32' else 'double'}]",)
        else:
            pieces = whole or (("i64",) if size < 8 else ("[2 x i64]",) if size <= 16 else ())
    return Passed(ll_type(typ, structs), size, align, pieces, target == "linux-x64")


def signature(returns, takes, target: str, structs) -> tuple[Passed | None, list[Passed | None]]:
    """The result and each (type, mode) that a C function takes; None for what is no structure.

    On System V a structure goes into registers only if all its pieces still fit (3.2.3).
    """
    def by_value(t):
        return passed(t, target, structs) if t in structs else None
    result, out = by_value(returns), []
    free = dict(zip(("int", "float"), REGISTERS.get(target, (1000, 1000))))
    free["int"] -= bool(result and not result.pieces)
    for t, mode in takes:
        p = None
        if is_a(t, "Slice"):
            need = ["int", "int"]
        elif mode == "inout":
            need = ["int"]
        elif p := by_value(t):
            need = ["int" if x.startswith("i") else "float" for x in p.pieces]
            if any(need.count(k) > free[k] for k in free):
                p, need = Passed(p.type, p.size, p.align, (), p.copied), []
        else:
            need = ["float" if t in FLOAT_TYPES else "int"]
        for k in need:
            free[k] = max(0, free[k] - 1)
        out.append(p)
    return result, out


def _scalars(typ: str, structs, start=0) -> list[tuple[int, int, str]]:
    """(first byte, end, type) of every number in it."""
    if is_a(typ, "Array"):
        fields = [args_of(typ)[0]] * int(args_of(typ)[1])
    elif typ in structs:
        fields = [t for _, t in structs[typ]]
    else:
        return [(start, start + type_size_align(typ, structs)[0], typ)]
    out, at = [], start
    for t in fields:
        size, align = type_size_align(t, structs)
        at = (at + align - 1) // align * align
        out += _scalars(t, structs, at)
        at += size
    return out


def _eightbytes(scalars, size: int) -> tuple[str, ...]:
    out = []
    for start in range(0, size, 8):
        inside = [t for a, b, t in scalars if a < start + 8 and b > start]
        bytes_here = min(8, size - start)
        if inside and all(t in FLOAT_TYPES for t in inside):
            out.append("double" if inside == ["f64"] else "float" if bytes_here == 4 else "<2 x float>")
        else:
            out.append(f"i{bytes_here * 8}" if size <= 8 and bytes_here in (1, 2, 4, 8) else "i64")
    return tuple(out)
