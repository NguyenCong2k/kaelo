"""The one spelling of a type inside the compiler, and the one reader of it.

A type is a text: `i64`, `Vec[i64]`, `HashMap[String,Option[lib__Order]]`, `(i64, Str)`, `fn(i64) -> bool`. Every
container is written the same way, so nobody has to know how a certain one is spelled: ask `is_a`, `args_of`, `type_node`,
and put a new type together with `made`.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

ARITY = {head: 1 for head in "Vec Slice Option HashSet Mutex Channel CPtr CMutPtr".split()}
ARITY.update(dict.fromkeys(("HashMap", "Result", "Array"), 2))  # the length of an Array stands where a type does
RESOLVED = "$="  # in front of a type that is resolved already, so that every module can name it


@dataclass(frozen=True)
class TypeNode:
    head: str
    args: tuple[TypeNode, ...] = ()

    def __str__(self):
        return made(self.head, *map(str, self.args)) if self.args else self.head


@lru_cache(maxsize=8192)
def type_node(t: str) -> TypeNode:
    t = t.strip()
    if t.startswith(("fn(", RESOLVED)):  # one unit
        return TypeNode(t)
    tup = split_tuple_types(t)
    if tup:
        return TypeNode("tuple", tuple(map(type_node, tup)))
    if "[" not in t:
        return TypeNode(t)
    base, raw = t.split("[", 1)
    if not raw.endswith("]"):
        raise ValueError(t)
    parts = split_commas(raw[:-1])
    if not all(parts):
        raise ValueError(t)
    return TypeNode(base, tuple(map(type_node, parts)))


def made(head: str, *args: str) -> str:
    """The type `head` of these types: made("HashMap", "i64", "Str")."""
    return f"({', '.join(args)})" if head == "tuple" else f"{head}[{','.join(args)}]"


@lru_cache(maxsize=8192)
def args_of(t: str) -> tuple[str, ...]:
    """The types between the brackets, or in the tuple."""
    return tuple(map(str, type_node(t).args))


@lru_cache(maxsize=32768)
def is_a(t: str | None, *heads: str) -> bool:
    """Is it one of these containers? is_a("Vec[i64]", "Vec", "Slice")"""
    return bool(t) and t[-1] == "]" and t.partition("[")[0] in heads


def element(t: str | None, *heads: str) -> str | None:
    """What a `Vec`, `Slice`, ... holds, or None if `t` is not one of these containers."""
    return args_of(t)[0] if is_a(t, *heads) else None


def slice_elem(t: str | None) -> str | None:
    return element(t, "Slice")


def vec_elem(t: str | None) -> str | None:
    return element(t, "Vec")


LIVE = "__live"  # the last field of a struct with a `drop`: false in the zeroes that a moved value leaves behind


def list_elem(t: str | None) -> str | None:
    """What a list of any kind holds: one that grows, a view, or one of fixed length."""
    return element(t, "Vec", "Slice", "Array")


def own_elem(t: str | None) -> str | None:
    """What a list holds that has room of its own, so a list but no view."""
    return element(t, "Vec", "Array")


@lru_cache(maxsize=1024)
def array_parts(t: str | None) -> tuple[str, int] | None:
    """(element type, count) when `t` is `Array[T,N]`, else None."""
    if not t or not t.startswith("Array[") or not t.endswith("]"):
        return None
    args = args_of(t)
    if len(args) != 2:
        return None
    try:
        count = int(args[1])
    except ValueError:
        return None
    return (args[0], count) if count >= 0 else None


def items_of(t: str) -> str:
    """What an Array holds in the end, however many lie in one another; any other type is what it is."""
    return items_of(args_of(t)[0]) if is_a(t, "Array") else t


# ---- a type inside the name of something else ----
def symbol(t: str) -> str:
    """A name of letters, digits and '_' for a type: for what is made for it, and for LLVM."""
    if t.isidentifier() and not t.startswith(("Vec_", "AEGx")) and "__" not in t:
        return t
    inner = element(t, "Vec")
    return "Vec_" + inner if inner and inner.isalnum() else "AEGx" + t.encode().hex()


def of_symbol(name: str) -> str:
    """The type that `symbol` gave this name."""
    if name.startswith("AEGx"):
        return bytes.fromhex(name[4:]).decode()
    return made("Vec", name[4:]) if name.startswith("Vec_") else name


def name_parts(name: str) -> tuple[str, ...]:
    """The pieces of a name the compiler joins with '__': an owner, type arguments and a method."""
    return tuple(part for part in name.split("__") if part)


# ---- what a type is ----
def stored_key(t: str) -> str:
    """What a map or a set holds for a key of type `t`: a tuple is packed into a text."""
    return "String" if t.startswith("(") else t


def is_shared(t: str) -> bool:
    """What several threads may use at once. There is one of it: it is never copied."""
    return t in ("AtomicI64", "AtomicBool") or is_a(t, "Mutex", "Channel")


def is_owned_type(t, owning_structs=()):
    if t in owning_structs or t in ("Arena", "String") or is_shared(t):
        return True
    node = type_node(t)
    if node.head in ("tuple", "Option", "Result", "Array"):
        return any(is_owned_type(arg, owning_structs) for arg in args_of(t))
    return node.head in ("Vec", "HashMap", "HashSet")


def is_ptr(t):
    return t == "RawPtr" or is_a(t, "CPtr", "CMutPtr")


def is_fn_ptr_type(t: str | None) -> bool:
    return bool(t and t.startswith("fn(") and ")" in t)


# ---- reading ----
def split_commas(text: str) -> list[str]:
    """Split at commas outside brackets."""
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        depth += (ch in "([{") - (ch in ")]}")
        if ch == "," and depth == 0:
            parts.append(text[start:i].strip())
            start = i + 1
    return parts + [text[start:].strip()] if text[start:] else parts


def split_tuple_types(t: str | None) -> tuple[str, ...] | None:
    """If t is a tuple type '(T1, T2, ...)' return its element types, else None."""
    if not t or not (t.startswith("(") and t.endswith(")")):
        return None
    parts = split_commas(t[1:-1].strip())
    return tuple(parts) if len(parts) > 1 and all(parts) else None


def parse_fn_ptr_type(t: str) -> tuple[tuple[str, ...], str] | None:
    """Parse 'fn(T1, T2) -> R' or 'fn(T1, T2)' into (param_types, ret_type_or_void)."""
    if not is_fn_ptr_type(t):
        return None
    depth = 0
    for close, ch in enumerate(t):
        depth += (ch == "(") - (ch == ")")
        if ch == ")" and depth == 0:
            break
    else:
        return None
    rest = t[close + 1:].strip()
    if rest and not rest.startswith("->"):
        return None
    return tuple(split_commas(t[3:close].strip())), rest[2:].strip() or "void"
