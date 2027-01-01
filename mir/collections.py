"""Mutable runtime values for Kaelo collections and text in the MIR reference interpreter.

Collections (`VecValue`, `MapValue`, `SetValue`, `TextValue`) are mutable reference objects,
matching the AST interpreter: an owned collection is moved, borrowed reads share it, and
`clone()` duplicates it.  Fixed-size `Array` values use `ArrayValue`, a value-semantics copy
container (shallow element copies on assignment, deep copies on `clone`).  `SliceValue` is a
view onto a backer.  Functions here also mirror the AST interpreter's shallow copy
(`copy_value`) and deep clone (`clone_value`) rules.
"""
from __future__ import annotations

from mir.aggregates import EnumValue, StructValue


class MirValueError(Exception):
    pass


class TextValue:
    __slots__ = ("data",)

    def __init__(self, data=b""):
        if isinstance(data, str):
            data = data.encode("utf-8")
        elif isinstance(data, TextValue):
            data = data.data
        self.data = bytearray(data)

    @classmethod
    def from_str(cls, text: str) -> "TextValue":
        return cls(text.encode("utf-8"))

    def raw(self) -> bytes:
        return bytes(self.data)

    def __len__(self) -> int:
        return len(self.data)

    def __eq__(self, other) -> bool:
        if isinstance(other, TextValue):
            return self.data == other.data
        if isinstance(other, str):
            return bytes(self.data) == other.encode("utf-8")
        if isinstance(other, (bytes, bytearray)):
            return bytes(self.data) == bytes(other)
        return NotImplemented

    def __str__(self) -> str:
        return bytes(self.data).decode("utf-8", "replace")

    def __repr__(self) -> str:
        return f"TextValue({self.raw()!r})"


class VecValue:
    __slots__ = ("elem_typ", "data", "cap")

    def __init__(self, elem_typ: str, data=None, cap: int = 0):
        self.elem_typ = elem_typ
        self.data = list(data or ())
        self.cap = max(int(cap), len(self.data))

    def ensure_cap(self, need: int) -> None:
        if need <= self.cap:
            return
        newcap = self.cap * 2 if self.cap > 0 else 4
        while newcap < need:
            newcap *= 2
        self.cap = newcap

    def push(self, value) -> None:
        self.ensure_cap(len(self.data) + 1)
        self.data.append(value)

    def pop(self):
        if not self.data:
            raise MirValueError("pop from an empty list")
        return self.data.pop()

    def clear(self) -> None:
        self.data.clear()


class MapValue:
    __slots__ = ("key_typ", "value_typ", "items")

    def __init__(self, key_typ: str, value_typ: str):
        self.key_typ = key_typ
        self.value_typ = value_typ
        self.items: dict = {}  # normalized key -> (original key, value)

    def get_pair(self, key):
        return self.items.get(norm_key(key))

    def put_pair(self, key, value):
        """Insert `key -> value`; return (previous pair or None, key that is kept)."""
        norm = norm_key(key)
        old = self.items.get(norm)
        if old is not None:
            self.items[norm] = (old[0], value)
            return old, old[0]
        self.items[norm] = (key, value)
        return None, key

    def remove(self, key):
        return self.items.pop(norm_key(key), None)

    def clear(self) -> None:
        self.items.clear()


class SetValue:
    __slots__ = ("elem_typ", "items")

    def __init__(self, elem_typ: str):
        self.elem_typ = elem_typ
        self.items: dict = {}  # normalized key -> original key

    def insert(self, key) -> bool:
        norm = norm_key(key)
        new = norm not in self.items
        if new:
            self.items[norm] = key
        return new

    def contains(self, key) -> bool:
        return norm_key(key) in self.items

    def remove(self, key) -> bool:
        return self.items.pop(norm_key(key), None) is not None

    def clear(self) -> None:
        self.items.clear()


class MutexValue:
    """A shared cell: `lock` reads and writes `value`; `into_inner` empties it."""
    __slots__ = ("value", "locked")

    def __init__(self, value):
        self.value = value
        self.locked = False


EMPTY = object()


class AtomicValue:
    """A shared atomic integer/bool cell; operations act on one cell at a time."""
    __slots__ = ("value", "typ")

    def __init__(self, value, typ: str):
        self.value = value
        self.typ = typ


class ArrayValue:
    __slots__ = ("elem_typ", "data")

    def __init__(self, elem_typ: str, data=None):
        self.elem_typ = elem_typ
        self.data = list(data or ())


class SliceValue:
    __slots__ = ("backing", "start", "length", "elem_typ")

    def __init__(self, backing, start: int, length: int, elem_typ: str):
        self.backing = backing
        self.start = start
        self.length = length
        self.elem_typ = elem_typ

    def __len__(self) -> int:
        return self.length

    def _check(self, idx) -> int:
        if isinstance(idx, bool) or not isinstance(idx, int):
            raise MirValueError("slice index must be int")
        if idx < 0 or idx >= self.length:
            raise MirValueError(f"index {idx} out of bounds for length {self.length}")
        return idx

    def _list(self):
        b = self.backing
        if isinstance(b, (VecValue, ArrayValue)):
            return b.data
        if isinstance(b, (list, bytearray)):
            return b
        if isinstance(b, TextValue):
            return b.data
        if isinstance(b, (bytes, tuple)):
            return b
        raise MirValueError("invalid slice backing")

    def get(self, idx):
        idx = self._check(idx)
        return self._list()[self.start + idx]

    def set(self, idx, value) -> None:
        idx = self._check(idx)
        b = self._list()
        if isinstance(b, (bytes, tuple)):
            raise MirValueError("cannot assign into an immutable slice")
        b[self.start + idx] = value

    def items(self):
        return self._list()[self.start:self.start + self.length]


def norm_key(value):
    if isinstance(value, TextValue):
        return bytes(value.data)
    if isinstance(value, tuple):
        return tuple(norm_key(x) for x in value)
    if isinstance(value, (bytes, bytearray)):
        return bytes(value)
    if isinstance(value, StructValue):
        return (value.typ, tuple(norm_key(x) for x in value.fields))
    if isinstance(value, EnumValue):
        return (value.typ, value.variant, tuple(norm_key(x) for x in value.fields))
    try:
        hash(value)
    except TypeError as wrong:
        raise MirValueError("value cannot be a map key") from wrong
    return value


def text_bytes(value) -> bytes:
    if isinstance(value, TextValue):
        return bytes(value.data)
    raise MirValueError("value is not text")


def type_parts(types, typ: str):
    """('vec'|'slice'|'array'|'map'|'set'|'text'|None, parts...) for a container type."""
    if typ in ("Str", "String"):
        return "text", ()
    if (elem := types.vec_elem(typ)) is not None:
        return "vec", (elem,)
    if (elem := types.slice_elem(typ)) is not None:
        return "slice", (elem,)
    if (parts := types.array_parts(typ)) is not None:
        return "array", parts
    if (parts := types.map_parts(typ)) is not None:
        return "map", parts
    if (elem := types.set_elem(typ)) is not None:
        return "set", (elem,)
    return None, ()


def copy_value(value, typ: str, types):
    """Shallow value copy mirroring interp.machine._copy_value."""
    if isinstance(value, TextValue):
        return value
    if isinstance(value, (VecValue, MapValue, SetValue, SliceValue, MutexValue, AtomicValue)):
        return value
    if isinstance(value, ArrayValue):
        return ArrayValue(value.elem_typ, [copy_value(v, types.array_parts(typ)[0], types)
                                           for v in value.data])
    parts = types.tuple_types(typ)
    if parts is not None:
        return tuple(copy_value(v, et, types) for v, et in zip(value, parts))
    if (ap := types.array_parts(typ)) is not None:
        return tuple(copy_value(v, ap[0], types) for v in value)
    if typ in types.structs:
        if types.is_owned(typ):
            return value
        return StructValue(typ, tuple(copy_value(v, ft, types)
                                      for v, (_n, ft) in zip(value.fields, types.struct_fields(typ))))
    if typ in types.enums:
        payload = types.variant_types(typ, value.variant)
        return EnumValue(typ, value.variant, tuple(copy_value(v, ft, types) for v, ft in zip(value.fields, payload)))
    return value


def clone_value(value, typ: str, types):
    """Deep duplicate for clone()/lib_copy/get-of-owned."""
    if isinstance(value, TextValue):
        return TextValue(bytes(value.data))
    if isinstance(value, VecValue):
        return VecValue(typ and types.vec_elem(typ) or value.elem_typ,
                        [clone_value(v, types.vec_elem(typ) or value.elem_typ, types) for v in value.data],
                        len(value.data))
    if isinstance(value, MapValue):
        kt, vt = types.map_parts(typ) or (value.key_typ, value.value_typ)
        out = MapValue(kt, vt)
        for k, v in value.items.values():
            out.put_pair(clone_value(k, kt, types), clone_value(v, vt, types))
        return out
    if isinstance(value, SetValue):
        et = types.set_elem(typ) or value.elem_typ
        out = SetValue(et)
        for k in value.items.values():
            out.insert(clone_value(k, et, types))
        return out
    if isinstance(value, ArrayValue):
        elem = (types.array_parts(typ) or (value.elem_typ, len(value.data)))[0]
        return ArrayValue(elem, [clone_value(v, elem, types) for v in value.data])
    if isinstance(value, (MutexValue, AtomicValue)):
        return value
    if isinstance(value, SliceValue):
        elem = types.slice_elem(typ) or value.elem_typ
        items = [clone_value(v, elem, types) for v in value.items()]
        return SliceValue(items, 0, len(items), elem)
    if typ in types.structs:
        fields = tuple(clone_value(v, ft, types)
                       for v, (_n, ft) in zip(value.fields, types.struct_fields(typ)))
        return StructValue(typ, fields)
    if typ in types.enums:
        payload = types.variant_types(typ, value.variant)
        return EnumValue(typ, value.variant,
                         tuple(clone_value(v, ft, types) for v, ft in zip(value.fields, payload)))
    parts = types.tuple_types(typ)
    if parts is not None:
        return tuple(clone_value(v, et, types) for v, et in zip(value, parts))
    if (ap := types.array_parts(typ)) is not None:
        return tuple(clone_value(v, ap[0], types) for v in value)
    return value


def sequence_len(value, typ: str, types) -> int:
    kind, parts = type_parts(types, typ)
    if isinstance(value, TextValue):
        return len(value.data)
    if isinstance(value, (VecValue, ArrayValue)):
        return len(value.data)
    if isinstance(value, SliceValue):
        return value.length
    if isinstance(value, MapValue):
        return len(value.items)
    if isinstance(value, SetValue):
        return len(value.items)
    if kind == "array":
        return len(value)
    if isinstance(value, (list, tuple, bytes, bytearray)):
        return len(value)
    raise MirValueError(f"value of type {typ} has no length")


def sequence_item(value, typ: str, index, types):
    kind, parts = type_parts(types, typ)
    if isinstance(value, TextValue):
        raw = bytes(value.data)
        if isinstance(index, bool) or not isinstance(index, int) or index < 0 or index >= len(raw):
            raise MirValueError(f"index {index} out of bounds for length {len(raw)}")
        return raw[index]
    if isinstance(value, (VecValue, ArrayValue)):
        if isinstance(index, bool) or not isinstance(index, int) or index < 0 or index >= len(value.data):
            raise MirValueError(f"index {index} out of bounds for length {len(value.data)}")
        return value.data[index]
    if isinstance(value, SliceValue):
        return value.get(index)
    if isinstance(value, tuple):
        if isinstance(index, bool) or not isinstance(index, int) or index < 0 or index >= len(value):
            raise MirValueError(f"index {index} out of bounds for length {len(value)}")
        return value[index]
    if isinstance(value, MapValue):
        pair = value.get_pair(index)
        if pair is None:
            shown = index if not isinstance(index, TextValue) else f'"{index}"'
            raise MirValueError(f"no such key {shown}")
        return pair[1]
    if isinstance(value, SetValue):
        raise MirValueError("a set is not indexed")
    raise MirValueError(f"value of type {typ} is not indexable")


def sequence_set(value, typ: str, index, item, types):
    """Set one element; mutable containers change in place and return themselves, tuples return a new tuple."""
    kind, parts = type_parts(types, typ)
    if isinstance(value, (VecValue, ArrayValue)):
        if isinstance(index, bool) or not isinstance(index, int) or index < 0 or index >= len(value.data):
            raise MirValueError(f"index {index} out of bounds for length {len(value.data)}")
        value.data[index] = copy_value(item, value.elem_typ, types)
        return value
    if isinstance(value, SliceValue):
        value.set(index, copy_value(item, value.elem_typ, types))
        return value
    if isinstance(value, tuple):
        if isinstance(index, bool) or not isinstance(index, int) or index < 0 or index >= len(value):
            raise MirValueError(f"index {index} out of bounds for length {len(value)}")
        parts_ = list(value)
        elem = types.tuple_types(typ)[index] if types.tuple_types(typ) else typ
        parts_[index] = copy_value(item, elem, types)
        return tuple(parts_)
    if isinstance(value, MapValue):
        vt = (types.map_parts(typ) or (value.key_typ, value.value_typ))[1]
        value.put_pair(index, copy_value(item, vt, types))
        return value
    raise MirValueError(f"value of type {typ} does not support indexed assignment")


def make_slice(backing, start: int, length: int, elem_typ: str) -> SliceValue:
    if isinstance(backing, SliceValue):
        start += backing.start
        backing = backing.backing
    return SliceValue(backing, start, length, elem_typ)
