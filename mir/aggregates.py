"""Aggregate type descriptors and runtime values for Kaelo MIR.

MIR keeps the compiler's canonical type strings as local types.  This module turns the struct/enum
definitions copied from the checked program into a small read-only type table used by the verifier,
the lowering builder and the reference interpreter.  Supported composite values are immutable
tuples, structs and enum variants; owned values are moved or dropped explicitly, so copying a
non-owned aggregate cannot introduce aliasing.
"""
from __future__ import annotations

from dataclasses import dataclass

from core.types import (
    args_of, is_owned_type, list_elem, parse_fn_ptr_type, slice_elem, split_tuple_types,
    type_node, vec_elem,
)
from mir.ir import EnumDef, SCALAR_TYPES, StructDef, TEXT_TYPES


@dataclass(frozen=True)
class StructValue:
    typ: str
    fields: tuple


@dataclass(frozen=True)
class EnumValue:
    typ: str
    variant: int
    fields: tuple


class TypeTable:
    """Read-only view of the aggregate definitions carried by a MirProgram."""

    def __init__(self, structs=(), enums=(), owning=()):
        self.structs: dict[str, StructDef] = {s.name: s for s in structs}
        self.enums: dict[str, EnumDef] = {e.name: e for e in enums}
        self.owning_structs = frozenset(owning) | frozenset(
            s.name for s in self.structs.values() if s.drop is not None
        )
        self._supported: dict[str, bool] = {}
        self._needs_drop: dict[str, bool] = {}

    # ---- shape ----
    def is_scalar(self, typ: str | None) -> bool:
        return typ in SCALAR_TYPES

    def is_text(self, typ: str | None) -> bool:
        return typ in TEXT_TYPES

    def tuple_types(self, typ: str | None) -> tuple[str, ...] | None:
        return split_tuple_types(typ) if typ else None

    def struct_fields(self, typ: str) -> tuple[tuple[str, str], ...]:
        return self.structs[typ].fields

    def field_types(self, typ: str) -> tuple[str, ...]:
        if typ in self.structs:
            return tuple(ft for _n, ft in self.structs[typ].fields)
        tup = self.tuple_types(typ)
        return tup or ()

    def field_index(self, typ: str, name: str) -> int:
        for i, (fname, _ft) in enumerate(self.struct_fields(typ)):
            if fname == name:
                return i
        raise KeyError(name)

    def enum_variants(self, typ: str) -> tuple[tuple[str, tuple[str, ...]], ...]:
        return self.enums[typ].variants

    def variant_index(self, typ: str, name: str) -> int:
        for i, (vname, _payload) in enumerate(self.enum_variants(typ)):
            if vname == name:
                return i
        raise KeyError(name)

    def variant_types(self, typ: str, index: int) -> tuple[str, ...]:
        return self.enum_variants(typ)[index][1]

    def variant_name(self, typ: str, index: int) -> str:
        return self.enum_variants(typ)[index][0]

    # ---- containers ----
    def fn_ptr_sig(self, typ: str | None):
        return parse_fn_ptr_type(typ) if typ else None

    def vec_elem(self, typ: str | None) -> str | None:
        return vec_elem(typ)

    def slice_elem(self, typ: str | None) -> str | None:
        return slice_elem(typ)

    def list_elem(self, typ: str | None) -> str | None:
        return list_elem(typ)

    def array_parts(self, typ: str | None) -> tuple[str, int] | None:
        if not typ or not typ.startswith("Array[") or not typ.endswith("]"):
            return None
        args = args_of(typ)
        if len(args) != 2:
            return None
        try:
            count = int(args[1])
        except ValueError:
            return None
        return (args[0], count) if count >= 0 else None

    def map_parts(self, typ: str | None) -> tuple[str, str] | None:
        if not typ or not (typ.startswith("HashMap[") or typ.startswith("Map[")) or not typ.endswith("]"):
            return None
        args = args_of(typ)
        return (args[0], args[1]) if len(args) == 2 else None

    def set_elem(self, typ: str | None) -> str | None:
        if not typ or not (typ.startswith("HashSet[") or typ.startswith("Set[")) or not typ.endswith("]"):
            return None
        args = args_of(typ)
        return args[0] if len(args) == 1 else None

    def mutex_inner(self, typ: str | None) -> str | None:
        if not typ or not typ.startswith("Mutex[") or not typ.endswith("]"):
            return None
        args = args_of(typ)
        return args[0] if len(args) == 1 else None

    def is_hashable(self, typ: str) -> bool:
        if typ in SCALAR_TYPES or typ in TEXT_TYPES:
            return True
        parts = split_tuple_types(typ)
        if parts is not None:
            return all(self.is_hashable(p) for p in parts)
        return typ in self.structs or typ in self.enums

    # ---- support ----
    def is_supported(self, typ: str | None, _seen: frozenset[str] = frozenset()) -> bool:
        if typ is None:
            return False
        if typ in self._supported:
            return self._supported[typ]
        if typ in SCALAR_TYPES or typ in TEXT_TYPES:
            return True
        sig = self.fn_ptr_sig(typ)
        if sig is not None:
            params, ret = sig
            return (all(self.is_supported(p) for p in params)
                    and (ret == "void" or self.is_supported(ret)))
        if typ in _seen:
            return True  # recursive types are finite through a box/list option in sema
        nxt = _seen | {typ}
        tup = split_tuple_types(typ)
        if tup is not None:
            ok = bool(tup) and all(self.is_supported(t, nxt) for t in tup)
        elif typ in self.structs:
            ok = all(self.is_supported(ft, nxt) for _n, ft in self.structs[typ].fields)
        elif typ in self.enums:
            ok = all(self.is_supported(ft, nxt) for _vn, payload in self.enums[typ].variants for ft in payload)
        elif (elem := self.vec_elem(typ)) is not None or (elem := self.slice_elem(typ)) is not None:
            ok = self.is_supported(elem, nxt)
        elif (parts := self.array_parts(typ)) is not None:
            ok = self.is_supported(parts[0], nxt)
        elif (mp := self.map_parts(typ)) is not None:
            ok = (self.is_supported(mp[0], nxt) and self.is_supported(mp[1], nxt)
                  and self.is_hashable(mp[0]))
        elif (elem := self.set_elem(typ)) is not None:
            ok = self.is_supported(elem, nxt) and self.is_hashable(elem)
        elif (inner := self.mutex_inner(typ)) is not None:
            ok = self.is_supported(inner, nxt)
        elif typ in ("AtomicI64", "AtomicBool"):
            ok = True
        else:
            ok = False
        if not _seen:
            self._supported[typ] = ok
        return ok

    def is_owned(self, typ: str) -> bool:
        return is_owned_type(typ, self.owning_structs)

    def drop_name(self, typ: str) -> str | None:
        st = self.structs.get(typ)
        return st.drop if st is not None else None

    def needs_destroy(self, typ: str) -> bool:
        """Whether destroying a value of this type can run a user destructor."""
        if typ in self._needs_drop:
            return self._needs_drop[typ]
        self._needs_drop[typ] = False  # break cycles while walking
        if typ in self.structs:
            st = self.structs[typ]
            found = st.drop is not None or any(self.needs_destroy(ft) for _n, ft in st.fields)
        elif typ in self.enums:
            found = any(self.needs_destroy(ft) for _vn, payload in self.enums[typ].variants for ft in payload)
        elif (elem := self.list_elem(typ)) is not None:
            found = self.needs_destroy(elem)
        elif (parts := self.array_parts(typ)) is not None:
            found = self.needs_destroy(parts[0])
        elif (mp := self.map_parts(typ)) is not None:
            found = self.needs_destroy(mp[0]) or self.needs_destroy(mp[1])
        elif (elem := self.set_elem(typ)) is not None:
            found = self.needs_destroy(elem)
        elif (inner := self.mutex_inner(typ)) is not None:
            found = self.needs_destroy(inner)
        else:
            parts = split_tuple_types(typ) or ()
            found = any(self.needs_destroy(ft) for ft in parts)
        self._needs_drop[typ] = found
        return found

    def collect_drops(self, typ: str, out: set[str], _seen: frozenset[str] = frozenset()) -> None:
        """Add every user drop function reachable inside values of `typ`."""
        if typ in _seen:
            return
        seen = _seen | {typ}
        if typ in self.structs:
            st = self.structs[typ]
            if st.drop is not None:
                out.add(st.drop)
            for _n, ft in st.fields:
                self.collect_drops(ft, out, seen)
        elif typ in self.enums:
            for _vn, payload in self.enums[typ].variants:
                for ft in payload:
                    self.collect_drops(ft, out, seen)
        elif (elem := self.list_elem(typ)) is not None or (elem := self.array_parts(typ) and self.array_parts(typ)[0]) is not None:
            self.collect_drops(elem, out, seen)
        elif (mp := self.map_parts(typ)) is not None:
            self.collect_drops(mp[0], out, seen)
            self.collect_drops(mp[1], out, seen)
        elif (elem := self.set_elem(typ)) is not None:
            self.collect_drops(elem, out, seen)
        elif (inner := self.mutex_inner(typ)) is not None:
            self.collect_drops(inner, out, seen)
        else:
            for ft in split_tuple_types(typ) or ():
                self.collect_drops(ft, out, seen)

    def head(self, typ: str) -> str:
        return type_node(typ).head if "[" in typ else typ

    def type_args(self, typ: str) -> tuple[str, ...]:
        return args_of(typ) if "[" in typ else ()
