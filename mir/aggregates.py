"""Aggregate type descriptors and runtime values for Kaelo MIR.

MIR keeps the compiler's canonical type strings as local types.  This module turns the struct/enum
definitions copied from the checked program into a small read-only type table used by the verifier,
the lowering builder and the reference interpreter.  Supported composite values are immutable
tuples, structs and enum variants; owned values are moved or dropped explicitly, so copying a
non-owned aggregate cannot introduce aliasing.
"""
from __future__ import annotations

from dataclasses import dataclass

from core.types import is_owned_type, split_tuple_types, type_node, args_of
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

    # ---- support ----
    def is_supported(self, typ: str | None, _seen: frozenset[str] = frozenset()) -> bool:
        if typ is None:
            return False
        if typ in self._supported:
            return self._supported[typ]
        if typ in SCALAR_TYPES or typ in TEXT_TYPES:
            return True
        if typ in _seen:
            return False
        nxt = _seen | {typ}
        tup = split_tuple_types(typ)
        if tup is not None:
            ok = bool(tup) and all(self.is_supported(t, nxt) for t in tup)
        elif typ in self.structs:
            ok = all(self.is_supported(ft, nxt) for _n, ft in self.structs[typ].fields)
        elif typ in self.enums:
            ok = all(self.is_supported(ft, nxt) for _vn, payload in self.enums[typ].variants for ft in payload)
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
        else:
            for ft in split_tuple_types(typ) or ():
                self.collect_drops(ft, out, seen)

    def head(self, typ: str) -> str:
        return type_node(typ).head if "[" in typ else typ

    def type_args(self, typ: str) -> tuple[str, ...]:
        return args_of(typ) if "[" in typ else ()
