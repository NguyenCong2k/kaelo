"""Reference semantics of Kaelo's collection/text/library builtins for MIR.

The lowering emits a generic `Builtin` instruction naming the operation (`kind`) and its
operand locals.  This module implements those operations against the mutable wrapper values
in `mir/collections.py`.  It intentionally owns its semantics instead of importing `interp/`.
"""
from __future__ import annotations

import math
import re
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, Context
from fractions import Fraction

from core.layout import FLOAT_TYPES, INT_TYPES, round_float
from core.types import args_of, is_a, stored_key
from mir.aggregates import EnumValue, TypeTable
from mir.ir import TEXT_TYPES
from mir.collections import (
    AtomicValue, EMPTY, ArrayValue, MapValue, MirValueError, MutexValue, SetValue, SliceValue,
    TextValue, VecValue, clone_value, copy_value, norm_key, sequence_item, sequence_len,
    sequence_set, type_parts,
)

# Kinds handled by execute().  Lowering rejects any other builtin kind with MirUnsupported.
SUPPORTED_KINDS = frozenset({
    # synthetic lowering/index/iteration helpers
    "__len", "__getitem", "__setitem", "__iter_item", "__clone", "lib_box", "map_slot",
    "__const_seq", "__box_share",
    # vectors
    "vec_new", "vec_push", "vec_pop", "vec_try_pop", "vec_clear", "vec_reserve",
    "vec_resize", "vec_truncate", "vec_swap", "vec_swap_remove", "vec_reverse",
    "vec_sort", "vec_extend_from_slice", "vec_clone", "vec_capacity", "deep_clone",
    # arrays and slices
    "array_of", "array_fill", "slice_view", "slice_first", "slice_last",
    "slice_fill", "slice_swap", "slice_copy_from_slice", "lib_sort_by",
    # maps and sets
    "lib_map_new", "lib_map_clear", "lib_map_keys", "lib_insert", "lib_get", "lib_look",
    "lib_contains", "lib_remove", "lib_set_new", "lib_set_clear", "lib_set_keys",
    "lib_set_insert", "lib_set_remove", "lib_set_contains",
    # shared cells: Mutex/Atomic
    "lib_mutex_new", "lib_into_inner", "mutex_get", "mutex_set",
    "lib_atomic_new", "lib_atomic_load", "lib_atomic_store", "lib_atomic_swap",
    "lib_atomic_cmp", "lib_atomic_add", "lib_atomic_sub", "lib_atomic_min", "lib_atomic_max",
    # text
    "lib_new", "lib_from_str", "lib_str_clone", "lib_as_str", "lib_as_bytes",
    "lib_push_str", "lib_push_i64", "lib_push_u64", "lib_push_f64", "lib_push_f32",
    "lib_push_byte", "lib_push_word", "lib_word_at", "lib_str_contains",
    "lib_str_starts_with", "lib_str_ends_with", "lib_str_find", "lib_str_find_last",
    "lib_len", "lib_cmp", "lib_eq", "lib_trim", "lib_cut", "lib_split", "lib_utf8",
    "lib_text_fixed", "lib_text_i64", "lib_text_u64", "lib_text_f64", "lib_text_f32",
    "lib_str_parse_i64", "lib_str_parse_f64",
    # io
    "lib_print_str", "lib_println_str", "lib_eprintln",
})

class _SignatureError(Exception):
    pass


def validate_builtin(kind, types: TypeTable, has_receiver: bool, arg_types: tuple[str, ...],
                     result_typ: str | None, meta: dict, functions=None) -> str | None:
    """Check the operand types, arity and result of one Builtin; None when it is well typed."""
    def bad(message):
        raise _SignatureError(message)

    def norm(t):
        if t is None:
            return None
        return re.sub(r"(?<![A-Za-z0-9_])Str(?![A-Za-z0-9_])", "String", t)

    arg_types = tuple(norm(t) for t in arg_types)
    result_typ = norm(result_typ)

    def rest():
        return arg_types[1:] if has_receiver else arg_types

    def recv():
        if not has_receiver or not arg_types:
            bad("needs a receiver")
        return arg_types[0]

    def void():
        if result_typ is not None:
            bad(f"must not have a result, got {result_typ!r}")

    def result(expected):
        if result_typ != expected:
            bad(f"result has type {result_typ!r}, expected {expected!r}")

    def arity(n):
        a = rest()
        if len(a) != n:
            bad(f"takes {n} argument(s), got {len(a)}")
        return a

    def integer(t):
        return t in INT_TYPES

    def text(t):
        return t in TEXT_TYPES

    def seq_elem(t):
        if text(t):
            return "u8"
        e = types.vec_elem(t) or types.slice_elem(t)
        if e is not None:
            return e
        ap = types.array_parts(t)
        return ap[0] if ap is not None else None

    def is_seq(t):
        return text(t) or seq_elem(t) is not None

    def option_arg(t, expected=None):
        if not t or not is_a(t, "Option"):
            return None
        parts = args_of(t)
        if len(parts) != 1:
            return None
        if expected is not None and parts[0] != expected:
            return None
        return parts[0]

    def result_option(expected=None):
        if option_arg(result_typ, expected) is None:
            bad(f"result must be Option[{expected or '...'}], got {result_typ!r}")

    def result_enum(name, payload_count=None):
        if not result_typ or not is_a(result_typ, name):
            bad(f"result must be {name}[...], got {result_typ!r}")
        parts = args_of(result_typ)
        if payload_count is not None and len(parts) != payload_count:
            bad(f"result must be {name} with {payload_count} type argument(s)")

    def remote_receiver():
        if has_receiver:
            bad("must not have a receiver")

    try:
        if kind in ("__len", "lib_len"):
            r = recv()
            if not (is_seq(r) or types.map_parts(r) is not None or types.set_elem(r) is not None):
                bad(f"receiver has no length: {r}")
            arity(0)
            result("usize")
        elif kind == "__getitem":
            r = recv()
            (idx,) = arity(1)
            mp = types.map_parts(r)
            if mp is not None:
                if idx != stored_key(mp[0]):
                    bad(f"index has type {idx}, expected key {stored_key(mp[0])}")
                result(mp[1])
            elif is_seq(r):
                if not integer(idx):
                    bad(f"index has type {idx}, expected an integer")
                if text(r):
                    if result_typ not in INT_TYPES:
                        bad(f"text byte index has type {result_typ}, expected u8")
                else:
                    result(seq_elem(r))
            else:
                bad(f"receiver is not indexable: {r}")
        elif kind == "map_slot":
            r = recv()
            (key,) = arity(1)
            mp = types.map_parts(r)
            if mp is None:
                bad(f"receiver is not a map: {r}")
            if key != stored_key(mp[0]):
                bad(f"key has type {key}, expected {stored_key(mp[0])}")
            result(mp[1])
        elif kind == "__setitem":
            r = recv()
            idx, value = arity(2)
            mp = types.map_parts(r)
            if mp is not None:
                if idx != stored_key(mp[0]) or value != mp[1]:
                    bad(f"map assignment needs ({stored_key(mp[0])}, {mp[1]}), got ({idx}, {value})")
            elif is_seq(r) and not text(r):
                if not integer(idx) or value != seq_elem(r):
                    bad(f"sequence assignment needs (integer, {seq_elem(r)}), got ({idx}, {value})")
            else:
                bad(f"receiver is not assignable by index: {r}")
            if result_typ is not None and result_typ != r:
                bad(f"result has type {result_typ!r}, expected {r!r} or void")
        elif kind == "__iter_item":
            r = recv()
            (idx,) = arity(1)
            if not integer(idx):
                bad(f"index has type {idx}, expected an integer")
            mp = types.map_parts(r)
            se = types.set_elem(r)
            if mp is not None:
                result(stored_key(mp[0]))
            elif se is not None:
                result(se)
            elif is_seq(r):
                if text(r):
                    if result_typ not in INT_TYPES:
                        bad(f"text iteration has type {result_typ}, expected u8")
                else:
                    result(seq_elem(r))
            else:
                bad(f"receiver is not iterable: {r}")
        elif kind == "__clone":
            r = recv()
            arity(0)
            result(r)
        elif kind == "__const_seq":
            remote_receiver()
            elements = rest()
            ck = None
            elem = None
            if types.vec_elem(result_typ or "") is not None:
                ck, elem = "vec", types.vec_elem(result_typ)
            elif types.slice_elem(result_typ or "") is not None:
                ck, elem = "slice", types.slice_elem(result_typ)
            elif (ap := types.array_parts(result_typ or "")) is not None:
                ck, (elem, count) = "array", ap
                if len(elements) != count:
                    bad(f"array constant takes {count} items, got {len(elements)}")
            if ck is None:
                bad(f"result is not a sequence: {result_typ}")
            for i, t in enumerate(elements):
                if t != elem:
                    bad(f"item {i} has type {t}, expected {elem}")
        elif kind == "lib_box":
            remote_receiver()
            (value,) = arity(1)
            elem = types.vec_elem(result_typ or "")
            if elem is None or elem != value:
                bad(f"box of {value} must produce Vec[{value}], got {result_typ}")
        elif kind == "__box_share":
            remote_receiver()
            (value,) = arity(1)
            elem = types.vec_elem(result_typ or "")
            if elem is None or elem != value:
                bad(f"shared box of {value} must produce Vec[{value}], got {result_typ}")
            if not types.is_owned(value):
                bad(f"shared box needs an owned value, got {value}")
        elif kind == "vec_new":
            remote_receiver()
            elem = types.vec_elem(result_typ or "")
            if elem is None:
                bad(f"result is not a Vec: {result_typ}")
            cap = bool(meta.get("has_capacity"))
            a = rest()
            if cap:
                if len(a) != 1 or not integer(a[0]):
                    bad(f"capacity form takes one integer, got {a}")
            elif a:
                bad(f"takes no arguments, got {a}")
        elif kind == "vec_push":
            r = recv()
            elem = types.vec_elem(r)
            if elem is None:
                bad(f"receiver is not a Vec: {r}")
            (value,) = arity(1)
            if value != elem:
                bad(f"pushed value has type {value}, expected {elem}")
            void()
        elif kind == "vec_pop":
            r = recv()
            elem = types.vec_elem(r)
            if elem is None:
                bad(f"receiver is not a Vec: {r}")
            arity(0)
            result(elem)
        elif kind == "vec_try_pop":
            r = recv()
            elem = types.vec_elem(r)
            if elem is None:
                bad(f"receiver is not a Vec: {r}")
            arity(0)
            result_option(elem)
        elif kind == "vec_clear":
            r = recv()
            if types.vec_elem(r) is None:
                bad(f"receiver is not a Vec: {r}")
            arity(0)
            void()
        elif kind == "vec_reserve":
            r = recv()
            if types.vec_elem(r) is None:
                bad(f"receiver is not a Vec: {r}")
            (cap,) = arity(1)
            if not integer(cap):
                bad(f"capacity has type {cap}, expected usize")
            void()
        elif kind == "vec_capacity":
            r = recv()
            if types.vec_elem(r) is None:
                bad(f"receiver is not a Vec: {r}")
            arity(0)
            result("usize")
        elif kind == "vec_resize":
            r = recv()
            elem = types.vec_elem(r)
            if elem is None:
                bad(f"receiver is not a Vec: {r}")
            n, value = arity(2)
            if not integer(n) or value != elem:
                bad(f"resize needs (integer, {elem}), got ({n}, {value})")
            void()
        elif kind == "vec_truncate":
            r = recv()
            if types.vec_elem(r) is None:
                bad(f"receiver is not a Vec: {r}")
            (n,) = arity(1)
            if not integer(n):
                bad(f"length has type {n}, expected usize")
            void()
        elif kind == "vec_swap":
            r = recv()
            if types.vec_elem(r) is None and types.array_parts(r) is None:
                bad(f"receiver is not a Vec or Array: {r}")
            i, j = arity(2)
            if not integer(i) or not integer(j):
                bad(f"indices must be integers, got ({i}, {j})")
            void()
        elif kind == "vec_swap_remove":
            r = recv()
            elem = types.vec_elem(r)
            if elem is None:
                bad(f"receiver is not a Vec: {r}")
            (i,) = arity(1)
            if not integer(i):
                bad(f"index has type {i}, expected integer")
            result(elem)
        elif kind in ("vec_reverse", "vec_sort"):
            r = recv()
            if types.vec_elem(r) is None and types.array_parts(r) is None:
                bad(f"receiver is not a Vec or Array: {r}")
            arity(0)
            void()
        elif kind == "vec_extend_from_slice":
            r = recv()
            elem = types.vec_elem(r)
            if elem is None:
                bad(f"receiver is not a Vec: {r}")
            (src,) = arity(1)
            se = seq_elem(src)
            if se is None or se != elem:
                bad(f"source must be a slice/sequence of {elem}, got {src}")
            void()
        elif kind in ("vec_clone", "deep_clone"):
            r = recv()
            elem = types.vec_elem(result_typ or "")
            if elem is None or (types.vec_elem(r) is not None and types.vec_elem(r) != elem):
                bad(f"clone of {r} cannot produce {result_typ}")
            arity(0)
        elif kind == "lib_sort_by":
            r = recv()
            if seq_elem(r) is None:
                bad(f"receiver is not a sequence: {r}")
            natural = meta.get("natural")
            if natural:
                if natural not in ("up", "down"):
                    bad(f"natural sort direction {natural!r} is invalid")
                arity(0)
            else:
                closure = meta.get("closure")
                if not isinstance(closure, str) or not closure:
                    bad("sort_by closure is missing")
                if functions is not None:
                    target = functions.get(closure)
                    if target is None:
                        bad(f"sort_by names unknown closure function {closure!r}")
                    tloc = target.local_map()
                    params = [norm(tloc[pid].typ) for pid in target.params]
                    se = seq_elem(r)
                    if len(params) < 2 or params[0] != se or params[1] != se:
                        bad(f"sort_by closure must compare two {se} values, got {params[:2]}")
                    if target.return_type not in INT_TYPES:
                        bad(f"sort_by closure must return an integer, got {target.return_type}")
                    if len(params) - 2 != len(rest()):
                        bad(f"sort_by closure takes {len(params) - 2} capture(s), got {len(rest())}")
                    for i, (pt, at) in enumerate(zip(params[2:], rest())):
                        if pt != at:
                            bad(f"sort_by capture {i} has type {at}, expected {pt}")
            void()
        elif kind == "array_of":
            remote_receiver()
            ap = types.array_parts(result_typ or "")
            if ap is None:
                bad(f"result is not an Array: {result_typ}")
            elem, count = ap
            a = rest()
            if len(a) != count:
                bad(f"array literal takes {count} items, got {len(a)}")
            for i, t in enumerate(a):
                if t != elem:
                    bad(f"item {i} has type {t}, expected {elem}")
        elif kind == "array_fill":
            remote_receiver()
            ap = types.array_parts(result_typ or "")
            if ap is None:
                bad(f"result is not an Array: {result_typ}")
            elem, count = ap
            a = rest()
            if len(a) not in (1, 2):
                bad(f"takes 1 or 2 arguments, got {len(a)}")
            if a[0] != elem:
                bad(f"fill value has type {a[0]}, expected {elem}")
            if len(a) == 2 and not integer(a[1]):
                bad(f"count has type {a[1]}, expected integer")
        elif kind == "slice_view":
            r = recv()
            se = seq_elem(r)
            if se is None:
                bad(f"receiver is not a sequence: {r}")
            full = bool(meta.get("full"))
            a = rest()
            if full:
                if a:
                    bad(f"full slice takes no bounds, got {a}")
            else:
                if len(a) != 2 or not all(integer(t) for t in a):
                    bad(f"bounded slice needs two integer bounds, got {a}")
            if types.slice_elem(result_typ or "") != se:
                bad(f"slice result must be Slice[{se}], got {result_typ}")
            elem_meta = meta.get("elem")
            if elem_meta is not None and elem_meta != se:
                bad(f"slice metadata element {elem_meta} differs from {se}")
        elif kind in ("slice_first", "slice_last"):
            r = recv()
            se = seq_elem(r)
            if se is None:
                bad(f"receiver is not a sequence: {r}")
            arity(0)
            result_option(se)
        elif kind == "slice_fill":
            r = recv()
            se = seq_elem(r)
            if se is None:
                bad(f"receiver is not a sequence: {r}")
            (value,) = arity(1)
            if value != se:
                bad(f"fill value has type {value}, expected {se}")
            void()
        elif kind == "slice_swap":
            r = recv()
            if seq_elem(r) is None:
                bad(f"receiver is not a sequence: {r}")
            i, j = arity(2)
            if not integer(i) or not integer(j):
                bad(f"indices must be integers, got ({i}, {j})")
            void()
        elif kind == "slice_copy_from_slice":
            r = recv()
            se = seq_elem(r)
            if se is None:
                bad(f"receiver is not a sequence: {r}")
            (src,) = arity(1)
            if seq_elem(src) != se:
                bad(f"source must hold {se}, got {src}")
            void()
        elif kind == "lib_map_new":
            remote_receiver()
            if types.map_parts(result_typ or "") is None:
                bad(f"result is not a Map: {result_typ}")
            a = rest()
            if len(a) > 1 or (a and not integer(a[0])):
                bad(f"takes at most one integer capacity, got {a}")
        elif kind == "lib_map_clear":
            r = recv()
            if types.map_parts(r) is None:
                bad(f"receiver is not a Map: {r}")
            arity(0)
            void()
        elif kind == "lib_insert":
            r = recv()
            mp = types.map_parts(r)
            if mp is None:
                bad(f"receiver is not a Map: {r}")
            k, v = arity(2)
            if k != stored_key(mp[0]) or v != mp[1]:
                bad(f"insert needs ({stored_key(mp[0])}, {mp[1]}), got ({k}, {v})")
            void()
        elif kind in ("lib_get", "lib_look"):
            r = recv()
            mp = types.map_parts(r)
            if mp is None:
                bad(f"receiver is not a Map: {r}")
            (k,) = arity(1)
            if k != stored_key(mp[0]):
                bad(f"key has type {k}, expected {stored_key(mp[0])}")
            result_option(mp[1])
        elif kind == "lib_contains":
            r = recv()
            mp = types.map_parts(r)
            se = types.set_elem(r)
            (key,) = arity(1)
            if mp is not None:
                if key != stored_key(mp[0]):
                    bad(f"key has type {key}, expected {stored_key(mp[0])}")
            elif se is not None:
                if key != stored_key(se):
                    bad(f"key has type {key}, expected {stored_key(se)}")
            else:
                bad(f"receiver is not a Map or Set: {r}")
            result("bool")
        elif kind == "lib_remove":
            r = recv()
            mp = types.map_parts(r)
            if mp is None:
                bad(f"receiver is not a Map: {r}")
            (key,) = arity(1)
            if key != stored_key(mp[0]):
                bad(f"key has type {key}, expected {stored_key(mp[0])}")
            result("bool")
        elif kind == "lib_map_keys":
            r = recv()
            mp = types.map_parts(r)
            if mp is None:
                bad(f"receiver is not a Map: {r}")
            arity(0)
            if types.vec_elem(result_typ or "") != stored_key(mp[0]):
                bad(f"result must be Vec[{stored_key(mp[0])}], got {result_typ}")
        elif kind == "lib_set_new":
            remote_receiver()
            if types.set_elem(result_typ or "") is None:
                bad(f"result is not a Set: {result_typ}")
            arity(0)
        elif kind == "lib_set_insert":
            r = recv()
            se = types.set_elem(r)
            if se is None:
                bad(f"receiver is not a Set: {r}")
            (key,) = arity(1)
            if key != stored_key(se):
                bad(f"key has type {key}, expected {stored_key(se)}")
            result("bool")
        elif kind == "lib_set_remove":
            r = recv()
            se = types.set_elem(r)
            if se is None:
                bad(f"receiver is not a Set: {r}")
            (key,) = arity(1)
            if key != stored_key(se):
                bad(f"key has type {key}, expected {stored_key(se)}")
            result("bool")
        elif kind in ("lib_set_clear",):
            r = recv()
            if types.set_elem(r) is None:
                bad(f"receiver is not a Set: {r}")
            arity(0)
            void()
        elif kind == "lib_set_keys":
            r = recv()
            se = types.set_elem(r)
            if se is None:
                bad(f"receiver is not a Set: {r}")
            arity(0)
            if types.vec_elem(result_typ or "") != stored_key(se):
                bad(f"result must be Vec[{stored_key(se)}], got {result_typ}")
        elif kind == "lib_set_contains":
            r = recv()
            se = types.set_elem(r)
            if se is None:
                bad(f"receiver is not a Set: {r}")
            (key,) = arity(1)
            if key != stored_key(se):
                bad(f"key has type {key}, expected {stored_key(se)}")
            result("bool")
        elif kind in ("lib_mutex_new",):
            remote_receiver()
            (value,) = arity(1)
            if types.mutex_inner(result_typ or "") != value:
                bad(f"result must be Mutex[{value}], got {result_typ}")
        elif kind == "mutex_get":
            r = recv()
            inner = types.mutex_inner(r)
            if inner is None:
                bad(f"receiver is not a Mutex: {r}")
            arity(0)
            result(inner)
        elif kind == "mutex_set":
            r = recv()
            inner = types.mutex_inner(r)
            if inner is None:
                bad(f"receiver is not a Mutex: {r}")
            (value,) = arity(1)
            if value != inner:
                bad(f"value has type {value}, expected {inner}")
            void()
        elif kind == "lib_into_inner":
            r = recv()
            inner = types.mutex_inner(r)
            if inner is None:
                bad(f"receiver is not a Mutex: {r}")
            arity(0)
            result(inner)
        elif kind == "lib_atomic_new":
            remote_receiver()
            (value,) = arity(1)
            want = {"AtomicI64": "i64", "AtomicBool": "bool"}.get(result_typ or "")
            if want is None or value != want:
                bad(f"atomic new needs a matching AtomicI64/AtomicBool, got {result_typ} from {value}")
        elif kind in ("lib_atomic_load", "lib_atomic_store", "lib_atomic_swap", "lib_atomic_cmp",
                      "lib_atomic_add", "lib_atomic_sub", "lib_atomic_min", "lib_atomic_max"):
            r = recv()
            inner = {"AtomicI64": "i64", "AtomicBool": "bool"}.get(r)
            if inner is None:
                bad(f"receiver is not an atomic: {r}")
            op = kind[len("lib_atomic_"):]
            a = rest()
            if op == "load":
                if a:
                    bad(f"load takes no arguments, got {a}")
                result(inner)
            elif op in ("store", "swap"):
                if len(a) != 1 or a[0] != inner:
                    bad(f"{op} takes one {inner}, got {a}")
                if op == "store":
                    void()
                else:
                    result(inner)
            elif op == "cmp":
                if len(a) != 2 or a[0] != inner or a[1] != inner:
                    bad(f"compare_exchange takes two {inner}, got {a}")
                result("bool")
            else:
                if r != "AtomicI64" or len(a) != 1 or a[0] != "i64":
                    bad(f"{op} takes one i64 on AtomicI64, got {r} with {a}")
                result("i64")
        elif kind in ("lib_new", "lib_from_str"):
            remote_receiver()
            a = rest()
            if kind == "lib_new":
                if a:
                    bad(f"lib_new takes no arguments, got {a}")
            else:
                if len(a) != 1 or not text(a[0]):
                    bad(f"from_str takes one text, got {a}")
            if not text(result_typ or ""):
                bad(f"result must be text, got {result_typ}")
        elif kind in ("lib_str_clone", "lib_as_str"):
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            arity(0)
            if not text(result_typ or ""):
                bad(f"result must be text, got {result_typ}")
        elif kind == "lib_as_bytes":
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            arity(0)
            if types.slice_elem(result_typ or "") != "u8":
                bad(f"result must be Slice[u8], got {result_typ}")
        elif kind == "lib_push_str":
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            (part,) = arity(1)
            if not text(part):
                bad(f"argument must be text, got {part}")
            void()
        elif kind in ("lib_push_i64", "lib_push_u64", "lib_push_f64", "lib_push_f32"):
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            want = {"lib_push_i64": "i64", "lib_push_u64": "u64",
                    "lib_push_f64": "f64", "lib_push_f32": "f32"}[kind]
            (value,) = arity(1)
            if value != want:
                bad(f"argument has type {value}, expected {want}")
            void()
        elif kind in ("lib_push_byte", "lib_push_word"):
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            (value,) = arity(1)
            if not integer(value):
                bad(f"argument has type {value}, expected an integer")
            void()
        elif kind == "lib_word_at":
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            (index,) = arity(1)
            if not integer(index):
                bad(f"index has type {index}, expected integer")
            if result_typ not in INT_TYPES:
                bad(f"result has type {result_typ}, expected an integer")
        elif kind in ("lib_str_contains", "lib_str_starts_with", "lib_str_ends_with"):
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            (part,) = arity(1)
            if not text(part):
                bad(f"argument must be text, got {part}")
            result("bool")
        elif kind in ("lib_str_find", "lib_str_find_last"):
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            (part,) = arity(1)
            if not text(part):
                bad(f"argument must be text, got {part}")
            if option_arg(result_typ) not in INT_TYPES:
                bad(f"result must be Option[usize], got {result_typ}")
        elif kind == "lib_cmp":
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            (other,) = arity(1)
            if not text(other):
                bad(f"argument must be text, got {other}")
            if result_typ not in INT_TYPES:
                bad(f"result has type {result_typ}, expected an integer")
        elif kind == "lib_eq":
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            (other,) = arity(1)
            if not text(other):
                bad(f"argument must be text, got {other}")
            result("bool")
        elif kind == "lib_trim":
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            arity(0)
            if not text(result_typ or ""):
                bad(f"result must be text, got {result_typ}")
        elif kind == "lib_cut":
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            lo, hi = arity(2)
            if not integer(lo) or not integer(hi):
                bad(f"bounds must be integers, got ({lo}, {hi})")
            if not text(result_typ or ""):
                bad(f"result must be text, got {result_typ}")
        elif kind == "lib_split":
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            (sep,) = arity(1)
            if not text(sep):
                bad(f"separator must be text, got {sep}")
            if not text(types.vec_elem(result_typ or "") or ""):
                bad(f"result must be Vec of text, got {result_typ}")
        elif kind == "lib_utf8":
            remote_receiver()
            (data,) = arity(1)
            se = seq_elem(data)
            if se != "u8":
                bad(f"argument must be a sequence of u8, got {data}")
            result_enum("Result", 2)
        elif kind == "lib_text_fixed":
            remote_receiver()
            value, digits = arity(2)
            if value not in FLOAT_TYPES | INT_TYPES or not integer(digits):
                bad(f"takes (number, integer), got ({value}, {digits})")
            if not text(result_typ or ""):
                bad(f"result must be text, got {result_typ}")
        elif kind in ("lib_text_i64", "lib_text_u64", "lib_text_f64", "lib_text_f32"):
            remote_receiver()
            want = kind[len("lib_text_"):]
            (value,) = arity(1)
            if value != want:
                bad(f"argument has type {value}, expected {want}")
            if not text(result_typ or ""):
                bad(f"result must be text, got {result_typ}")
        elif kind in ("lib_str_parse_i64", "lib_str_parse_f64"):
            r = recv()
            if not text(r):
                bad(f"receiver is not text: {r}")
            arity(0)
            result_enum("Result", 2)
        elif kind in ("lib_print_str", "lib_println_str", "lib_eprintln"):
            remote_receiver()
            (value,) = arity(1)
            if not text(value):
                bad(f"argument must be text, got {value}")
            void()
        else:
            bad(f"unknown builtin kind {kind!r}")
    except _SignatureError as wrong:
        return str(wrong)
    return None


# Builtins that can destroy elements through their receiver (lowering uses this to pull drop
# functions into the MIR program).
DESTRUCTIVE_KINDS = frozenset({
    "vec_pop", "vec_try_pop", "vec_clear", "vec_resize", "vec_truncate", "vec_swap_remove",
    "slice_fill", "slice_copy_from_slice", "lib_sort_by", "lib_map_clear", "lib_map_keys", "lib_insert",
    "lib_remove", "lib_set_clear", "lib_set_keys", "lib_set_insert", "lib_set_remove",
    "array_of", "array_fill",
})


def _shortest(x: float, single: bool) -> str:
    if x != x or x in (0.0, float("inf"), float("-inf")):
        return format(x, "g")
    if single:
        def near(v, n):
            at = Decimal(v)
            step = Decimal(1).scaleb(at.adjusted() - n + 1)
            return [str(at.quantize(step, rounding=r, context=Context(prec=200))) for r in (ROUND_FLOOR, ROUND_CEILING)]

        n = next(n for n in range(1, 10) if any(round_float(float(s), "f32") == x for s in near(x, n)))
        text = min((s for s in near(x, n) if round_float(float(s), "f32") == x),
                   key=lambda s: (abs(Fraction(s) - Fraction(x)), Decimal(s).as_tuple().digits[-1] % 2))
    else:
        text = repr(x)
    sign, digits, exponent = Decimal(text).normalize().as_tuple()
    top, digits = exponent + len(digits) - 1, "".join(map(str, digits))
    if top < -4 or top >= max(len(digits), 6 if single else 15):
        digits = digits[0] + "." * (len(digits) > 1) + digits[1:] + f"e{top:+03}"
    elif exponent >= 0:
        digits += "0" * exponent
    else:
        digits = digits.rjust(1 - exponent, "0")
        digits = digits[:exponent] + "." + digits[exponent:]
    return "-" * sign + digits


def number_text(x, typ: str) -> bytes:
    if typ in FLOAT_TYPES:
        return _shortest(float(x), typ == "f32").encode()
    return str(int(x)).encode()


def _wrap_i64(value: int) -> int:
    return ((int(value) + (1 << 63)) % (1 << 64)) - (1 << 63)


def _sort_four(v, less):
    c1, c2 = less(v[1], v[0]), less(v[3], v[2])
    a, b = (v[1], v[0]) if c1 else (v[0], v[1])
    c, d = (v[3], v[2]) if c2 else (v[2], v[3])
    c3, c4 = less(c, a), less(d, b)
    left = a if c3 else c if c4 else b
    right = d if c4 else b if c3 else c
    if less(right, left):
        left, right = right, left
    return [c if c3 else a, left, right, b if c4 else d]


def _sort_merge(v, less):
    n, half = len(v), len(v) // 2
    out, left, right, last_left, last_right = [None] * n, 0, half, half - 1, n - 1
    for i in range(half):
        if less(v[right], v[left]):
            out[i], right = v[right], right + 1
        else:
            out[i], left = v[left], left + 1
        if less(v[last_right], v[last_left]):
            out[n - 1 - i], last_left = v[last_left], last_left - 1
        else:
            out[n - 1 - i], last_right = v[last_right], last_right - 1
    if n % 2:
        if left <= last_left:
            out[half], left = v[left], left + 1
        else:
            out[half], right = v[right], right + 1
    return out if (left, right) == (last_left + 1, last_right + 1) else None


def _sort_insertion(a, start, less):
    for i in range(start, len(a)):
        x = a[i]
        while i > 0 and less(x, a[i - 1]):
            a[i] = a[i - 1]
            i -= 1
        a[i] = x
    return a


def _sort_few(a, less):
    n = len(a)
    if n < 2:
        return a
    halves = []
    for part in (a[:n // 2], a[n // 2:]):
        size = 8 if n >= 16 else 4 if n >= 8 else 1
        first = _sort_merge(_sort_four(part[:4], less) + _sort_four(part[4:8], less), less) \
            if size == 8 else _sort_four(part[:4], less) if size == 4 else part[:1]
        if first is None:
            return _sort_insertion(a, 1, less)
        halves += _sort_insertion(first + part[size:], size, less)
    return _sort_merge(halves, less) or _sort_insertion(halves, 1, less)


def introsort(a, less):
    """The comparisons and swaps of the native sort, so comparator side effects agree."""
    def swap(i, j):
        a[i], a[j] = a[j], a[i]

    def sift(p, root, n):
        while (child := 2 * root + 1) < n:
            if child + 1 < n and less(a[p + child], a[p + child + 1]):
                child += 1
            if not less(a[p + root], a[p + child]):
                return
            swap(p + root, p + child)
            root = child

    def run(p, n, depth, pred):
        while n > 32:
            if not depth:
                for i in range(n + n // 2 - 1, 0, -1):
                    if i >= n:
                        sift(p, i - n, n)
                    else:
                        swap(p, p + i)
                        sift(p, 0, i)
                return
            depth -= 1
            i, j, k = p + n // 4, p + n // 2, p + n // 4 + n // 2
            ij, ik, jk = less(a[i], a[j]), less(a[i], a[k]), less(a[j], a[k])
            swap(p, i if ij != ik else k if ij != jk else j)
            pivot = a[p]
            same = pred is not None and not less(a[pred], pivot)
            m = p
            for r in range(p + 1, p + n):
                left = not less(pivot, a[r]) if same else less(a[r], pivot)
                swap(r, m + 1)
                m += left
            swap(p, m)
            if not same:
                run(p, m - p, depth, pred)
            p, n, pred = m + 1, n - (m - p) - 1, m
        a[p:p + n] = _sort_few(a[p:p + n], less)

    run(0, len(a), 64, None)


def default_value(typ: str, types: TypeTable):
    """The value a missing map slot starts from: `0`, `0.0`, `""` or an empty list."""
    if typ == "String":
        return TextValue()
    if (elem := types.vec_elem(typ)) is not None:
        return VecValue(elem)
    if typ in FLOAT_TYPES:
        return 0.0
    if typ == "bool":
        return False
    return 0


def _raw_text(value) -> bytes:
    if isinstance(value, TextValue):
        return bytes(value.data)
    raise MirValueError("value is not text")


def _text(value) -> TextValue:
    if isinstance(value, TextValue):
        return value
    raise MirValueError("value is not text")


def _enum(types: TypeTable, typ: str, variant: str, fields=()):
    try:
        index = types.variant_index(typ, variant)
    except KeyError as wrong:
        raise MirValueError(f"enum {typ} has no variant {variant}") from wrong
    return EnumValue(typ, index, tuple(fields))


def _type_tuple(types: TypeTable, typ: str):
    return type_parts(types, typ)


def _cmp_values(a, b, typ: str, types: TypeTable):
    if isinstance(a, TextValue) and isinstance(b, TextValue):
        a, b = bytes(a.data), bytes(b.data)
    if isinstance(a, float) or isinstance(b, float):
        if a != a:
            return 0 if b != b else 1
        if b != b:
            return -1
    if a < b:
        return -1
    if a > b:
        return 1
    return 0


def _key_normal(value, typ: str, types: TypeTable):
    return norm_key(value)


def execute(kind: str, args: list, arg_types: tuple[str, ...], result_typ: str | None,
            meta: dict, has_receiver: bool, types: TypeTable, destroy, write, clone, invoke=None):
    """Execute one `Builtin`; `destroy(value, typ)` and `clone(value, typ)` are supplied by MIR."""
    recv = args[0] if has_receiver else None
    rest = args[1:] if has_receiver else args
    rtypes = arg_types[1:] if has_receiver else arg_types
    rtype = arg_types[0] if has_receiver and arg_types else None

    def targs(n: int):
        if len(rest) != n:
            raise MirValueError(f"{kind} expects {n} arguments, got {len(rest)}")
        return rest

    if kind == "__len":
        targs(0)
        return sequence_len(recv, rtype, types)
    if kind == "__getitem":
        (index,) = targs(1)
        return sequence_item(recv, rtype, index, types)
    if kind == "__const_seq":
        ck, parts = type_parts(types, result_typ)
        if ck == "vec":
            elem = parts[0]
            return VecValue(elem, [copy_value(v, elem, types) for v in rest])
        if ck == "slice":
            elem = parts[0]
            items = [copy_value(v, elem, types) for v in rest]
            return SliceValue(items, 0, len(items), elem)
        if ck == "array":
            elem, count = parts
            if len(rest) != count:
                raise MirValueError("__const_seq array arity")
            return ArrayValue(elem, [copy_value(v, elem, types) for v in rest])
        raise MirValueError("__const_seq container")
    if kind == "map_slot":
        (index,) = targs(1)
        if not isinstance(recv, MapValue):
            raise MirValueError("map_slot receiver")
        pair = recv.get_pair(index)
        if pair is not None:
            return pair[1]
        value_typ = (types.map_parts(rtype) or (recv.key_typ, recv.value_typ))[1]
        recv.put_pair(index, default_value(value_typ, types))
        return recv.get_pair(index)[1]
    if kind == "__setitem":
        index, value = targs(2)
        updated = sequence_set(recv, rtype, index, value, types)
        return None if result_typ is None else updated
    if kind == "__iter_item":
        (index,) = targs(1)
        _k, _parts = _type_tuple(types, rtype)
        if isinstance(recv, MapValue):
            values = list(recv.items.values())
            if index < 0 or index >= len(values):
                raise MirValueError(f"index {index} out of bounds for length {len(values)}")
            return values[index][0]
        if isinstance(recv, SetValue):
            values = list(recv.items.values())
            if index < 0 or index >= len(values):
                raise MirValueError(f"index {index} out of bounds for length {len(values)}")
            return values[index]
        elem = types.list_elem(rtype)
        item = sequence_item(recv, rtype, index, types)
        return copy_value(item, elem, types) if elem is not None else item
    if kind == "__clone":
        targs(0)
        return clone_value(recv, rtype, types)

    if kind == "lib_box":
        (value,) = targs(1)
        elem = types.vec_elem(result_typ) or "?"
        return VecValue(elem, [value], 1)
    if kind == "__box_share":
        (value,) = targs(1)
        elem = types.vec_elem(result_typ) or "?"
        return VecValue(elem, [value], 1)

    # ---- vectors ----
    if kind == "vec_new":
        elem = types.vec_elem(result_typ)
        cap = int(rest[0]) if meta.get("has_capacity") and rest else 0
        if len(rest) > (1 if meta.get("has_capacity") else 0):
            raise MirValueError("vec_new arity")
        return VecValue(elem, (), max(0, cap))
    if kind == "vec_push":
        (value,) = targs(1)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_push receiver")
        elem = types.vec_elem(rtype) or recv.elem_typ
        recv.push(copy_value(value, elem, types))
        return None
    if kind == "vec_pop":
        targs(0)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_pop receiver")
        return recv.pop()
    if kind == "vec_try_pop":
        targs(0)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_try_pop receiver")
        if recv.data:
            value = recv.pop()
            return _enum(types, result_typ, "Some", (value,))
        return _enum(types, result_typ, "None")
    if kind == "vec_clear":
        targs(0)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_clear receiver")
        elem = types.vec_elem(rtype) or recv.elem_typ
        for value in reversed(recv.data):
            destroy(value, elem)
        recv.clear()
        return None
    if kind == "vec_reserve":
        (cap,) = targs(1)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_reserve receiver")
        recv.cap = max(recv.cap, int(cap))
        return None
    if kind == "vec_capacity":
        targs(0)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_capacity receiver")
        return recv.cap
    if kind == "vec_resize":
        new_len, value = targs(2)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_resize receiver")
        elem = types.vec_elem(rtype) or recv.elem_typ
        new_len = int(new_len)
        cur = len(recv.data)
        if new_len < cur:
            for old in reversed(recv.data[new_len:]):
                destroy(old, elem)
            del recv.data[new_len:]
        elif new_len > cur:
            recv.ensure_cap(new_len)
            recv.data.extend(clone(value, elem) for _ in range(cur, new_len))
        destroy(value, elem)
        return None
    if kind == "vec_truncate":
        (n,) = targs(1)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_truncate receiver")
        elem = types.vec_elem(rtype) or recv.elem_typ
        n = max(0, int(n))
        if n < len(recv.data):
            for old in reversed(recv.data[n:]):
                destroy(old, elem)
            del recv.data[n:]
        return None
    if kind == "vec_swap":
        i, j = targs(2)
        if not isinstance(recv, (VecValue, ArrayValue)):
            raise MirValueError("vec_swap receiver")
        n = len(recv.data)
        if not (0 <= i < n and 0 <= j < n):
            raise MirValueError(f"swap({i}, {j}) is out of bounds for length {n}")
        recv.data[i], recv.data[j] = recv.data[j], recv.data[i]
        return None
    if kind == "vec_swap_remove":
        (i,) = targs(1)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_swap_remove receiver")
        n = len(recv.data)
        if not (0 <= i < n):
            raise MirValueError("index out of bounds")
        removed = recv.data[i]
        if i != n - 1:
            recv.data[i] = recv.data.pop()
        else:
            recv.data.pop()
        return removed
    if kind == "vec_reverse":
        targs(0)
        if not isinstance(recv, (VecValue, ArrayValue)):
            raise MirValueError("vec_reverse receiver")
        recv.data.reverse()
        return None
    if kind == "vec_sort":
        targs(0)
        if not isinstance(recv, (VecValue, ArrayValue)):
            raise MirValueError("vec_sort receiver")
        elem = types.vec_elem(rtype) or recv.elem_typ
        if elem in INT_TYPES or elem in FLOAT_TYPES:
            def key(x):
                if isinstance(x, float) and x != x:
                    return (1, 0.0, 0.0)
                z = float(x)
                return (0, z, math.copysign(1.0, z) if z == 0 else 0.0)
            recv.data.sort(key=key)
        else:
            from functools import cmp_to_key
            recv.data.sort(key=cmp_to_key(lambda a, b: _cmp_values(a, b, elem, types)))
        return None
    if kind == "vec_extend_from_slice":
        (src,) = targs(1)
        if not isinstance(recv, VecValue):
            raise MirValueError("vec_extend_from_slice receiver")
        src_type = rtypes[0]
        elem = types.vec_elem(rtype) or recv.elem_typ
        n = sequence_len(src, src_type, types)
        items = [copy_value(sequence_item(src, src_type, i, types), elem, types) for i in range(n)]
        for item in items:
            recv.push(clone(item, elem))
        return None
    if kind in ("vec_clone", "deep_clone"):
        targs(0)
        return clone(recv, rtype if kind == "vec_clone" else (result_typ or rtype))

    if kind == "lib_sort_by":
        if invoke is None:
            raise MirValueError("sort_by needs a callback")
        seq = recv
        seq_type = rtype
        n = sequence_len(seq, seq_type, types)
        elem = types.list_elem(seq_type) or types.vec_elem(seq_type)
        items = [sequence_item(seq, seq_type, i, types) for i in range(n)]
        natural = meta.get("natural")
        if natural:
            down = natural == "down"
            if elem in INT_TYPES or elem in FLOAT_TYPES:
                def key(x):
                    if isinstance(x, float) and x != x:
                        return (1, 0.0, 0.0)
                    z = float(x)
                    return (0, z, math.copysign(1.0, z) if z == 0 else 0.0)
                items.sort(key=key, reverse=down)
            else:
                from functools import cmp_to_key
                items.sort(key=cmp_to_key(lambda a, b: _cmp_values(a, b, elem, types)), reverse=down)
        else:
            closure_name = meta.get("closure")
            capture = list(rest)

            def less(a, b):
                result = invoke(closure_name, [copy_value(a, elem, types),
                                               copy_value(b, elem, types), *capture])
                return int(result) < 0

            introsort(items, less)
        for i, item in enumerate(items):
            sequence_set(seq, seq_type, i, item, types)
        return None

    # ---- arrays and slices ----
    if kind == "array_of":
        elem, count = types.array_parts(result_typ)
        if len(rest) != count:
            raise MirValueError("array literal arity")
        return ArrayValue(elem, [copy_value(v, elem, types) for v in rest])
    if kind == "array_fill":
        if len(rest) not in (1, 2):
            raise MirValueError("array_fill arity")
        value = rest[0]
        elem, count = types.array_parts(result_typ)
        first = copy_value(value, elem, types)
        return ArrayValue(elem, [first] + [clone(value, elem) for _ in range(count - 1)])
    if kind == "slice_view":
        full = bool(meta.get("full"))
        if full:
            if rest:
                raise MirValueError("slice_view full arity")
            length = sequence_len(recv, rtype, types)
            start = 0
        else:
            lo, hi = rest
            length = sequence_len(recv, rtype, types)
            start = int(lo)
            hi_i = int(hi)
            if start < 0 or hi_i < start or hi_i > length:
                raise MirValueError(f"slice bounds [{start}, {hi_i}) out of range for length {length}")
            length = hi_i - start
        if isinstance(recv, SliceValue):
            backing, base = recv.backing, recv.start + start
        else:
            backing, base = recv, start
        elem = meta.get("elem") or types.slice_elem(result_typ) or types.list_elem(rtype) or "u8"
        return SliceValue(backing, base, length, elem)
    if kind in ("slice_first", "slice_last"):
        targs(0)
        n = sequence_len(recv, rtype, types)
        if n == 0:
            return _enum(types, result_typ, "None")
        elem = types.slice_elem(rtype) or types.list_elem(rtype)
        item = sequence_item(recv, rtype, 0 if kind == "slice_first" else n - 1, types)
        return _enum(types, result_typ, "Some", (clone(item, elem),))
    if kind == "slice_fill":
        (value,) = targs(1)
        elem = types.slice_elem(rtype) or rtypes[1]
        n = sequence_len(recv, rtype, types)
        for i in range(n):
            sequence_set(recv, rtype, i, copy_value(value, elem, types), types)
        return None
    if kind == "slice_swap":
        i, j = targs(2)
        n = sequence_len(recv, rtype, types)
        if not (0 <= i < n and 0 <= j < n):
            raise MirValueError(f"swap({i}, {j}) is out of bounds for length {n}")
        elem = types.slice_elem(rtype) or types.list_elem(rtype)
        a = copy_value(sequence_item(recv, rtype, i, types), elem, types)
        b = copy_value(sequence_item(recv, rtype, j, types), elem, types)
        sequence_set(recv, rtype, i, b, types)
        sequence_set(recv, rtype, j, a, types)
        return None
    if kind == "slice_copy_from_slice":
        (src,) = targs(1)
        src_type = rtypes[0]
        n_dst = sequence_len(recv, rtype, types)
        n_src = sequence_len(src, src_type, types)
        if n_dst != n_src:
            raise MirValueError(f"Slice.copy_from_slice length mismatch: dst={n_dst}, src={n_src}")
        elem = types.slice_elem(rtype) or types.list_elem(rtype)
        snap = [copy_value(sequence_item(src, src_type, i, types), elem, types) for i in range(n_src)]
        for i, item in enumerate(snap):
            sequence_set(recv, rtype, i, item, types)
        return None

    # ---- maps and sets ----
    if kind == "lib_map_new":
        kt, vt = types.map_parts(result_typ)
        cap = int(rest[0]) if rest else 0
        return MapValue(kt, vt)
    if kind == "lib_map_clear":
        targs(0)
        if not isinstance(recv, MapValue):
            raise MirValueError("map_clear receiver")
        kt, vt = types.map_parts(rtype) or (recv.key_typ, recv.value_typ)
        for k, v in reversed(list(recv.items.values())):
            destroy(k, kt)
            destroy(v, vt)
        recv.clear()
        return None
    if kind == "lib_insert":
        key, value = targs(2)
        if not isinstance(recv, MapValue):
            raise MirValueError("map insert receiver")
        kt, vt = types.map_parts(rtype) or (recv.key_typ, recv.value_typ)
        old, kept = recv.put_pair(key, copy_value(value, vt, types))
        if old is not None:
            if old[0] is not key:
                destroy(key, kt)
            else:
                destroy(key, kt)
            destroy(old[1], vt)
        return None
    if kind in ("lib_get", "lib_look"):
        (key,) = targs(1)
        if not isinstance(recv, MapValue):
            raise MirValueError("map lookup receiver")
        kt, vt = types.map_parts(rtype) or (recv.key_typ, recv.value_typ)
        pair = recv.get_pair(key)
        if pair is None:
            return _enum(types, result_typ, "None")
        value = pair[1] if kind == "lib_look" else clone(pair[1], vt)
        return _enum(types, result_typ, "Some", (value,))
    if kind == "lib_contains":
        (key,) = targs(1)
        if isinstance(recv, MapValue):
            return recv.get_pair(key) is not None
        if isinstance(recv, SetValue):
            return recv.contains(key)
        raise MirValueError("contains receiver")
    if kind == "lib_remove":
        (key,) = targs(1)
        if not isinstance(recv, MapValue):
            raise MirValueError("map remove receiver")
        pair = recv.remove(key)
        if pair is None:
            return False
        kt, vt = types.map_parts(rtype) or (recv.key_typ, recv.value_typ)
        destroy(pair[0], kt)
        destroy(pair[1], vt)
        return True
    if kind == "lib_map_keys":
        targs(0)
        if not isinstance(recv, MapValue):
            raise MirValueError("map_keys receiver")
        kt, _vt = types.map_parts(rtype) or (recv.key_typ, recv.value_typ)
        keys = [clone(k, kt) for k, _v in recv.items.values()]
        return VecValue(types.list_elem(result_typ) or kt, keys, len(keys))
    if kind == "lib_set_new":
        elem = types.set_elem(result_typ)
        return SetValue(elem)
    if kind == "lib_set_insert":
        (key,) = targs(1)
        if not isinstance(recv, SetValue):
            raise MirValueError("set_insert receiver")
        elem = types.set_elem(rtype) or recv.elem_typ
        new = recv.insert(key)
        if not new:
            destroy(key, elem)
        return new
    if kind == "lib_set_remove":
        (key,) = targs(1)
        if not isinstance(recv, SetValue):
            raise MirValueError("set_remove receiver")
        elem = types.set_elem(rtype) or recv.elem_typ
        pair = recv.items.pop(norm_key(key), None)
        if pair is None:
            return False
        destroy(pair, elem)
        return True
    if kind == "lib_set_clear":
        targs(0)
        if not isinstance(recv, SetValue):
            raise MirValueError("set_clear receiver")
        elem = types.set_elem(rtype) or recv.elem_typ
        for key in reversed(list(recv.items.values())):
            destroy(key, elem)
        recv.clear()
        return None
    if kind == "lib_set_keys":
        targs(0)
        if not isinstance(recv, SetValue):
            raise MirValueError("set_keys receiver")
        elem = types.set_elem(rtype) or recv.elem_typ
        keys = [clone(k, elem) for k in recv.items.values()]
        return VecValue(elem, keys, len(keys))
    if kind == "lib_set_contains":
        (key,) = targs(1)
        if not isinstance(recv, SetValue):
            raise MirValueError("set_contains receiver")
        return recv.contains(key)

    # ---- shared cells: Mutex/Atomic ----
    if kind == "lib_mutex_new":
        if len(rest) != 1 or recv is not None:
            raise MirValueError("Mutex.new arity")
        return MutexValue(rest[0])
    if kind == "mutex_get":
        targs(0)
        if not isinstance(recv, MutexValue):
            raise MirValueError("mutex_get receiver")
        if recv.locked:
            raise MirValueError("this thread holds this Mutex already")
        if recv.value is EMPTY:
            raise MirValueError("mutex value was already taken")
        recv.locked = True
        return recv.value
    if kind == "mutex_set":
        if len(rest) != 1 or not isinstance(recv, MutexValue):
            raise MirValueError("mutex_set receiver or arity")
        if not recv.locked:
            raise MirValueError("mutex was not locked")
        recv.value = rest[0]
        recv.locked = False
        return None
    if kind == "lib_into_inner":
        targs(0)
        if not isinstance(recv, MutexValue):
            raise MirValueError("into_inner receiver")
        if recv.locked:
            raise MirValueError("this thread holds this Mutex already")
        if recv.value is EMPTY:
            raise MirValueError("mutex value was already taken")
        value, recv.value = recv.value, EMPTY
        return value
    if kind == "lib_atomic_new":
        if len(rest) != 1 or recv is not None:
            raise MirValueError("atomic new arity")
        return AtomicValue(rest[0], result_typ or "")
    if kind in ("lib_atomic_load", "lib_atomic_store", "lib_atomic_swap", "lib_atomic_cmp",
                "lib_atomic_add", "lib_atomic_sub", "lib_atomic_min", "lib_atomic_max"):
        if not isinstance(recv, AtomicValue):
            raise MirValueError(f"{kind} receiver")
        op = kind[len("lib_atomic_"):]
        old = recv.value
        if op == "load":
            targs(0)
            return old
        if op == "store":
            (value,) = targs(1)
            recv.value = value
            return None
        if op == "swap":
            (value,) = targs(1)
            recv.value = value
            return old
        if op == "cmp":
            expected, new = targs(2)
            same = old == expected
            if same:
                recv.value = new
            return same
        (value,) = targs(1)
        if op == "add":
            recv.value = _wrap_i64(old + value)
        elif op == "sub":
            recv.value = _wrap_i64(old - value)
        elif op == "min":
            recv.value = min(old, value)
        elif op == "max":
            recv.value = max(old, value)
        return old

    # ---- text ----
    if kind in ("lib_new", "lib_from_str"):
        if kind == "lib_new":
            return TextValue()
        src = rest[0] if rest else b""
        if isinstance(src, TextValue):
            return TextValue(bytes(src.data))
        return TextValue(src)
    if kind in ("lib_str_clone", "lib_as_str"):
        targs(0)
        return TextValue(bytes(_text(recv).data))
    if kind == "lib_as_bytes":
        targs(0)
        raw = bytes(_text(recv).data)
        return SliceValue(bytearray(raw), 0, len(raw), "u8")
    if kind == "lib_push_str":
        (part,) = targs(1)
        if not isinstance(recv, TextValue):
            raise MirValueError("push_str receiver")
        recv.data.extend(_raw_text(part))
        return None
    if kind.startswith("lib_push_") and kind != "lib_push_str" and kind != "lib_push_byte" and kind != "lib_push_word":
        (value,) = targs(1)
        if not isinstance(recv, TextValue):
            raise MirValueError("text push receiver")
        typ = {"lib_push_i64": "i64", "lib_push_u64": "u64", "lib_push_f64": "f64", "lib_push_f32": "f32"}[kind]
        recv.data.extend(number_text(value, typ))
        return None
    if kind == "lib_push_byte":
        (value,) = targs(1)
        recv.data.append(int(value) & 0xFF)
        return None
    if kind == "lib_push_word":
        (value,) = targs(1)
        recv.data.extend((int(value) & ((1 << 64) - 1)).to_bytes(8, "little"))
        return None
    if kind == "lib_word_at":
        (index,) = targs(1)
        raw = _raw_text(recv)
        start = int(index)
        return int.from_bytes(raw[start:start + 8], "little", signed=True)
    if kind == "lib_str_contains":
        (part,) = targs(1)
        return _raw_text(part) in _raw_text(recv)
    if kind == "lib_str_starts_with":
        (part,) = targs(1)
        return _raw_text(recv).startswith(_raw_text(part))
    if kind == "lib_str_ends_with":
        (part,) = targs(1)
        return _raw_text(recv).endswith(_raw_text(part))
    if kind in ("lib_str_find", "lib_str_find_last"):
        (part,) = targs(1)
        raw, wanted = _raw_text(recv), _raw_text(part)
        idx = raw.find(wanted) if kind == "lib_str_find" else raw.rfind(wanted)
        if idx < 0:
            return _enum(types, result_typ, "None")
        return _enum(types, result_typ, "Some", (idx,))
    if kind == "lib_len":
        targs(0)
        return sequence_len(recv, rtype, types)
    if kind == "lib_cmp":
        (other,) = targs(1)
        a, b = _raw_text(recv), _raw_text(other)
        return (a > b) - (a < b)
    if kind == "lib_eq":
        (other,) = targs(1)
        return _raw_text(recv) == _raw_text(other)
    if kind == "lib_trim":
        targs(0)
        return TextValue(_raw_text(recv).strip())
    if kind == "lib_cut":
        lo, hi = targs(2)
        raw = _raw_text(recv)
        lo_i, hi_i = int(lo), int(hi)
        if not (0 <= lo_i <= hi_i <= len(raw)):
            raise MirValueError(f"slice {lo_i}..{hi_i} is outside a text of {len(raw)} bytes")
        if any(0 < i < len(raw) and raw[i] & 0xC0 == 0x80 for i in (lo_i, hi_i)):
            raise MirValueError("slice cuts a character in two")
        return TextValue(raw[lo_i:hi_i])
    if kind == "lib_split":
        (sep,) = targs(1)
        raw, by = _raw_text(recv), _raw_text(sep)
        if not by:
            raise MirValueError("split() needs a separator that is not empty")
        parts = raw.split(by)
        elem = types.list_elem(result_typ) or "String"
        return VecValue(elem, [TextValue(part) for part in parts], len(parts))
    if kind == "lib_utf8":
        (data,) = targs(1)
        if isinstance(data, SliceValue):
            raw = bytes(data.items())
        elif isinstance(data, VecValue):
            raw = bytes(int(x) & 0xFF for x in data.data)
        elif isinstance(data, TextValue):
            raw = _raw_text(data)
        else:
            raw = bytes(data)
        try:
            raw.decode("utf-8")
        except UnicodeDecodeError:
            return _enum(types, result_typ, "Err", (1,))
        return _enum(types, result_typ, "Ok", (TextValue(raw),))
    if kind == "lib_text_fixed":
        value, digits = targs(2)
        return TextValue(f"{float(value):.{int(digits)}f}")
    if kind in ("lib_text_i64", "lib_text_u64", "lib_text_f64", "lib_text_f32"):
        (value,) = targs(1)
        return TextValue(number_text(value, kind[9:]))
    if kind in ("lib_str_parse_i64", "lib_str_parse_f64"):
        targs(0)
        raw = _raw_text(recv)
        try:
            if kind.endswith("i64"):
                text = raw.decode("ascii")
                if not text or text != text.strip() or any(ch.isspace() for ch in text):
                    raise ValueError
                body = text[1:] if text[0] in "+-" else text
                if not body or not body.isdigit():
                    raise ValueError
                value = int(text, 10)
                if value < -(1 << 63) or value > (1 << 63) - 1:
                    raise ValueError
            else:
                if not re.fullmatch(rb"[+-]?(?:(?:[0-9]+\.?[0-9]*|\.[0-9]+)(?:e[+-]?[0-9]+)?|inf|infinity|nan)", raw, re.I):
                    raise ValueError
                value = float(raw.decode("ascii"))
            return _enum(types, result_typ, "Ok", (value,))
        except ValueError:
            return _enum(types, result_typ, "Err", (1,))

    # ---- io ----
    if kind in ("lib_print_str", "lib_println_str", "lib_eprintln"):
        (value,) = targs(1)
        text = _raw_text(value).decode("utf-8", "replace")
        if kind == "lib_println_str":
            write(text, True, False)
        elif kind == "lib_eprintln":
            write(text, True, True)
        else:
            write(text, False, False)
        return None
    raise MirValueError(f"unsupported builtin {kind!r}")
