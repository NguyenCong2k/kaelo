"""Runs a checked program without building it, and checks every contract."""
from __future__ import annotations

import contextlib
import functools
import math
import operator
import os
import random
import sys
from typing import Any

from core.tree import BlockExpr, LockStmt, UnsafeStmt
from core.tree import (
    AssignStmt, Binary, BoolOp, BreakStmt, Call, Cast, Compare, CompoundAssignStmt, ContinueStmt, DeferStmt, EnumInit, ExprStmt, Field,
    ForStmt, IfExpr, IfStmt, Implies, Index, InOutArg, LetStmt, Lit, Match, MethodCall, OldExpr, ParallelForStmt, ParallelScopeStmt,
    Quantifier, RangeExpr, ReturnStmt, StructLit, TupleIndex, TupleLetStmt, TupleLit, Unary, Var, WhileStmt, render,
)
from core.diagnostics import KaeloDiagnosticError, Diagnostic, ErrorCode
from syntax.display import readable
from sema import TypedFunction, TypedProgram, int_bits, int_range, is_unsigned, wrap_int
from sema.names.prelude import of_library
from sema.owners.places import is_place
from core.layout import FLOAT_TYPES, INT_TYPES, type_size_align as _type_size_align
from core.types import args_of, is_a, list_elem, is_fn_ptr_type, is_owned_type, is_ptr, is_shared, slice_elem, split_tuple_types, vec_elem
_ARENA_TYPE = "Arena"
BEFORE = "before"  # among the variables of a function: what its parameters held when it began, for `old(...)` in `ensure`


class SliceView:
    """Borrowed view over a Python backing list (aliases storage, no copy)."""
    __slots__ = ("backing", "start", "length", "elem")

    def __init__(self, backing, start, length, elem=None):
        self.backing = backing
        self.start = start
        self.length = length
        self.elem = elem

    def __len__(self):
        return self.length

    def _check(self, idx):
        if isinstance(idx, bool) or not isinstance(idx, int):
            raise IndexError("slice index must be int")
        if idx < 0 or idx >= self.length:
            raise IndexError(idx)

    def __getitem__(self, idx):
        if isinstance(idx, slice):
            return [self.backing[self.start + i] for i in range(*idx.indices(self.length))]
        self._check(idx)
        return self.backing[self.start + idx]

    def __setitem__(self, idx, value):
        self._check(idx)
        self.backing[self.start + idx] = value

    def __iter__(self):
        for i in range(self.length):
            yield self.backing[self.start + i]


class _KaeloVec:
    __slots__ = ("elem", "data", "cap")

    def __init__(self, elem, cap=0):
        self.elem = elem
        self.data = []
        self.cap = cap

    def ensure_cap(self, need):
        if need <= self.cap:
            return
        newcap = self.cap * 2 if self.cap > 0 else 4
        while newcap < need:
            newcap *= 2
        self.cap = newcap

    def push(self, value):
        self.ensure_cap(len(self.data) + 1)
        self.data.append(value)

    def pop(self):
        if not self.data:
            raise IndexError("pop from empty list")
        return self.data.pop()

    def clear(self):
        self.data.clear()


class _KaeloArena:
    __slots__ = ("cap", "used", "blocks")

    def __init__(self, cap=4096):
        self.cap = cap
        self.used = 0
        self.blocks = []

    def mark(self):
        return self.used

    def rewind(self, mark):
        if mark < 0 or mark > self.used:
            raise ValueError("arena rewind mark out of range")
        self.used = mark

    def reset(self):
        self.used = 0

    def alloc(self, elem, count, typed):
        size, align = _type_size_align(elem, typed.structs)
        aligned = ((self.used + align - 1) // align) * align
        total = count * size
        end = aligned + total
        if end > self.cap:
            raise ValueError("arena overflow")
        self.used = end
        data = [self._zero(elem, typed) for _ in range(count)]
        return SliceView(data, 0, count, elem)

    @staticmethod
    def _zero(elem, typed):
        if elem in ("f32", "f64"):
            return 0.0
        if elem == "bool":
            return False
        if elem in typed.structs:
            return [_KaeloArena._zero(t, typed) for _n, t in typed.structs[elem]]
        return 0

    def capacity(self):
        return self.cap

    def used_bytes(self):
        return self.used


from interp.crew import Crew
from interp.library import FLOATS, Resource, Table, Text, bits, _c_sqrt, _c_whole, _r32, evaluate as evaluate_library, raw


class EnumValue:
    __slots__ = ("enum", "variant", "fields")

    def __init__(self, enum: str, variant: str, fields: list):
        self.enum = enum
        self.variant = variant
        self.fields = fields

    def to_json(self):
        return {"enum": self.enum, "variant": self.variant, "fields": list(self.fields)}

    def __repr__(self):
        return f"{self.enum}::{self.variant}({', '.join(fmt(v) for v in self.fields)})"


class _Leaves(Exception):
    """A statement that goes elsewhere. What was deferred runs then, and variables end; when the program stops, nothing runs any more."""


class _ReturnSignal(_Leaves):
    def __init__(self, value):
        self.value = value


class _BreakSignal(_Leaves):
    def __init__(self, label: str | None = None):
        self.label = label


class _ContinueSignal(_Leaves):
    def __init__(self, label: str | None = None):
        self.label = label


class KaeloRuntimeError(KaeloDiagnosticError):
    pass


class ContractViolation(KaeloDiagnosticError):
    def __init__(self, diagnostic: Diagnostic, kind: str, text: str, why: str):
        super().__init__(diagnostic)
        self.kind, self.text, self.why = kind, text, why  # "require" or "ensure", what it says, and the values in it


def fmt(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, float):
        if math.isnan(value):
            return "nan"
        if math.isinf(value):
            return "inf" if value > 0 else "-inf"
        return repr(value)
    if isinstance(value, list):
        return "[" + ", ".join(fmt(v) for v in value) + "]"
    return repr(value)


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
        raise ZeroDivisionError
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def _trunc_rem(a: int, b: int) -> int:
    q = _trunc_div(a, b)
    return a - q * b


BIN_FUNCS = {"+": operator.add, "-": operator.sub, "*": operator.mul}
CMP_FUNCS = {"==": operator.eq, "!=": operator.ne, "<": operator.lt,
             "<=": operator.le, ">": operator.gt, ">=": operator.ge}


class Ending(list):
    """A struct with a `drop`: it is moved and never copied."""
    __slots__ = ("by",)


GIVEN = object()  # what a variable holds after its value was given away


class Interpreter:
    """Runs a checked program and checks every contract on the way."""
    GIVEN = GIVEN

    def __init__(self, typed: TypedProgram, verbose: bool = False):
        self.typed = typed
        self.verbose = verbose
        # Logical Kaelo buffers, excluding Python objects and contract snapshots.
        self.alloc_count = self.free_count = self.live_bytes = 0
        self.crew = Crew()
        self._buffers = {}
        self._owning: dict[str, bool] = {}
        self.printed: list[str] = []
        self.extern_hooks: dict[str, Any] = {}
        self.random = random.SystemRandom()
        self.slept = None  # in a test: the seconds that sleep() has put the clock forward, and nobody waits

    def write(self, text: str, line: bool):
        """What the program prints; it is shown at once by `kaelo run`."""
        self.printed.append(text + "\n" * line)
        if self.verbose:
            sys.stdout.write(self.printed[-1])

    def reach_out(self, what: str):
        """The program is about to read or write a file, read a line, wait or exit. Who only tries a function stops it here."""

    def _resize(self, value, node):
        if isinstance(value, _KaeloArena):
            sizes = (1,)
        elif isinstance(value, _KaeloVec):
            sizes = (_type_size_align(value.elem, self.typed.structs)[0],)
        else:
            sizes = tuple(_type_size_align(t, self.typed.structs)[0] for t in value.field_types)
        if any(value.cap * size > (1 << 64) - 17 for size in sizes):
            raise self._runtime_error("allocation size overflow", node)
        total = value.cap * sum(sizes)
        previous = self._buffers.get(value, (0, 0))[0]
        if total != previous:
            if not previous:
                self.alloc_count += len(sizes)
            self.live_bytes += total - previous
            self._buffers[value] = (total, len(sizes))
        return value

    # Who owns a value is decided in `sema/owners/ownership.py`: a use in `tf.given_away` empties its variable, and what is
    # still in a variable when its block ends is freed there. Compiled code does the same.
    def _owns(self, typ) -> bool:
        if typ not in self._owning:
            self._owning[typ] = bool(typ) and is_owned_type(typ, self.typed.owning_structs)
        return self._owning[typ]

    def _is_temporary(self, e, tf) -> bool:
        """Does the value of `e` belong to nobody yet?"""
        if isinstance(e, InOutArg) or not self._owns(tf.expr_types.get(e.node_id)):
            return False
        return not is_place(e) or e.node_id in tf.given_away or tf.builtin_calls.get(e.node_id, {}).get("kind") == "lib_copy"

    def _end(self, env, decl, typ):
        """The variable is gone, and what it still holds is freed."""
        value = env.pop(decl, GIVEN)
        if value is not GIVEN and self._owns(typ):
            self.destroy(value)

    def _struct(self, typ, fields):
        if typ in self.typed.ends:
            fields = Ending(fields)
            fields.by = self.typed.ends[typ]
        return fields

    def destroy(self, x):
        """The end of a value: its own `drop`, then its parts, the last one first. A chain may have a million parts, so nothing here
        calls itself."""
        rest = [x]
        while rest:
            x = rest.pop()
            while isinstance(x, Ending) and x[-1] is not GIVEN:
                x[-1] = GIVEN  # before the call: what puts another value here in it does not end this one again
                self.call_function(x.by, [x], [True])
            if isinstance(x, (tuple, list)):
                rest += x
            elif isinstance(x, EnumValue):
                rest += x.fields
            elif isinstance(x, Resource):
                x.free()
            elif isinstance(x, _KaeloVec) and x.data:
                rest += (x, *x.data)  # once more when the parts are gone
                x.data.clear()
            elif isinstance(x, (_KaeloVec, _KaeloArena)):
                size, count = self._buffers.pop(x, (0, 0))
                self.free_count += count
                self.live_bytes -= size

    def duplicate(self, x, node):
        if isinstance(x, Text):
            return Text(self, bytes(x.data))
        if isinstance(x, Table):
            cp = Table(self, x.cap)
            for k, v in x.items.values():
                cp.insert(self.duplicate(k, node), self.duplicate(v, node))
            return cp
        if isinstance(x, _KaeloVec):
            cp = _KaeloVec(x.elem, len(x.data))
            cp.data = [self.duplicate(v, node) for v in x.data]
            return self._resize(cp, node)
        if isinstance(x, EnumValue):
            return EnumValue(x.enum, x.variant, self.duplicate(x.fields, node))
        if isinstance(x, (tuple, list)):
            return type(x)(self.duplicate(v, node) for v in x)
        return x

    def eval_all(self, exprs, tf, env, back=None):
        """Evaluate operands in order; a later one that leaves frees earlier temporaries, and one that changes a variable
        does not change what was read before. `back` receives, by number, how to write to the places passed as `mut`."""
        values, temporary, places = [], [], {}
        with self._held(temporary):
            for e in exprs:
                if isinstance(e, InOutArg):
                    typ = tf.expr_types.get(e.expr.node_id)
                    if back is None or slice_elem(typ) or self._changes_in_place(typ):
                        values.append(self.eval_expr(e.expr, tf, env))
                    else:
                        places[len(values)], back[len(values)] = self._locate(e.expr, tf, env)
                        values.append(None)  # the function gets the variable, not what it was before the others were evaluated
                else:
                    values.append(self._copy_value(self.eval_expr(e, tf, env)))
                if self._is_temporary(e, tf):
                    temporary.append(values[-1])
        for i, read in places.items():
            values[i] = read()
        return values

    @contextlib.contextmanager
    def _held(self, value):
        """A value without an owner yet is freed if what is evaluated meanwhile leaves."""
        try:
            yield
        except _Leaves:
            self.destroy(value)
            raise

    # ---- values ----
    def _runtime_error(self, msg: str, node=None) -> KaeloRuntimeError:
        sp = node.span if node is not None else None
        nid = node.node_id if node is not None else None
        return KaeloRuntimeError(Diagnostic(ErrorCode.E303_RUNTIME_ERROR, msg, span=sp, node_id=nid))

    @staticmethod
    def _is_seq(obj) -> bool:
        return isinstance(obj, (list, SliceView, _KaeloVec))

    @staticmethod
    def _items(obj):
        """The items of a list of any kind, to read or to set."""
        return obj.data if isinstance(obj, _KaeloVec) else obj

    def _seq_len(self, obj) -> int:
        return len(self._items(obj))

    def _seq_get(self, obj, idx, node=None):
        seq = self._items(obj)
        if idx < 0 or idx >= len(seq):
            raise self._runtime_error(f"index {idx if idx < 1 << 63 else idx - (1 << 64)} out of bounds for length {len(seq)}", node)
        return seq[idx]

    def _seq_set(self, obj, idx, value, node=None):
        if isinstance(obj, _KaeloVec):
            seq = obj.data
        else:
            seq = obj
        if idx < 0 or idx >= len(seq):
            raise self._runtime_error(f"index {idx if idx < 1 << 63 else idx - (1 << 64)} out of bounds for length {len(seq)}", node)
        seq[idx] = value

    def _make_slice(self, base, lo: int, hi: int, elem, node=None):
        if isinstance(base, _KaeloVec):
            backing, start, blen = base.data, 0, len(base.data)
        elif isinstance(base, SliceView):
            backing, start, blen = base.backing, base.start, base.length
        elif isinstance(base, list):
            backing, start, blen = base, 0, len(base)
        else:
            raise self._runtime_error("slice base is not a Slice/list", node)
        if lo < 0 or hi < lo or hi > blen:
            raise self._runtime_error(f"slice bounds [{lo}, {hi}) out of range for length {blen}", node)
        return SliceView(backing, start + lo, hi - lo, elem)

    def _eval_split_at(self, call, elem, tf: TypedFunction, env):
        whole, mid = call.args
        base = self.eval_expr(whole.expr if isinstance(whole, InOutArg) else whole, tf, env)
        mid, size = int(self.eval_expr(mid, tf, env)), self._seq_len(base)
        if mid > size:
            raise self._runtime_error(f"split_at mid {mid} out of range for length {size}", call)
        return self._make_slice(base, 0, mid, elem, call), self._make_slice(base, mid, size, elem, call)

    def _coerce(self, value: Any, typ: str, node=None) -> Any:
        if type(value) is int and typ in INT_TYPES:
            return wrap_int(value, typ)
        if value is GIVEN:
            return value
        if typ == "f64" and type(value) is float or typ == "bool" and type(value) is bool:
            return value
        if typ == "Rng" or is_fn_ptr_type(typ):
            return value
        tup = split_tuple_types(typ)
        if tup is not None:
            if not isinstance(value, (tuple, list)) or len(value) != len(tup):
                raise self._runtime_error(f"expected tuple {typ}, got {fmt(value)}", node)
            return tuple(self._coerce(v, et, node) for v, et in zip(value, tup))
        if typ=="Str":
            return value.encode("utf-8") if isinstance(value,str) else value
        if is_ptr(typ):
            return value
        if is_shared(typ) or is_a(typ, "HashSet"):
            return value
        if typ=="String" or is_a(typ, "HashMap"):
            return value
        if typ == _ARENA_TYPE:
            if not isinstance(value, _KaeloArena):
                raise self._runtime_error(f"expected Arena, got {fmt(value)}", node)
            return value
        if is_a(typ, "Array"):
            elem, count = args_of(typ)
            if not isinstance(value, (list, tuple)) or len(value) != int(count):
                raise self._runtime_error(f"expected {typ}, got {fmt(value)}", node)
            return [self._coerce(v, elem, node) for v in value]
        ve = vec_elem(typ)
        if ve is not None:
            if not isinstance(value, _KaeloVec):
                raise self._runtime_error(f"expected {typ}, got {fmt(value)}", node)
            return value
        if typ == "f32":
            if isinstance(value, bool) or not isinstance(value, (int, float)):
                raise self._runtime_error(f"expected f32, got {fmt(value)}", node)
            return _r32(float(value))
        if typ == "f64":
            if isinstance(value, bool) or not isinstance(value, (int, float)):
                raise self._runtime_error(f"expected f64, got {fmt(value)}", node)
            return float(value)
        if typ in INT_TYPES:
            if isinstance(value, bool) or not isinstance(value, int):
                raise self._runtime_error(f"expected {typ}, got {fmt(value)}", node)
            return wrap_int(value, typ)
        if typ == "bool":
            if not isinstance(value, bool):
                raise self._runtime_error(f"expected bool, got {fmt(value)}", node)
            return value
        if typ in self.typed.structs:
            fields = self.typed.structs[typ]
            if isinstance(value, dict):
                value = [value.get(name) for name, _ in fields]
            if not isinstance(value, (list, tuple)) or len(value) != len(fields):
                raise self._runtime_error(f"expected struct {typ} with {len(fields)} fields", node)
            return self._struct(typ, [self._coerce(value[i], ftype, node) for i, (_name, ftype) in enumerate(fields)])
        if typ in self.typed.enums:
            vmap = {vname: payload for vname, payload in self.typed.enums[typ]}
            if isinstance(value, EnumValue):
                variant, raw_fields = value.variant, value.fields
            elif isinstance(value, dict) and "variant" in value:
                variant = value["variant"]
                raw_fields = value.get("fields", [])
            elif isinstance(value, (list, tuple)) and value:
                variant, raw_fields = str(value[0]), list(value[1:])
            else:
                raise self._runtime_error(f"expected enum {typ}, got {fmt(value)}", node)
            if variant not in vmap:
                raise self._runtime_error(f"enum {typ} has no variant '{variant}'", node)
            payload_types = vmap[variant]
            if not isinstance(raw_fields, (list, tuple)) or len(raw_fields) != len(payload_types):
                raise self._runtime_error(
                    f"enum variant {typ}::{variant} expects {len(payload_types)} payload field(s)", node)
            return EnumValue(typ, variant,
                             [self._coerce(raw_fields[i], ptype, node)
                              for i, ptype in enumerate(payload_types)])
        elem = slice_elem(typ)
        if elem is not None:
            if isinstance(value, SliceView):
                return value
            if isinstance(value, tuple):
                value = list(value)
            if not isinstance(value, list):
                raise self._runtime_error(f"expected {typ}, got {fmt(value)}", node)
            for i in range(len(value)):
                value[i] = self._coerce(value[i], elem, node)
            return value
        raise self._runtime_error(f"unsupported type {typ}", node)

    def _changes_in_place(self, typ) -> bool:
        """A value of this type is one list here, which a `mut` parameter shares with its caller."""
        return typ in self.typed.structs or is_a(typ, "Array")

    def _copy_value(self, value: Any) -> Any:
        """The value for another variable: a struct or a list of fixed length (both are lists here) with parts of its own.
        A list that grows, or an arena, moves: it stays the one object that the heap accounts for."""
        if isinstance(value, EnumValue):
            return EnumValue(value.enum, value.variant, [self._copy_value(f) for f in value.fields])
        if isinstance(value, Ending):
            return value
        return type(value)(map(self._copy_value, value)) if isinstance(value, (list, tuple)) else value

    def _copy_for_old(self, value: Any) -> Any:
        """Deep snapshot; it owns nothing, so it is not part of heap accounting."""
        snap = self._copy_for_old
        if isinstance(value, _KaeloVec):
            cp = _KaeloVec(value.elem, value.cap)
            cp.data = [snap(v) for v in value.data]
            return cp
        if isinstance(value, SliceView):
            return [snap(v) for v in value.backing[value.start:value.start + value.length]]
        if isinstance(value, Text):
            return bytes(value.data)
        if isinstance(value, EnumValue):
            return EnumValue(value.enum, value.variant, [snap(f) for f in value.fields])
        if isinstance(value, (list, tuple)):
            return (tuple if isinstance(value, tuple) else list)(snap(v) for v in value)
        return value

    def _int_overflow_error(self, op: str, typ: str, a: int, b: int, node=None) -> KaeloRuntimeError:
        sp = node.span if node is not None else None
        nid = node.node_id if node is not None else None
        return KaeloRuntimeError(Diagnostic(
            ErrorCode.E304_INT_OVERFLOW,
            f"{a} {op} {b} does not fit in {readable(typ)}",
            span=sp, node_id=nid,
            counterexample={"op": op, "type": typ, "left": a, "right": b}))

    # ---- arithmetic / casts ----
    def _cast(self, value: Any, src: str, dst: str, node=None) -> Any:
        if src == dst or is_ptr(dst):
            return value
        if dst == "f32":
            if src in INT_TYPES:
                return _r32(int(value))
            return _r32(float(value))
        if dst == "f64":
            if src in INT_TYPES:
                return float(int(value))
            return float(value)
        if src in ("f32", "f64"):
            x = float(value)
            xw = int_bits(dst)
            if not math.isfinite(x):
                raise self._runtime_error(f"{fmt(x)} does not fit in {readable(dst)}", node)
            if is_unsigned(dst):
                if not (x >= 0.0 and x < float(1 << xw)):
                    raise self._runtime_error(f"{fmt(x)} does not fit in {readable(dst)}", node)
                return wrap_int(int(math.trunc(x)), dst)
            lo = -(1 << (xw - 1))
            hi_excl = 1 << (xw - 1)
            if not (x >= float(lo) and x < float(hi_excl)):
                raise self._runtime_error(f"{fmt(x)} does not fit in {readable(dst)}", node)
            return wrap_int(int(math.trunc(x)), dst)
        # int -> int
        return wrap_int(int(value), dst)

    def _binary_values(self, op: str, a: Any, b: Any, typ: str, node=None) -> Any:
        if typ == "f32":
            a, b = _r32(a), _r32(b)
            if op == "+": return _r32(a + b)
            if op == "-": return _r32(a - b)
            if op == "*": return _r32(a * b)
            if op == "/": return _r32(ieee_div(a, b))
            raise self._runtime_error(f"bad f32 operator {op}", node)
        if typ == "f64":
            a, b = float(a), float(b)
            if op == "+": return a + b
            if op == "-": return a - b
            if op == "*": return a * b
            if op == "/": return ieee_div(a, b)
            raise self._runtime_error(f"bad f64 operator {op}", node)
        a, b = int(a), int(b)
        if op in BIN_FUNCS:
            raw = BIN_FUNCS[op](a, b)
            lo, hi = int_range(typ)
            if not lo <= raw <= hi:
                raise self._int_overflow_error(op, typ, a, b, node)
            return raw
        width = int_bits(typ)
        signed = not is_unsigned(typ)
        if op in ("+%", "-%", "*%"):
            raw = a + b if op == "+%" else (a - b if op == "-%" else a * b)
            return wrap_int(raw, typ)
        if op == "&": return wrap_int(a & b, typ)
        if op == "|": return wrap_int(a | b, typ)
        if op == "^": return wrap_int(a ^ b, typ)
        if op == "~": return wrap_int(~a, typ)
        if op == "/" or op == "%":
            if b == 0:
                raise self._runtime_error("division by zero", node)
            if signed and a == -(1 << (width - 1)) and b == -1:
                raise self._runtime_error("the result does not fit", node)
            if op == "/":
                q = _trunc_div(a, b)
            else:
                q = _trunc_rem(a, b)
            return wrap_int(q, typ)
        if op in ("<<", ">>"):
            if signed and b < 0:
                raise self._runtime_error(f"negative {typ} shift amount {b}", node)
            if b < 0 or b >= width:
                raise self._runtime_error(f"shift amount {b} out of range for {typ}", node)
            if op == "<<":
                return wrap_int(a << b, typ)
            if signed:
                return wrap_int(a >> b, typ)
            return wrap_int((a & ((1 << width) - 1)) >> b, typ)
        raise self._runtime_error(f"bad integer operator {op}", node)

    # ---- builtin containers / slices ----
    def _eval_builtin_call(self, e, tf, env, binfo):
        kind = binfo.get("kind")
        if kind == "vec_new":
            cap = int(self.eval_expr(e.args[0], tf, env)) if binfo.get("has_capacity") else 0
            return self._resize(_KaeloVec(binfo.get("elem"), cap), e)
        if kind == "arena_new":
            cap = int(self.eval_expr(e.args[0], tf, env)) if binfo.get("has_capacity") else 4096
            return self._resize(_KaeloArena(cap), e)
        if kind == "array_of":
            return [self._coerce(v, binfo["elem"], e) for v in self.eval_all(e.args, tf, env)]
        if kind == "array_fill":
            item = self._coerce(self.eval_expr(e.args[0], tf, env), binfo["elem"], e)
            return [item, *(self.duplicate(item, e) for _ in range(1, binfo["len"]))]
        raise self._runtime_error(f"unhandled builtin call '{e.name}'", e)

    def _eval_builtin_method(self, e: MethodCall, tf, env, binfo):
        kind = binfo.get("kind")
        if kind == "slice_view":
            base = self.eval_expr(e.obj, tf, env)
            if binfo.get("full"):
                return self._make_slice(base, 0, self._seq_len(base), binfo.get("elem"), e)
            lo = int(self.eval_expr(e.args[0], tf, env))
            hi = int(self.eval_expr(e.args[1], tf, env))
            return self._make_slice(base, lo, hi, binfo.get("elem"), e)
        recv = self.eval_expr(e.obj, tf, env)
        if kind == "vec_reserve":
            minimum = int(self.eval_expr(e.args[0], tf, env))
            recv.cap = max(recv.cap, minimum)
            self._resize(recv, e)
            return None
        if kind == "vec_push":
            val = self._coerce(self.eval_expr(e.args[0], tf, env), binfo.get("elem"), e)
            old_cap = recv.cap
            recv.push(val)
            if old_cap != recv.cap:
                self._resize(recv, e)
            return None
        if kind == "vec_try_pop":
            t = tf.expr_types[e.node_id]
            return EnumValue(t, "Some", [recv.pop()]) if recv.data else EnumValue(t, "None", [])
        if kind == "vec_truncate":
            n = self.eval_expr(e.args[0], tf, env)
            self.destroy(recv.data[n:])
            del recv.data[n:]
            return None
        if kind == "vec_swap_remove":
            i = self.eval_expr(e.args[0], tf, env)
            if i >= len(recv.data):
                raise self._runtime_error("index out of bounds", e)
            recv.data[i], recv.data[-1] = recv.data[-1], recv.data[i]
            return recv.pop()
        if kind == "vec_sort":
            from interp.library import introsort, sort_numbers
            from sema.facts.natural import NUMBERS
            items = self._items(recv)
            if binfo["elem"] in NUMBERS:
                sort_numbers(items)
            else:
                introsort(items, lambda a, b: a < b)
            return None
        if kind == "vec_pop":
            try:
                return recv.pop()
            except IndexError:
                raise self._runtime_error("pop from an empty list", e)
        if kind == "vec_clear":
            self.destroy(recv.data)
            recv.clear()
            return None
        if kind == "vec_capacity":
            return recv.cap
        if kind in ("vec_clone", "deep_clone"):
            return self.duplicate(recv, e)
        if kind == "vec_resize":
            from interp.library import Text
            elem = binfo.get("elem")
            new_len = int(self.eval_expr(e.args[0], tf, env))
            val = self._coerce(self.eval_expr(e.args[1], tf, env), elem, e)
            cur = len(recv.data)
            if new_len < cur:
                self.destroy(recv.data[new_len:])
                del recv.data[new_len:]
            elif new_len > cur:
                if new_len > recv.cap:
                    recv.cap = new_len
                    self._resize(recv, e)
                recv.data.extend(self.duplicate(val, e) for _ in range(cur, new_len))
            self.destroy(val)
            return None
        if kind == "vec_swap":
            i = int(self.eval_expr(e.args[0], tf, env))
            j = int(self.eval_expr(e.args[1], tf, env))
            items = self._items(recv)
            n = len(items)
            if i < 0 or i >= n or j < 0 or j >= n:
                raise self._runtime_error(f"swap({i}, {j}) is out of bounds for length {n}", e)
            items[i], items[j] = items[j], items[i]
            return None
        if kind == "vec_reverse":
            self._items(recv).reverse()
            return None
        if kind == "vec_extend_from_slice":
            from interp.library import Text
            src = self.eval_expr(e.args[0], tf, env)
            n_src = self._seq_len(src)
            if n_src > 0:
                new_len = len(recv.data) + n_src
                if new_len > recv.cap:
                    recv.cap = max(new_len, recv.cap * 2 if recv.cap else 4)
                    self._resize(recv, e)
                for idx_s in range(n_src):
                    item = self._seq_get(src, idx_s, e)
                    recv.data.append(self.duplicate(item, e))
            return None
        if kind in ("slice_first", "slice_last"):
            from interp.library import Text
            opt_t = binfo["opt_type"]
            n = self._seq_len(recv)
            if n == 0:
                return EnumValue(opt_t, "None", [])
            item = self._seq_get(recv, 0 if kind == "slice_first" else (n - 1), e)
            val = self.duplicate(item, e)
            return EnumValue(opt_t, "Some", [val])
        if kind == "slice_swap":
            i = int(self.eval_expr(e.args[0], tf, env))
            j = int(self.eval_expr(e.args[1], tf, env))
            n = self._seq_len(recv)
            if i < 0 or i >= n or j < 0 or j >= n:
                raise self._runtime_error(f"swap({i}, {j}) is out of bounds for length {n}", e)
            a = self._copy_value(self._seq_get(recv, i, e))
            b = self._copy_value(self._seq_get(recv, j, e))
            self._seq_set(recv, i, b, e)
            self._seq_set(recv, j, a, e)
            return None
        if kind == "slice_fill":
            val = self._coerce(self.eval_expr(e.args[0], tf, env), binfo.get("elem"), e)
            n = self._seq_len(recv)
            for idx_f in range(n):
                self._seq_set(recv, idx_f, self._copy_value(val), e)
            return None
        if kind == "slice_copy_from_slice":
            src = self.eval_expr(e.args[0], tf, env)
            n_dst = self._seq_len(recv)
            n_src = self._seq_len(src)
            if n_dst != n_src:
                raise self._runtime_error(
                    f"Slice.copy_from_slice length mismatch: dst={n_dst}, src={n_src}", e)
            snap = [self._copy_value(self._seq_get(src, idx_c, e)) for idx_c in range(n_src)]
            for idx_c in range(n_dst):
                self._seq_set(recv, idx_c, snap[idx_c], e)
            return None
        if kind == "arena_mark":
            return recv.mark()
        if kind == "arena_rewind":
            mark = int(self.eval_expr(e.args[0], tf, env))
            try:
                recv.rewind(mark)
            except ValueError:
                raise self._runtime_error("this mark lies behind what the Arena uses", e)
            return None
        if kind == "arena_reset":
            recv.reset()
            return None
        if kind == "arena_alloc":
            count = int(self.eval_expr(e.args[0], tf, env))
            try:
                return recv.alloc(binfo.get("elem"), count, self.typed)
            except (ValueError, OverflowError):
                raise self._runtime_error("the Arena is full", e)
        if kind == "arena_used":
            return recv.used_bytes()
        if kind == "arena_capacity":
            return recv.capacity()
        raise self._runtime_error(f"unhandled builtin method '{e.name}'", e)

    # ---- expressions ----
    def eval_expr(self, e, tf: TypedFunction, env: dict[int, Any]) -> Any:
        call = tf.builtin_calls.get(e.node_id)
        if call is not None:
            kind = call.get("kind", "")
            if kind == "constant":
                typ = tf.expr_types[e.node_id]
                if is_a(typ, "Slice"):
                    if "view" not in call:
                        def cell(x):
                            return tuple(map(cell, x)) if isinstance(x, tuple) else x.encode("utf-8") if isinstance(x, str) else x
                        data = list(map(cell, call["value"]))
                        call["view"] = SliceView(data, 0, len(data), args_of(typ)[0])
                    return call["view"]
                if is_ptr(typ) or is_fn_ptr_type(typ):
                    return call["value"] or None
                return call["value"].encode("utf-8") if typ == "Str" else self._coerce(call["value"], typ, e)
            if kind.startswith("lib_"):
                return evaluate_library(self, e, tf, env, call)
        return _EVAL[type(e)](self, e, tf, env)

    def _eval_block_expr(self, e, tf, env):
        stmts = (*e.statements, ReturnStmt(span=e.span, node_id=e.node_id, value=e.tail)) if e.tail is not None else e.statements
        try:
            self.exec_block(stmts, tf, env)
            return None
        except _ReturnSignal as r:
            return r.value

    def _eval_lit(self, e, tf, env):
        if type(e.value) is float and tf.expr_types.get(e.node_id) == "f32":
            return _r32(e.value)
        return e.value

    def _eval_var(self, e, tf, env):
        decl = tf.resolved.get(e.node_id)
        if decl in env:
            value = env[decl]
            if value is GIVEN:
                raise self._runtime_error(f"compiler error: '{e.name}' is read after its value was given away", e)
            if e.node_id in tf.given_away:
                env[decl] = GIVEN
            return value
        ref = tf.fn_ptr_calls.get(e.node_id)
        if ref and ref.get("kind") == "c_ref":
            return ref["symbol"]
        if ref and ref.get("kind") == "fn_ref":
            canonical = ref["canonical"]
            return lambda *cargs, _c=canonical: self.call_function(_c, list(cargs))
        raise self._runtime_error(f"unbound variable '{e.name}'", e)

    def _eval_tuple_lit(self, e, tf, env):
        return tuple(self.eval_all(e.items, tf, env))

    def _eval_tuple_index(self, e, tf, env):
        return self.eval_expr(e.obj, tf, env)[e.index]

    def _eval_old(self, e, tf, env):
        return self.eval_expr(e.expr, tf, {**env, **env[BEFORE]})  # what `forall` counts with is not from before

    def _eval_binary(self, e, tf, env):
        a = self.eval_expr(e.left, tf, env)
        b = self.eval_expr(e.right, tf, env)
        return self._binary_values(e.op, a, b, tf.expr_types.get(e.node_id), e)

    def _eval_compare(self, e, tf, env):
        a = self.eval_expr(e.left, tf, env)
        return bool(CMP_FUNCS[e.op](a, self.eval_expr(e.right, tf, env)))

    def _eval_bool_op(self, e, tf, env):
        left = bool(self.eval_expr(e.left, tf, env))
        if left == (e.op == "or"):
            return left
        return bool(self.eval_expr(e.right, tf, env))

    def _eval_implies(self, e, tf, env):
        return not self.eval_expr(e.left, tf, env) or bool(self.eval_expr(e.right, tf, env))

    def _eval_cast(self, e, tf, env):
        value = self.eval_expr(e.expr, tf, env)
        if e.checked and value != wrap_int(value, e.type):
            raise self._runtime_error(f"{value} does not fit in {readable(e.type)}", e)
        return self._cast(value, tf.expr_types.get(e.expr.node_id), e.type, e)

    def _eval_struct_lit(self, e, tf, env):
        fields = self.typed.structs[tf.expr_types.get(e.node_id, e.name)]
        values = dict(zip((fi.name for fi in e.fields),
                          self.eval_all([fi.value for fi in e.fields], tf, env)))
        return self._struct(tf.expr_types.get(e.node_id, e.name), [self._coerce(values[fname], ftype, e) for fname, ftype in fields])

    def _eval_if(self, e, tf, env):
        cond = bool(self.eval_expr(e.test, tf, env))
        return self.exec_block(e.then_stmts if cond else e.else_stmts, tf, env,
                               e.then_expr if cond else e.else_expr)

    def _eval_unary(self, e, tf, env):
        v = self.eval_expr(e.operand, tf, env)
        typ = tf.expr_types.get(e.node_id)
        if e.op == "not":
            return not bool(v)
        if e.op == "~":
            return wrap_int(~int(v), typ)
        if typ == "f32":
            return _r32(-float(v))
        if typ == "f64":
            return -float(v)
        if typ in INT_TYPES:
            return self._binary_values("-", 0, int(v), typ, e)
        raise self._runtime_error(f"unary '{e.op}' unsupported for {typ}", e)

    def _eval_enum_init(self, e, tf, env):
        info = tf.enum_inits.get(e.node_id)
        if info is not None:
            enum_key, variant, payload = info["enum"], info["variant"], info["payload"]
        else:
            enum_key, variant = e.enum_name, e.variant
            payload = dict(self.typed.enums[enum_key])[variant]
        vals = self.eval_all(e.args, tf, env)
        return EnumValue(enum_key, variant,
                         [self._coerce(vals[i], ptype, e) for i, ptype in enumerate(payload)])

    def _match_body(self, arm, tf, env, bind_id=None):
        if arm.body_kind == "expr":
            return self.eval_expr(arm.body, tf, env)
        self.exec_block(arm.body, tf, env)

    def _eval_match(self, e, tf, env):
        mi = tf.match_info.get(e.node_id, {})
        value = self.eval_expr(e.scrutinee, tf, env)
        if mi.get("mode") == "scalar":
            for arm_info in mi.get("arms", []):
                arm = e.arms[arm_info["arm_index"]]
                pk = arm_info["kind"]
                matched = False
                if pk in ("wildcard", "bind"):
                    matched = True
                elif pk == "lit":
                    matched = (value == arm_info["lit_value"])
                elif pk == "range":
                    matched = (arm_info["range_lo"] <= value <= arm_info["range_hi"])
                if not matched:
                    continue
                # Bindings live in the function's own environment: owners are
                # keyed by it, and arms may update outer variables.
                if arm_info.get("bind_id") is not None:
                    env[arm_info["bind_id"]] = value
                try:
                    if arm.pattern.guard is not None:
                        if not bool(self.eval_expr(arm.pattern.guard, tf, env)):
                            continue
                    return self._match_body(arm, tf, env, arm_info.get("bind_id"))
                finally:
                    env.pop(arm_info.get("bind_id"), None)
            raise self._runtime_error(f"no match arm matched value {value!r}", e)
        if not isinstance(value, EnumValue):
            raise self._runtime_error("match scrutinee is not an enum value", e)
        variants = {vname: payload for vname, payload in self.typed.enums[value.enum]}
        payload = variants.get(value.variant, ())
        for arm in e.arms:
            pat = arm.pattern
            if pat.variant is not None and pat.variant != value.variant:
                continue
            if pat.guard is not None:
                if pat.variant is not None:
                    env.update((b.node_id, v) for b, v in zip(pat.bindings, value.fields) if b.name != "_")
                with contextlib.nullcontext() if mi.get("borrow") else self._held(value):
                    ok = self.eval_expr(pat.guard, tf, env)
                for b in pat.bindings or ():
                    env.pop(b.node_id, None)
                if not ok:
                    continue
            if pat.variant is not None:
                for bind, field_val, ptype in zip(pat.bindings, value.fields, payload):
                    if bind.name != "_":
                        env[bind.node_id] = self._coerce(field_val, ptype, bind)
            owned = not mi.get("borrow")
            named = {b.node_id for b in pat.bindings or () if b.name != "_"} if pat.variant is not None else ()
            if owned:  # the parts without a name are not needed any more
                self.destroy([v for b, v in zip(pat.bindings, value.fields) if b.node_id not in named] if named else value.fields)

            def ends():
                for b, ptype in zip(pat.bindings or (), payload):
                    self._end(env, b.node_id, ptype if owned else "")
            try:
                result = self._match_body(arm, tf, env)
            except _Leaves:
                ends()
                raise
            ends()
            return result
        raise self._runtime_error(f"no arm for {value.variant}", e)

    def _eval_field(self, e, tf, env):
        obj_t = tf.expr_types.get(e.obj.node_id)
        obj = self.eval_expr(e.obj, tf, env)
        if e.name == "cap" and isinstance(obj, _KaeloVec):
            return obj.cap
        if e.name == "len" and list_elem(obj_t):
            return self._seq_len(obj)
        if obj_t in self.typed.structs:
            for idx, (fname, ftype) in enumerate(self.typed.structs[obj_t]):
                if fname == e.name:
                    return obj[idx]
        raise self._runtime_error(f"unknown field .{e.name} on {obj_t}", e)

    def _eval_method_call(self, e, tf, env):
        binfo = tf.builtin_calls.get(e.node_id)
        if binfo is not None:
            return self._eval_builtin_method(e, tf, env, binfo)
        method_info = tf.method_calls.get(e.node_id)
        if method_info is not None:
            callee = method_info["callee"]
            mode = method_info.get("self_mode", "")
            receiver = InOutArg(span=e.obj.span, node_id=e.obj.node_id, expr=e.obj) if mode == "inout" else e.obj
            return self._invoke(callee, (receiver, *e.args), e, tf, env)
        obj = self.eval_expr(e.obj, tf, env)
        obj_t = tf.expr_types.get(e.obj.node_id)
        args = [obj, *(self.eval_expr(a, tf, env) for a in e.args)]
        if obj_t in FLOAT_TYPES:
            result = FLOATS[e.name](*map(float, args))
            return result if isinstance(result, bool) else _r32(result) if obj_t == "f32" else float(result)
        if e.name == "abs":
            return self._binary_values("-", 0, obj, obj_t, e) if obj < 0 else obj
        if e.name in ("min", "max"):
            return (min if e.name == "min" else max)(args)
        width = int_bits(obj_t)
        return bits(e.name, int(obj) & ((1 << width) - 1), width)

    def _element(self, e, tf, env):
        """The container and the position or key that `e.obj[e.index]` names."""
        obj = self.eval_expr(e.obj, tf, env)
        idx = self.eval_expr(e.index, tf, env)
        if isinstance(obj, Table):
            key = raw(idx)
            if key not in obj.items and tf.builtin_calls.get(e.node_id, {}).get("kind") == "map_slot":
                obj.insert(Text(self, key) if isinstance(key, bytes) else idx, self._nothing(tf.expr_types[e.node_id]))
            if key not in obj.items:
                shown = key if not isinstance(key, bytes) else "" if b"\0" in key else f'"{key.decode(errors="replace")}"'
                raise self._runtime_error(f"no such key {shown}".rstrip(), e)
            return obj.items[key], 1
        if not self._is_seq(obj) or isinstance(idx, bool) or not isinstance(idx, int):
            raise self._runtime_error("invalid slice/vec index", e)
        if idx < 0 or idx >= self._seq_len(obj):
            raise self._runtime_error(f"index {idx if idx < 1 << 63 else idx - (1 << 64)} out of bounds for length {self._seq_len(obj)}", e)
        return obj, idx

    def _nothing(self, typ):
        """What a new entry of a map starts from."""
        if typ == "String":
            return Text(self, b"")
        return _KaeloVec(args_of(typ)[0], 0) if is_a(typ, "Vec") else 0.0 if typ in ("f32", "f64") else 0

    def _eval_index(self, e, tf, env):
        return self._seq_get(*self._element(e, tf, env), e)

    def _eval_call(self, e, tf, env):
        binfo = tf.builtin_calls.get(e.node_id)
        if binfo is not None:
            return self._eval_builtin_call(e, tf, env, binfo)
        enum_info = tf.enum_inits.get(e.node_id)
        if enum_info is not None:
            payload = enum_info["payload"]
            vals = self.eval_all(e.args, tf, env)
            return EnumValue(enum_info["enum"], enum_info["variant"],
                             [self._coerce(vals[i], ptype, e)
                              for i, ptype in enumerate(payload)])
        fpc = tf.fn_ptr_calls.get(e.node_id)
        if fpc and fpc.get("kind") == "indirect":
            cb = env.get(fpc["decl"])
            if not callable(cb):
                raise self._runtime_error(f"callback '{e.name}' is null or not callable", e)
            cargs = self.eval_all(e.args, tf, env)
            return cb(*cargs)
        ex_name = tf.extern_calls.get(e.node_id)
        if ex_name is not None:
            cargs = self.eval_all(e.args, tf, env)
            if ex_name in self.extern_hooks:
                return self.extern_hooks[ex_name](*cargs)
            crt = {
                "abs": lambda x: abs(int(x)),
                "labs": lambda x: abs(int(x)),
                "llabs": lambda x: abs(int(x)),
                "sqrt": lambda x: _c_sqrt(float(x)),
                "fabs": lambda x: abs(float(x)),
                "floor": lambda x: _c_whole(math.floor, float(x)),
                "ceil": lambda x: _c_whole(math.ceil, float(x)),
                "fmod": lambda x, y: math.fmod(float(x), float(y)),
            }
            if ex_name in crt:
                return crt[ex_name](*cargs)
            self.reach_out("ffi")
            raise self._runtime_error(f"the interpreter cannot call the C function '{self.typed.externs[ex_name]['ast'].name}'", e)
        target = tf.call_targets[e.node_id]
        return self._invoke(target, e.args, e, tf, env)

    def _eval_quantifier(self, e, tf, env):
        if isinstance(rng := e.iterable, RangeExpr):
            start = self.eval_expr(e.iterable.start, tf, env)
            end = self.eval_expr(e.iterable.end, tf, env)
            items = range(int(start), int(end) + rng.inclusive)
        else:
            items = self.eval_expr(e.iterable, tf, env)
            if isinstance(items, _KaeloVec):
                items = items.data
            if not self._is_seq(items):
                raise self._runtime_error("quantifier expects a Slice, list or range", e)
            items = list(items)
        sub = dict(env)
        if e.kind == "forall":
            for item in items:
                sub[e.node_id] = item
                if not bool(self.eval_expr(e.body, tf, sub)):
                    return False
            return True
        for item in items:
            sub[e.node_id] = item
            if bool(self.eval_expr(e.body, tf, sub)):
                return True
        return False

    # ---- lvalues ----
    def _locate(self, target, tf: TypedFunction, env: dict[int, Any]):
        """(read, write) for a place. What names the place, such as an index, is evaluated once."""
        typ = tf.expr_types.get(target.node_id)
        if isinstance(target, Var):
            decl = tf.resolved[target.node_id]

            def read():
                if decl not in env:
                    raise self._runtime_error(f"unbound variable '{target.name}'", target)
                return env[decl]
            return read, lambda value: env.__setitem__(decl, self._coerce(value, typ, target))
        if isinstance(target, Index):
            obj, at = self._element(target, tf, env)
            return (lambda: self._seq_get(obj, at, target),
                    lambda value: self._seq_set(obj, at, self._coerce(value, typ, target), target))
        if isinstance(target, Field):
            fields = [name for name, _type in self.typed.structs.get(tf.expr_types.get(target.obj.node_id), ())]
            if target.name not in fields:
                raise self._runtime_error(f"unknown field .{target.name}", target)
            obj, i = self.eval_expr(target.obj, tf, env), fields.index(target.name)
            return lambda: obj[i], lambda value: obj.__setitem__(i, self._coerce(value, typ, target))
        if isinstance(target, TupleIndex):
            whole, put = self._locate(target.obj, tf, env)

            def write(value):
                parts = list(whole())
                parts[target.index] = self._coerce(value, typ, target)
                put(tuple(parts))
            return lambda: whole()[target.index], write
        raise self._runtime_error("unsupported assignment target", target)

    # ---- statements ----
    def exec_block(self, stmts: tuple, tf: TypedFunction, env: dict[int, Any], tail=None):
        """Run a scope; `tail` is the value of a block expression."""
        locals_: list[tuple] = []  # (variable, type)
        defers: list[tuple] = []

        def ends():
            for dbody in reversed(defers):
                self.exec_block(dbody, tf, env)
            for decl, typ in reversed(locals_):
                self._end(env, decl, typ)
        try:
            for stmt in stmts:
                if isinstance(stmt, DeferStmt):
                    defers.append(stmt.body)
                    continue
                self.exec_stmt(stmt, tf, env)
                if isinstance(stmt, LetStmt) and not stmt.lent:
                    locals_.append((stmt.node_id, tf.decl_types[stmt.node_id]))
                elif isinstance(stmt, TupleLetStmt):
                    tl = tf.tuple_lets.get(stmt.node_id, {})
                    if tl.get("kind") == "tuple_unpack":
                        locals_ += [(did, et) for did, _nm, et in tl.get("decls", []) if did is not None]
            value = None if tail is None else self.eval_expr(tail, tf, env)
        except _Leaves:
            ends()
            raise
        if defers and tail is not None:
            value = self._copy_value(value)
        ends()
        return value

    def _exec_loop_body(self, body, tf, env, label: str | None = None):
        """Return 'break' or None; continue handled inside, outer labels re-raised."""
        try:
            self.exec_block(body, tf, env)
        except _ContinueSignal as sig:
            if sig.label is not None and sig.label != label:
                raise
            return None
        except _BreakSignal as sig:
            if sig.label is not None and sig.label != label:
                raise
            return "break"
        return None

    def exec_stmt(self, stmt, tf: TypedFunction, env: dict[int, Any]):
        return _EXEC[type(stmt)](self, stmt, tf, env)

    def _exec_compound_assign(self, stmt, tf, env):
        read, write = self._locate(stmt.target, tf, env)
        cur = read()
        rhs = self.eval_expr(stmt.value, tf, env)
        result = self._binary_values(stmt.op, cur, rhs, tf.expr_types[stmt.target.node_id], stmt)
        write(result)

    def _exec_unsafe(self, stmt, tf, env):
        self.exec_block(stmt.body, tf, env)

    @staticmethod
    def _takes_turns(info) -> bool:
        """Can one branch have to wait for another? If not, they run one after the other."""
        return info["together"] or info["mutexes"] > 1

    def _exec_parallel_scope(self, stmt, tf, env):
        works = [functools.partial(self.exec_block, branch.body, tf, env) for branch in stmt.branches]
        if self._takes_turns(tf.parallel_info[stmt.node_id]):
            self.crew.run(works)
            return
        for work in works:
            work()

    def _exec_if(self, stmt, tf, env):
        if self.eval_expr(stmt.test, tf, env):
            self.exec_block(stmt.then_body, tf, env)
        elif stmt.else_body is not None:
            self.exec_block(stmt.else_body, tf, env)

    def _exec_return(self, stmt, tf, env):
        if stmt.value is None:
            raise _ReturnSignal(None)
        raise _ReturnSignal(self._copy_value(self.eval_expr(stmt.value, tf, env)))

    def _exec_break(self, stmt, tf, env):
        raise _BreakSignal(stmt.label)

    def _exec_continue(self, stmt, tf, env):
        raise _ContinueSignal(stmt.label)

    def _exec_expr(self, stmt, tf, env):
        value = self.eval_expr(stmt.expr, tf, env)
        if self._owns(tf.expr_types.get(stmt.expr.node_id)):
            self.destroy(value)

    def _exec_let(self, stmt, tf, env):
        value = self.eval_expr(stmt.value, tf, env)
        typ = tf.decl_types[stmt.node_id]
        env[stmt.node_id] = self._coerce(value, typ, stmt)

    def _exec_tuple_let(self, stmt, tf, env):
        tl = tf.tuple_lets.get(stmt.node_id)
        if tl is None:
            raise self._runtime_error("tuple binding requires metadata", stmt)
        if tl.get("kind") == "tuple_unpack":
            val = self.eval_expr(stmt.value, tf, env)
            for (did, nm, et), item in zip(tl["decls"], val):
                if did is not None:
                    env[did] = self._coerce(item, et, stmt)
                elif self._owns(et):
                    self.destroy(item)
            return
        left, right = self._eval_split_at(stmt.value, tl["elem"], tf, env)
        env[tl["left_decl"]] = left
        env[tl["right_decl"]] = right

    def _exec_assign(self, stmt, tf, env):
        value = self.eval_expr(stmt.value, tf, env)
        typ = tf.expr_types[stmt.target.node_id]
        owned = self._owns(typ)
        with self._held(value if owned else ()):
            read, write = self._locate(stmt.target, tf, env)
        if owned:
            self.destroy(read())
        there = read() if self._changes_in_place(typ) else None
        if isinstance(there, list):  # whoever looks at the place, such as the caller of a `mut` parameter, sees the new value
            there[:] = self._coerce(value, typ, stmt)
        else:
            write(value)

    def _exec_for(self, stmt, tf, env):
        it = stmt.iterable
        if tf.builtin_calls.get(it.node_id, {}).get("kind") == "lib_split":  # the machine code makes no list here
            parts = self.eval_expr(it, tf, env)
            try:
                self._for_each(stmt, parts, tf, env)
            except _Leaves:
                self.destroy(parts)
                raise
            return self.destroy(parts)
        if isinstance(it, RangeExpr):
            start = self.eval_expr(it.start, tf, env)
            end = self.eval_expr(it.end, tf, env)
            for value in range(int(start), int(end) + it.inclusive):
                env[stmt.node_id] = value
                if self._exec_loop_body(stmt.body, tf, env, label=stmt.label) == "break":
                    break
            return
        self._for_each(stmt, self.eval_expr(it, tf, env), tf, env)

    def _for_each(self, stmt, items, tf, env):
        if isinstance(items, Table):
            for key, _value in items.items.values():
                env[stmt.node_id] = key
                if self._exec_loop_body(stmt.body, tf, env, label=stmt.label) == "break":
                    break
            return
        if isinstance(items, _KaeloVec):
            items = items.data
        if not self._is_seq(items):
            raise self._runtime_error("for loop expects Slice, list or range", stmt)
        for idx in range(self._seq_len(items)):
            env[stmt.node_id] = self._copy_value(self._seq_get(items, idx, stmt))
            if self._exec_loop_body(stmt.body, tf, env, label=stmt.label) == "break":
                break

    def _exec_lock(self, stmt, tf, env):
        mutex = self.eval_expr(stmt.mutex, tf, env)
        self.crew.lock(mutex, lambda text: self._runtime_error(text, stmt))
        env[stmt.node_id] = mutex.value
        try:
            self.exec_block(stmt.body, tf, env)
        finally:
            mutex.value = env.pop(stmt.node_id)
            self.crew.unlock(mutex)

    def _exec_parallel_for(self, stmt, tf, env):
        it = stmt.iterable
        start = int(self.eval_expr(it.start, tf, env))
        end = int(self.eval_expr(it.end, tf, env))
        if stmt.threads is not None:
            nt = int(self.eval_expr(stmt.threads, tf, env))
            if nt == 0:
                raise self._runtime_error("the number of threads is 1 or more", stmt.threads)
        numbers = iter(range(start, end))

        def work(env):
            for env[stmt.node_id] in numbers:
                self._exec_loop_body(stmt.body, tf, env)
        if self._takes_turns(tf.parallel_info[stmt.node_id]) and end > start:
            threads = min(end - start, nt if stmt.threads is not None else os.cpu_count() or 1)
            self.crew.run([functools.partial(work, dict(env)) for _ in range(threads)])
        else:
            work(env)

    def _exec_while(self, stmt, tf, env):
        while self.eval_expr(stmt.test, tf, env):
            if self._exec_loop_body(stmt.body, tf, env, label=stmt.label) == "break":
                break

    # ---- contract diagnostics ----
    def _explain(self, e, tf: TypedFunction, env: dict[int, Any]) -> tuple[str, dict[str, Any]]:
        if isinstance(e, Quantifier):
            if isinstance(rng := e.iterable, RangeExpr):
                start = self.eval_expr(e.iterable.start, tf, env)
                end = self.eval_expr(e.iterable.end, tf, env)
                items = range(int(start), int(end) + rng.inclusive)
            else:
                items = self.eval_expr(e.iterable, tf, env)
            sub = dict(env)
            for item in items:
                sub[e.node_id] = item
                if e.kind == "forall" and not bool(self.eval_expr(e.body, tf, sub)):
                    inner_summary, inner_bindings = self._explain(e.body, tf, sub)
                    bindings = {e.var: item, **inner_bindings}
                    summary = f"{e.var} = {fmt(item)}"
                    if inner_summary:
                        summary += f"; {inner_summary}"
                    return summary, bindings
            if e.kind == "exists":
                return f"there is no such {e.var}", {}
            return "", {}
        if isinstance(e, Compare):
            a = self.eval_expr(e.left, tf, env)
            b = self.eval_expr(e.right, tf, env)
            return ", ".join(f"{render(side)} = {fmt(x)}" for side, x in ((e.left, a), (e.right, b)) if not isinstance(side, Lit)), {}
        if isinstance(e, BoolOp):
            left = bool(self.eval_expr(e.left, tf, env))
            if e.op == "and" and not left:
                return self._explain(e.left, tf, env)
            if e.op == "and" and left:
                return self._explain(e.right, tf, env)
            if e.op == "or" and left:
                return f"{render(e.left)} is true", {}
            if e.op == "or":
                return self._explain(e.right, tf, env)
        if isinstance(e, Implies):
            left = bool(self.eval_expr(e.left, tf, env))
            if not left:
                return "", {}
            return self._explain(e.right, tf, env)
        if isinstance(e, Unary) and e.op == "not":
            return self._explain(e.operand, tf, env)
        return "", {}

    def _holds(self, kind, clauses, texts, tf, env):
        for clause, text in zip(clauses, texts):
            if not self.eval_expr(clause, tf, env):
                why, values = self._explain(clause, tf, env)
                raise ContractViolation(Diagnostic(
                    ErrorCode.E301_REQUIRE_FAILED if kind == "require" else ErrorCode.E302_ENSURE_FAILED,
                    f"'{kind} {text}' does not hold in '{tf.ast.name}'" + (f": {why}" if why else ""),
                    span=clause.span, node_id=clause.node_id, clause=f"{kind} {text}", counterexample=values or None), kind, text, why)

    # ---- function call ----
    def _invoke(self, name, nodes, e, tf, env):
        """The call `e`: `nodes` are what it passes, the receiver first."""
        back = {}
        args = self.eval_all(nodes, tf, env, back)
        try:
            result = self.call_function(name, args, inout_flags=[isinstance(node, InOutArg) for node in nodes])
        except KaeloDiagnosticError as stopped:
            if of_library(stopped.diagnostic.span):
                stopped.diagnostic.span = e.span
            raise
        for i, write in back.items():
            write(args[i])
        return result

    def call_function(self, name: str, args: list[Any], inout_flags: list[bool] | None = None) -> Any:
        tf = self.typed.functions.get(name)
        if tf is None:
            matches = [k for k, v in self.typed.functions.items() if v.ast.name == name]
            if len(matches) == 1:
                tf = self.typed.functions[matches[0]]
                name = matches[0]
        if tf is None:
            raise KaeloRuntimeError(Diagnostic(ErrorCode.E210_BAD_CALL, f"unknown function '{name}'"))
        fn = tf.ast
        if len(args) != len(fn.params):
            raise KaeloRuntimeError(Diagnostic(
                ErrorCode.E210_BAD_CALL, f"{name} expects {len(fn.params)} arguments, got {len(args)}",
                span=fn.span, node_id=fn.node_id))
        env: dict[int, Any] = {}
        before: dict[int, Any] = {}
        for idx, (param, arg) in enumerate(zip(fn.params, args)):
            ptype = tf.param_types.get(param.node_id, param.type)
            is_inout = bool(inout_flags[idx]) if inout_flags and idx < len(inout_flags) else False
            val = arg if is_inout and self._changes_in_place(ptype) and isinstance(arg, list) else self._coerce(arg, ptype, param)
            env[param.node_id] = val
            before[param.node_id] = self._copy_for_old(val)
        self._holds("require", fn.requires, tf.requires, tf, env)
        result = None
        try:
            self.exec_block(fn.body, tf, env)
            if fn.return_type is not None:
                raise self._runtime_error(f"{fn.name} ended without return", fn)
        except _ReturnSignal as ret:
            result = ret.value
        except (_BreakSignal, _ContinueSignal):
            raise self._runtime_error(f"{fn.name} escaped loop control", fn)
        for i, param in reversed(list(enumerate(fn.params))):
            if param.mode == "inout":
                args[i] = env[param.node_id]
            elif not param.mode and self._owns(typ := tf.param_types.get(param.node_id, param.type)):
                self._end(env, param.node_id, typ)
        if fn.return_type is not None:
            result = self._coerce(result, fn.return_type, fn)
            env[tf.result_decl_id] = result
        env[BEFORE] = before
        self._holds("ensure", fn.ensures, tf.ensures, tf, env)
        return result


_EVAL = {
    BlockExpr: Interpreter._eval_block_expr, Lit: Interpreter._eval_lit, Var: Interpreter._eval_var,
    TupleLit: Interpreter._eval_tuple_lit, TupleIndex: Interpreter._eval_tuple_index,
    OldExpr: Interpreter._eval_old,
    Unary: Interpreter._eval_unary, Binary: Interpreter._eval_binary, Compare: Interpreter._eval_compare,
    BoolOp: Interpreter._eval_bool_op, Implies: Interpreter._eval_implies, Cast: Interpreter._eval_cast,
    StructLit: Interpreter._eval_struct_lit, EnumInit: Interpreter._eval_enum_init,
    IfExpr: Interpreter._eval_if, Match: Interpreter._eval_match, Field: Interpreter._eval_field,
    MethodCall: Interpreter._eval_method_call, Index: Interpreter._eval_index,
    Call: Interpreter._eval_call, Quantifier: Interpreter._eval_quantifier,
}
_EXEC = {
    LetStmt: Interpreter._exec_let, TupleLetStmt: Interpreter._exec_tuple_let,
    AssignStmt: Interpreter._exec_assign, CompoundAssignStmt: Interpreter._exec_compound_assign,
    ForStmt: Interpreter._exec_for, WhileStmt: Interpreter._exec_while, IfStmt: Interpreter._exec_if,
    ParallelForStmt: Interpreter._exec_parallel_for,
    ParallelScopeStmt: Interpreter._exec_parallel_scope, LockStmt: Interpreter._exec_lock,
    UnsafeStmt: Interpreter._exec_unsafe, ReturnStmt: Interpreter._exec_return,
    BreakStmt: Interpreter._exec_break, ContinueStmt: Interpreter._exec_continue, ExprStmt: Interpreter._exec_expr,
}
