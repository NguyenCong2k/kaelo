"""Finds mistakes without a written test: calls the functions of a file with many values.

Every function whose arguments can be made up is called with edge values first (0, -1, "", [],
the numbers and texts that stand in the program) and then with random ones. A structure is tested
through its own functions: it is made from the fields that have no default, then come random calls of its methods. Reported are

- FAIL, a promise that is broken: an `ensure`, or an `assert` of a test that takes arguments;
- look, a stop that nobody asked for: an index out of bounds, a division by zero, a result that
  does not fit, a value that is not there, a call against a `require`, a loop or a recursion that
  does not end; and `decode(encode(x))` that is not x.

What is found is made smaller until nothing can be left out. The interpreter runs the calls, so
nothing has to be compiled. A call ends where it would read or write a file, wait, or exit; only a
test that somebody wrote may do so.
"""
from __future__ import annotations

import dataclasses
import math
import random
import sys
import threading
import time
from typing import NamedTuple

from core.layout import INT_TYPES
from core.tree import Lit, Unary, WhileStmt, walk
from core.diagnostics import KaeloDiagnosticError
from core.types import LIVE, args_of, is_a, list_elem, split_tuple_types, vec_elem
from interp.machine import ContractViolation, EnumValue, Interpreter, _KaeloVec
from interp.library import Table, Text
from syntax.display import plain_name, readable
from sema.common import CallSite, int_range
from sema.forms.json import DATES
from sema.names.library import is_map
from sema.names.prelude import UNIT

DEPTH = 300          # calls inside each other
LOOP = 10_000        # rounds of one loop
STEPS = 100_000      # statements of one call
SHRINK = 300         # calls that make one finding smaller
PATIENCE = 1.0       # seconds for that
TRIES = 8            # so many values are made for one that keeps every `require`
WORDS = ("", "a", "abc", "hello world", " ", "0", "-5", "12.5", "Việt", "a,b", "A", "aa", "x=1", "(", "\n")
REAL_TIMES = {"year": (1996, 2032), "month": (1, 12), "day": (1, 28), "hour": (0, 23), "minute": (0, 59), "second": (0, 59)}  # other numbers are no Date
LIBRARY_STOPS = tuple("panic: " + x for x in (  # what std/ and the compiler stop with
    "there is no value", "random() of", "ord() of", "no character", "range() with", "windows() of", "chunks() of", "step_by needs"))
PAIRS = (("encode", "decode"), ("compress", "decompress"), ("pack", "unpack"), ("serialize", "deserialize"), ("encrypt", "decrypt"),
         ("escape", "unescape"), ("quote", "unquote"), ("to_", "from_"), ("format", "parse"), ("write", "read"), ("show", "parse"))


class _Stop(Exception):
    """A call that ran for too long to say anything about it."""


class _ReachesOut(_Stop):
    """A call that would do something outside of the program."""


class _Endless(Exception):
    def __init__(self, what, span):
        self.what, self.span = what, span


class ActiveClause(NamedTuple):
    fn: str
    kind: str
    text: str
    depth: int
    req_id: int


def _json_safe(x):
    """Convert an interpreted or generated value into a strict JSON-serializable object."""
    if x is None or isinstance(x, (bool, int, str)):
        return x
    if isinstance(x, float):
        if math.isnan(x):
            return {"float": "nan"}
        if math.isinf(x):
            return {"float": "inf" if x > 0 else "-inf"}
        if x == 0.0 and math.copysign(1.0, x) < 0:
            return {"float": "-0.0"}
        return x
    if isinstance(x, (bytes, bytearray)):
        return x.decode("utf-8", "replace")
    if isinstance(x, (list, tuple)):
        return [_json_safe(v) for v in x]
    if isinstance(x, Pairs):
        return [[_json_safe(k), _json_safe(v)] for k, v in x.items]
    if isinstance(x, Struct):
        return {"struct": x.name, "fields": [_json_safe(v) for v in x.fields]}
    if isinstance(x, Variant):
        return {"variant": x.name, "fields": [_json_safe(v) for v in x.fields]}
    return str(x)


class _Machine(Interpreter):
    """An interpreter that gives up, and that knows which contract it is computing."""
    def __init__(self, typed, end, most=STEPS, may_reach_out=False):
        super().__init__(typed)
        self.steps, self.depth, self.end, self.most = 0, 0, end, most
        self.may_reach_out = may_reach_out
        self.clause: ActiveClause | None = None
        self.call_site = None  # innermost caller and call node that broke a `require`
        self.actual = None  # captured return value when an `ensure` fails

    def reach_out(self, what):
        if not self.may_reach_out or what in ("exit", "ffi"):
            raise _ReachesOut

    def _holds(self, kind, clauses, texts, tf, env):
        outer = self.clause
        for clause, text in zip(clauses, texts):
            self.clause = ActiveClause(tf.ast.name, kind, text, self.depth, clause.node_id)
            if kind == "ensure" and tf.result_decl_id in env:
                self.actual = _json_safe(plain(env[tf.result_decl_id]))
            super()._holds(kind, (clause,), (text,), tf, env)
        self.clause = outer

    def _invoke(self, name, nodes, e, tf, env):
        try:
            return super()._invoke(name, nodes, e, tf, env)
        except ContractViolation as found:
            if found.kind == "require" and self.call_site is None:
                self.call_site = tf.call_site(e, name, found.diagnostic.node_id)
            raise
        except KaeloDiagnosticError:
            if self.clause and self.clause.kind == "require" and self.clause.depth == self.depth + 1 and self.call_site is None:
                self.call_site = tf.call_site(e, name, self.clause.req_id)
            raise

    def eval_expr(self, e, tf, env):
        fpc = tf.fn_ptr_calls.get(e.node_id)
        if fpc and fpc.get("kind") == "indirect":
            try:
                return super().eval_expr(e, tf, env)
            except ContractViolation as found:
                if found.kind == "require" and self.call_site is None:
                    self.call_site = tf.call_site(e, "*", 0)
                raise
            except KaeloDiagnosticError:
                if self.clause and self.clause.kind == "require" and self.clause.depth == self.depth + 1 and self.call_site is None:
                    self.call_site = tf.call_site(e, "*", 0)
                raise
        return super().eval_expr(e, tf, env)

    def exec_stmt(self, stmt, tf, env):
        self.steps += 1
        if self.steps > self.most or self.steps % 256 == 0 and time.perf_counter() > self.end:
            raise _Stop
        return self._exec_while(stmt, tf, env) if isinstance(stmt, WhileStmt) else super().exec_stmt(stmt, tf, env)

    def _exec_while(self, stmt, tf, env):
        rounds = [0]
        inner = self._exec_loop_body

        def body(*a, **k):
            rounds[0] += 1
            if rounds[0] > LOOP:
                raise _Endless(f"this loop seems never to end ({LOOP:,} rounds)", stmt.span)
            return inner(*a, **k)
        self._exec_loop_body = body
        try:
            return super()._exec_while(stmt, tf, env)
        finally:
            self._exec_loop_body = inner

    def call_function(self, name, args, inout_flags=None):
        self.depth += 1
        try:
            if self.depth > DEPTH:
                raise _Endless(f"this recursion seems never to end ({DEPTH} calls deep)", self.typed.functions[name].ast.span)
            return super().call_function(name, args, inout_flags)
        finally:
            self.depth -= 1


@dataclasses.dataclass(frozen=True)
class Struct:
    name: str
    fields: tuple


@dataclasses.dataclass(frozen=True)
class Variant:
    enum: str
    name: str
    fields: tuple


@dataclasses.dataclass(frozen=True)
class Pairs:
    """A map, or a set when the second parts are None."""
    items: tuple


class Values:
    """Makes values of a type up, turns them into what the interpreter takes, and writes them as source."""
    def __init__(self, typed, numbers, words, rnd):
        self.typed, self.rnd = typed, rnd
        self.numbers = sorted({0, 1, -1, 2, 3, 10, 100, -7} | {n + d for n in numbers for d in (-1, 0, 1)}, key=abs)
        self.words = list(dict.fromkeys([*WORDS, *words]))

    def possible(self, t, seen=()) -> bool:
        parts = split_tuple_types(t)
        if parts:
            return all(self.possible(p, seen) for p in parts)
        if t in INT_TYPES or t in ("bool", "f64", "f32", "String", "Str"):
            return True
        if list_elem(t):
            return self.possible(list_elem(t), seen)
        if is_a(t, "HashSet"):
            return self.possible(args_of(t)[0], seen)
        if is_map(t):
            return all(self.possible(p, seen) for p in args_of(t))
        if t in seen:
            return True
        if self.of_library(t) in ("MinHeap", "MaxHeap"):  # its fields have to fit each other
            return False
        if t in self.typed.ends:  # what it would end, such as a file that is open, only the program itself can make
            return False
        if t in self.typed.structs:
            return all(self.possible(f, (*seen, t)) for _, f in self.typed.structs[t])
        if t in self.typed.enums:
            return any(not p for _, p in self.typed.enums[t]) and all(self.possible(p, (*seen, t)) for _, ps in self.typed.enums[t] for p in ps)
        return False

    def make(self, t, size, depth=0):
        """A value; `size` 0 is the smallest one."""
        rnd = self.rnd
        few = 0 if size == 0 or depth > 4 else rnd.choice((0, 1, 1, 2, 3, size))
        parts = split_tuple_types(t)
        if parts:
            return tuple(self.make(p, size, depth + 1) for p in parts)
        if t in INT_TYPES:
            low, high = int_range(t)
            x = 0 if size == 0 else rnd.choice(self.numbers) if rnd.random() < 0.6 else rnd.randint(-size * 20, size * 20)
            return min(high, max(low, x if low < 0 else abs(x)))
        if t == "bool":
            return size > 0 and rnd.random() < 0.5
        if t in ("f64", "f32"):
            return 0.0 if size == 0 else float(rnd.choice((0, 1, -1, 0.5, 2, 100, -2.5))) if rnd.random() < 0.7 else round(rnd.uniform(-1000, 1000), 2)
        if t in ("String", "Str"):
            return "" if size == 0 else rnd.choice(self.words) if rnd.random() < 0.7 else "".join(rnd.choice("ab c1,-") for _ in range(few))
        elem = list_elem(t)
        if elem:
            return [self.make(elem, size, depth + 1) for _ in range(int(args_of(t)[1]) if is_a(t, "Array") else few)]
        if is_a(t, "HashSet"):
            return Pairs(tuple(dict.fromkeys((self.make(args_of(t)[0], size, depth + 1), None) for _ in range(few))))
        if is_map(t):
            k, v = args_of(t)
            return Pairs(tuple({self.make(k, size, depth + 1): self.make(v, size, depth + 1) for _ in range(few)}.items()))
        if t in self.typed.structs:
            real = self.real(t)
            return Struct(t, tuple(
                (rnd.randint(*real[n]) if size else real[n][0]) if n in real
                else self.make(f, size, depth + 1) for n, f in self.typed.structs[t]))
        variants = self.typed.enums[t]
        if size == 0 or depth > 3:
            variants = [v for v in variants if not v[1]] or variants
        name, payload = variants[0] if size == 0 else rnd.choice(variants)
        return Variant(t, name, tuple(self.make(p, size, depth + 1) for p in payload))

    def real(self, t) -> dict:
        """The numbers that the fields of a Date or a DateTime may hold."""
        return REAL_TIMES if self.of_library(t) in DATES else {}

    def of_library(self, t) -> str | None:
        """What the library calls this type, if it is one of its own."""
        symbol = self.typed.namespace.type_symbols.get(t)
        return (symbol.made or (symbol.raw,))[0] if symbol and symbol.module_id == UNIT else None

    def closer(self, args, kinds):
        """What people ask for in a `require`: no negative numbers, one before the other, a list in order, a place inside of a list."""
        numbers = [i for i, k in enumerate(kinds) if k in INT_TYPES]
        lists = {i: list_elem(k) for i, k in enumerate(kinds) if list_elem(k)}

        def having(where, change):
            return [change(a) if i in where else a for i, a in enumerate(args)]
        if numbers:
            args = having(numbers, abs)
            yield args
        if lists:
            args = [[*a, *(self.make(lists[i], 3) for _ in range(3))] if i in lists and len(a) < 2 and not is_a(kinds[i], "Array") else a for i, a in enumerate(args)]
            shortest = min(len(args[i]) for i in lists)
            yield having(numbers, lambda n: n % shortest)
            args = having([i for i, elem in lists.items() if elem in INT_TYPES], sorted)
            yield args
            yield having(numbers, lambda n: shortest - 1)
            args = having(numbers, lambda n: n % shortest)
            yield args
        if len(numbers) > 1:
            ordered = iter(sorted(args[i] for i in numbers))
            args = [next(ordered) if i in numbers else a for i, a in enumerate(args)]
            yield args
            yield args[::-1] if len(set(kinds)) == 1 else args

    def give(self, vm, x, t):
        """`x` as the interpreter holds it."""
        parts = split_tuple_types(t)
        if parts:
            return tuple(self.give(vm, y, p) for y, p in zip(x, parts))
        if t == "String":
            return Text(vm, x.encode())
        if t == "Str":
            return x.encode()
        elem = vec_elem(t)
        if elem:
            out = _KaeloVec(elem, len(x))
            out.data = [self.give(vm, y, elem) for y in x]
            return vm._resize(out, None)
        if list_elem(t):
            return [self.give(vm, y, list_elem(t)) for y in x]
        if isinstance(x, Pairs):
            table = Table(vm, len(x.items))
            k, v = (*args_of(t), None)[:2]
            for key, value in x.items:
                key = Text(vm, self.packed(key, k)) if k.startswith("(") else self.give(vm, key, k)
                table.insert(key, 1 if v is None else self.give(vm, value, v))
            return table
        if isinstance(x, Struct):
            return [self.give(vm, y, f) for y, (_, f) in zip(x.fields, self.typed.structs[t])]
        if isinstance(x, Variant):
            payload = dict(self.typed.enums[t])[x.name]
            return EnumValue(t, x.name, [self.give(vm, y, p) for y, p in zip(x.fields, payload)])
        return x

    def taken(self, x, t):
        """What the interpreter holds, as a value that `text` can write; the other way round of `give`."""
        parts = split_tuple_types(t)
        if parts:
            return tuple(self.taken(y, p) for y, p in zip(x, parts))
        if t in ("String", "Str"):
            return bytes(x.data if isinstance(x, Text) else x).decode("utf-8", "replace")
        if list_elem(t):
            return [self.taken(y, list_elem(t)) for y in (x.data if isinstance(x, _KaeloVec) else x)]
        if isinstance(x, Table):
            k, v = (*args_of(t), None)[:2]
            return Pairs(tuple((key.decode("utf-8", "replace") if isinstance(key, bytes) else key, None if v is None else self.taken(value[1], v))
                               for key, value in x.items.items())) if not k.startswith("(") else Pairs(())
        if t in self.typed.structs:
            return Struct(t, tuple(self.taken(y, f) for y, (_, f) in zip(x, self.typed.structs[t])))
        if isinstance(x, EnumValue):
            return Variant(t, x.variant, tuple(self.taken(y, p) for y, p in zip(x.fields, dict(self.typed.enums[t])[x.variant])))
        return x

    def packed(self, x, t) -> bytes:
        """A tuple as a key, as `sema/forms/keys.py` packs it."""
        out = b""
        for y, p in zip(x, split_tuple_types(t)):
            out += self.packed(y, p) if p.startswith("(") else len(y.encode()).to_bytes(8, "little") + y.encode() if p == "String" \
                else (int(y) & (1 << 64) - 1).to_bytes(8, "little")
        return out

    def smaller(self, x, t):
        """Simpler values that may still show the same, the simplest first."""
        parts = split_tuple_types(t)
        if parts:
            yield from (x[:i] + (y,) + x[i + 1:] for i, p in enumerate(parts) for y in self.smaller(x[i], p))
        elif isinstance(x, bool):
            if x:
                yield False
        elif isinstance(x, int):
            if x:
                yield from dict.fromkeys(y for y in (0, 1, -x if x < 0 and int_range(t)[1] >= -x else 0, int(x / 2), x - (1 if x > 0 else -1)) if abs(y) < abs(x) or y > 0 > x)
        elif isinstance(x, float):
            if math.isnan(x):
                yield from (0.0, 1.0)
            elif math.isinf(x):
                yield from (0.0, 1.0, -1.0)
            elif x:
                whole = float(int(x)) if abs(x) < 1e15 else x
                half = float(int(x / 2)) if abs(x) < 1e15 else x / 2
                yield from (y for y in (0.0, 1.0, whole, half) if abs(y) < abs(x) or abs(y) == abs(x) and y > x)
        elif isinstance(x, str):
            yield from dict.fromkeys(y for y in ("", x[:len(x) // 2], x[len(x) // 2:], *(x[:i] + x[i + 1:] for i in range(min(len(x), 12))), "a" * len(x)) if len(y) < len(x) or y < x)
        elif isinstance(x, list):
            elem = list_elem(t)
            if x and not is_a(t, "Array"):
                yield []
                yield from (x[:i] + x[i + 1:] for i in range(len(x)))
            yield from (x[:i] + [y] + x[i + 1:] for i in range(len(x)) for y in self.smaller(x[i], elem))
        elif isinstance(x, Pairs):
            yield from (Pairs(x.items[:i] + x.items[i + 1:]) for i in range(len(x.items)))
        elif isinstance(x, (Struct, Variant)):
            kinds = [f for _, f in self.typed.structs[t]] if isinstance(x, Struct) else dict(self.typed.enums[t])[x.name]
            if isinstance(x, Variant):
                yield from (Variant(t, name, ()) for name, payload in self.typed.enums[t] if not payload and x.fields)
            real = self.real(t)
            yield from (dataclasses.replace(x, fields=x.fields[:i] + (y,) + x.fields[i + 1:]) for i, k in enumerate(kinds) for y in self.smaller(x.fields[i], k)
                        if not real or not isinstance(y, int) or y >= real[self.typed.structs[t][i][0]][0])

    def text(self, x, t) -> str:
        """`x` as it is written in a program."""
        parts = split_tuple_types(t)
        if parts:
            return "(" + ", ".join(self.text(y, p) for y, p in zip(x, parts)) + ")"
        if isinstance(x, bool):
            return str(x).lower()
        if isinstance(x, str):
            return '"' + x.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'
        if isinstance(x, list):
            return "[" + ", ".join(self.text(y, list_elem(t)) for y in x) + "]"
        if isinstance(x, Pairs):
            if is_a(t, "HashSet"):
                return "[" + ", ".join(self.text(k, args_of(t)[0]) for k, _ in x.items) + "].to_set()"
            k, v = args_of(t)
            return "{" + ", ".join(f"{self.text(a, k)}: {self.text(b, v)}" for a, b in x.items) + "}"
        if isinstance(x, Struct):
            fields = self.typed.structs[t]
            if [n for n, _ in fields] == ["__held"]:
                return self.text(x.fields[0][0], vec_elem(fields[0][1])) if x.fields[0] else "?"
            return readable(self.typed.namespace.as_written(t)) + (" { " + ", ".join(f"{n}: {self.text(y, f)}" for y, (n, f) in zip(x.fields, fields) if n != LIVE) + " }"
                                    if fields[0][0] != "__empty" else "")
        if isinstance(x, Variant):
            payload = dict(self.typed.enums[t])[x.name]
            return x.name + (f"({', '.join(self.text(y, p) for y, p in zip(x.fields, payload))})" if payload else "")
        return str(x)


def plain(x):
    """What the interpreter holds, as something Python compares."""
    if isinstance(x, Text):
        return bytes(x.data)
    if isinstance(x, _KaeloVec):
        return [plain(y) for y in x.data]
    if isinstance(x, EnumValue):
        return x.variant, [plain(y) for y in x.fields]
    if isinstance(x, Table):
        return {k: plain(v[1]) for k, v in x.items.items()}
    if isinstance(x, (list, tuple)):
        return [plain(y) for y in x]
    return x


def _largest(x) -> int:
    """The largest number in a made-up value, or the longest list."""
    if isinstance(x, float):
        return 0 if not math.isfinite(x) else min(100, abs(int(x)))
    if isinstance(x, int):
        return abs(x)
    if isinstance(x, (Struct, Variant)):
        x = x.fields
    if isinstance(x, Pairs):
        x = [y for pair in x.items for y in pair]
    return max(len(x), *map(_largest, x)) if isinstance(x, (list, tuple)) and x else 0


@dataclasses.dataclass
class Finding:
    function: str
    call: str
    problem: str
    file: str
    line: int
    certain: bool  # a broken promise; otherwise something that may be meant
    fix: str
    clause: str = ""  # the contract that does not hold, or that cannot be computed; "name: " in front if it is of another function
    call_site: CallSite | None = None
    arguments: list = dataclasses.field(default_factory=list)
    args_text: str = ""
    shrunk: bool = False
    actual: object = None
    target_fn: str = ""
    raw_args: list | None = None

    def to_dict(self):
        result = dataclasses.asdict(self)
        site = result.pop("call_site")
        result.pop("raw_args", None)
        result.pop("target_fn", None)
        result["call_line"] = site.line if site else 0
        return result


@dataclasses.dataclass
class Trouble:
    """What went wrong in one call."""
    code: object
    span: object
    problem: str
    certain: bool = False
    clause: str = ""
    call_site: CallSite | None = None
    actual: object = None

    def same(self, other) -> bool:
        return other is not None and self.key == other.key

    @property
    def key(self):
        return self.code, self.span.line if self.span else 0, self.clause, self.call_site


def _literals(tree, numbers, words):
    for node in walk(tree):
        if not isinstance(node, Lit):
            continue
        if isinstance(node.value, int) and not isinstance(node.value, bool) and abs(node.value) < 100_000:
            numbers.add(node.value)
        elif isinstance(node.value, str) and len(node.value) < 40:
            words.add(node.value)


class AutoTest:
    def __init__(self, typed, path, cases=100, seed=1337, only=None, seconds=8.0, tests_only=False, hints=lambda name, values: (),
                 steps=STEPS, patience=PATIENCE, only_looks=False):
        """`hints` gives argument lists for a function that are worth a try. `steps` are the most for one call. `only_looks`: nobody asked
        to run this program, so nothing it does may be seen outside, not even what a test does."""
        self.only_looks = only_looks
        self.steps, self.patience, self.spent = steps, patience, 0  # `spent`: the steps of all calls
        self.typed, self.path, self.cases, self.only, self.hints = typed, str(path), cases, only, hints
        self.rnd = random.Random(seed)
        self.end = self.late = time.perf_counter() + seconds  # `late`: when the call that runs is given up
        numbers, words = set(), set()
        self.mine = {}
        for name, tf in typed.functions.items():
            if tf.ast.span.file == self.path and not tf.ast.name.startswith("__"):
                _literals(tf.ast.body, numbers, words)
                self.mine[name] = tf
        self.values = Values(typed, numbers, words, self.rnd)
        self.findings, self.places = [], set()
        self.called = self.calls = self.refused = 0  # functions, calls, and calls against a `require`
        self.tests_only = tests_only
        self.reaching = set()  # functions with calls that ended where they would read a file, wait, exit, or call C
        self.tests = {}  # the tests that take arguments, and where they stand
        self.untried: dict[str, str] = {}  # the same, and why nothing was found out about it

    # ---- one call ----
    def run(self, steps):
        """None if the calls end well, else the Trouble. Each step is (function, arguments); after a step
        that makes a structure, "it" stands for that structure."""
        self.testing = any(a.name == "test" for a in self.typed.functions[steps[-1][0]].ast.attributes)
        self.calls += 1
        vm = _Machine(self.typed, self.late, self.steps, may_reach_out=self.testing and not self.only_looks)
        vm.random, vm.slept = self.rnd, 0  # the same numbers in every run, and nobody waits
        held = None
        try:
            if steps[0][0] in self.typed.structs:
                typ, fields = steps[0]
                held = self.values.give(vm, self.whole(typ, fields), typ)
                steps = steps[1:]
            for name, args in steps:
                tf = self.typed.functions[name]
                kinds = self.kinds(tf)
                given = [held if a is IT else self.values.give(vm, a, k) for a, k in zip(args, kinds)]
                vm.depth = vm.steps = 0
                result = vm.call_function(name, given, [p.mode == "inout" for p in tf.ast.params])
                if held is None and len(steps) > 1:
                    held = result
        except ContractViolation as found:
            fn, kind, text, depth, req_id = vm.clause
            if kind == "require" and depth == 1:
                if steps[0][0] != "main":
                    self.refused += 1
                    return None  # the caller is this test
                tf_main = self.typed.functions["main"]
                site = next((tf_main.call_site(c, "main", c.node_id) for c in tf_main.ast.requires if c.node_id == req_id), None)
                says, why = f"{kind} {text}", f" ({found.why})" if found.why else ""
                return self.bad(found, f"'{says}' does not hold{why}", True, f"main: {says}", site)
            says, why = f"{kind} {text}", f" ({found.why})" if found.why else ""
            clause = says if depth == 1 else f"{fn}: {says}"
            if kind == "require":
                return self.bad(found, f"calls '{plain_name(fn)}' against its '{says}'{why}", False, clause, vm.call_site)
            return self.bad(found, f"'{says}' does not hold{why}", True, clause, actual=vm.actual)
        except _Endless as found:
            return Trouble("endless", found.span, found.what)
        except _ReachesOut:
            self.reaching.add(plain_name(steps[-1][0]))
            return None
        except (_Stop, RecursionError, MemoryError):
            return None
        except KaeloDiagnosticError as found:
            text = found.diagnostic.message
            if text.startswith("panic: ") and self.testing:
                return self.bad(found, text.removeprefix("panic: "), True)
            if text.startswith("panic: ") and not text.startswith(LIBRARY_STOPS):
                return None  # the program says so itself: panic() or assert()
            if "expected" in text and "got" in text:
                return None  # a value this module cannot make
            if vm.clause:
                fn, kind, says, depth, req_id = vm.clause
                if kind == "require" and depth == 1:
                    if steps[0][0] != "main":
                        self.refused += 1
                        return None
                    tf_main = self.typed.functions["main"]
                    site = next((tf_main.call_site(c, "main", c.node_id) for c in tf_main.ast.requires if c.node_id == req_id), None)
                    return self.bad(found, f"'{kind} {says}' stops the program itself: {text.removeprefix('panic: ')}", True, f"main: {kind} {says}", site)
                return self.bad(found, f"'{kind} {says}' stops the program itself: {text.removeprefix('panic: ')}", kind == "ensure",
                                f"{kind} {says}" if depth == 1 else f"{fn}: {kind} {says}",
                                vm.call_site if kind == "require" else None)
            return self.bad(found, text.removeprefix("panic: "), False)
        finally:
            self.spent += vm.steps
        return None

    @staticmethod
    def bad(found, problem, certain, clause="", call_site=None, actual=None):
        return Trouble(found.diagnostic.code, found.diagnostic.span, problem, certain, clause, call_site, actual)

    def open_fields(self, typ):
        """[(name, type)] of the fields that whoever makes the structure has to give."""
        given = [f.name for f in self.typed.struct_meta[typ]["node"].fields if f.default is None]
        return [(name, t) for name, t in self.typed.structs[typ] if name in given]

    def whole(self, typ, given):
        """The structure with these open fields; the others have their defaults."""
        defaults = {f.name: f.default for f in self.typed.struct_meta[typ]["node"].fields if f.default is not None}
        given = iter(given)
        return Struct(typ, tuple(self.default(defaults[name], t) if name in defaults else next(given) for name, t in self.typed.structs[typ]))

    def default(self, e, t):
        minus = isinstance(e, Unary) and e.op == "-"
        e = e.operand if minus else e
        if not isinstance(e, Lit):
            return self.values.make(t, 0)  # empty, or None
        return -e.value if minus else float(e.value) if t in ("f64", "f32") else e.value

    def step_kinds(self, name):
        return [t for _, t in self.open_fields(name)] if name in self.typed.structs else self.kinds(self.typed.functions[name])

    def kinds(self, tf):
        return [tf.param_types.get(p.node_id, p.type) for p in tf.ast.params]

    def usable(self, tf):
        kinds = self.kinds(tf)
        return all(self.values.possible(k) for k in kinds)

    # ---- searching ----
    def search(self):
        for name, tf in self.mine.items():
            fn = tf.ast
            tested = next((a for a in fn.attributes if a.name == "test"), None)
            if fn.name == "main" or self.tests_only and not tested or self.only and not self.only(fn.name) or tested and (not fn.params or dict(tested.args)):
                continue
            if not self.usable(tf):
                if tested:
                    bad = next(p for p, k in zip(fn.params, self.kinds(tf)) if not self.values.possible(k))
                    self.tests[fn.name], self.untried[fn.name] = fn.span.line, f"nobody can make up a value for '{bad.name}: {readable(tf.param_types.get(bad.node_id, bad.type))}'"
                continue
            kinds = self.kinds(tf)
            if fn.params and fn.params[0].name == "self" or not kinds:
                continue
            self.called += 1
            stop = self.slice()
            if tested:
                self.tests[fn.name] = fn.span.line
            for args in self.hints(name, self.values):
                if time.perf_counter() < stop:
                    self.look([(name, args)], bool(tested))
            good = tried = 0
            while good < self.cases and tried < TRIES * self.cases and time.perf_counter() < stop:
                args = [self.values.make(k, min(tried, 6)) for k in kinds]
                for one in (args, *(self.values.closer(args, kinds) if fn.requires else ())):
                    before = self.refused
                    self.look([(name, one)], bool(tested))
                    tried += 1
                    if self.refused == before:
                        good += 1
                        break
            if tested and not good:
                self.untried[fn.name] = "no made-up value is one that its 'require' takes"
            if tested and plain_name(fn.name) in self.reaching:
                self.untried[fn.name] = "it calls C or exits, and a test with arguments can do neither: write one without"
        if not self.tests_only:
            self.structures()
            self.round_trips()
        self.findings.sort(key=lambda f: (not f.certain, f.line))
        return self.findings

    def slice(self) -> float:
        """When the function that is next has had its share of the time."""
        now = time.perf_counter()
        return now + max(0.05, (self.end - now) / 4)

    def structures(self):
        """Random calls of the methods of a structure."""
        owners = {}
        for name, tf in self.mine.items():
            if tf.ast.params and tf.ast.params[0].name == "self" and self.usable_method(tf):
                owners.setdefault(self.kinds(tf)[0], []).append(name)
        for typ, methods in owners.items():
            if typ not in self.typed.structs or not self.values.possible(typ) or self.only and not any(self.only(self.typed.functions[m].ast.name) for m in methods):
                continue
            fields = self.step_kinds(typ)
            self.called += len(methods)
            stop = self.slice()
            for n in range(self.cases):
                size = min(n, 6)
                steps = [(typ, [self.values.make(k, size) for k in fields])]
                for _ in range(1 + self.rnd.randrange(1 + min(n, 8))):
                    m = self.rnd.choice(methods)
                    steps.append((m, [IT, *(self.values.make(k, size) for k in self.kinds(self.typed.functions[m])[1:])]))
                self.look(steps, False)
                if time.perf_counter() > stop:
                    break

    def usable_method(self, tf):
        return all(self.values.possible(k) for k in self.kinds(tf)[1:]) and tf.ast.params[0].mode in ("inout", "", "read")

    def round_trips(self):
        by_name = {tf.ast.name: (n, tf) for n, tf in self.mine.items() if len(tf.ast.params) == 1 and self.usable(tf)}
        for name, (there, tf) in by_name.items():
            for a, b in PAIRS:
                other = by_name.get(name.replace(a, b, 1)) if a in name else None
                if other is None or self.only and not self.only(name):
                    continue
                back, tb = other
                kind, result = self.kinds(tf)[0], tb.ast.return_type or ""
                wrapped = is_a(result, "Option", "Result")
                if tf.ast.return_type not in (self.kinds(tb)[0], *(("String",) if self.kinds(tb)[0] == "Str" else ())) \
                        or (args_of(result)[0] if wrapped else result) not in (kind, "String" if kind == "Str" else kind):
                    continue

                def differs(x):
                    vm = _Machine(self.typed, self.late, self.steps)
                    try:
                        made = vm.call_function(there, [self.values.give(vm, x, kind)])
                        if self.kinds(tb)[0] == "Str":
                            made = bytes(made.data)
                        got = plain(vm.call_function(back, [made]))
                    except (KaeloDiagnosticError, _Stop, _Endless, RecursionError, MemoryError):
                        return False  # what it is, a call of the function alone tells
                    want = plain(self.values.give(vm, x, kind))
                    return got != (("Some" if is_a(result, "Option") else "Ok"), [want]) if wrapped else got != want
                bad = next((x for x in (self.values.make(kind, min(n, 6)) for n in range(self.cases)) if differs(x)), None)
                if bad is not None:
                    bad = self.shrink(bad, kind, differs)
                    text = self.values.text(bad, kind)
                    self.findings.append(Finding(name, f"{tb.ast.name}({name}({text}))", f"does not give back {text}", self.path, tb.ast.span.line,
                                                 False, f"look at how '{name}' and '{tb.ast.name}' treat this value"))

    def shrink(self, x, kind, still):
        left = SHRINK
        while left > 0:
            for y in self.values.smaller(x, kind):
                left -= 1
                if left <= 0:
                    return x
                if still(y):
                    x = y
                    break
            else:
                return x
        return x

    def look(self, steps, tested) -> bool:
        found = self.run(steps)
        if found is None:
            return False
        if found.key in self.places:
            return False
        self.places.add(found.key)
        # Fewer calls first, then smaller values.
        left, usual = [SHRINK], self.late
        self.late = time.perf_counter() + self.patience

        def same(tried):
            left[0] -= 1
            if time.perf_counter() > self.late:
                left[0] = 0
            return found.same(self.run(tried))
        moved, shrunk = True, False
        while moved and left[0] > 0:
            moved = False
            for i in range(len(steps) - 1, 0, -1):
                if len(steps) > 2 and same(steps[:i] + steps[i + 1:]):
                    steps, moved, shrunk = steps[:i] + steps[i + 1:], True, True
                    break
            else:
                for i, (name, args) in enumerate(steps):
                    for j, k in enumerate(self.step_kinds(name)):
                        if args[j] is IT:
                            continue
                        for y in self.values.smaller(args[j], k):
                            tried = steps[:i] + [(name, args[:j] + [y] + args[j + 1:])] + steps[i + 1:]
                            if left[0] <= 0:
                                break
                            if same(tried):
                                steps, moved, shrunk = tried, True, True
                                break
                        if moved:
                            break
                    if moved:
                        break
        self.late = max(usual, time.perf_counter() + self.patience)
        found = self.run(steps) or found
        self.late = usual
        if found.code == "endless" and any(_largest(a) > 60 for _, args in steps for a in args):
            return False  # it is long because it was asked to be
        last_name, last_args = steps[-1]
        tf = self.typed.functions[last_name]
        fn = tf.ast
        plain_call = len(steps) == 1 and all(a is not IT for a in last_args)
        kinds = self.kinds(tf) if plain_call else ()
        arguments = [_json_safe(a) for a in last_args] if plain_call else []
        args_text = ", ".join(self.values.text(a, k) for a, k in zip(last_args, kinds)) if plain_call else ""
        self.findings.append(Finding(plain_name(fn.name), self.written(steps), found.problem, found.span.file if found.span else self.path,
                                     found.span.line if found.span else fn.span.line, found.certain or tested, "", found.clause, found.call_site,
                                     arguments, args_text, shrunk, found.actual, last_name if plain_call else "",
                                     list(last_args) if plain_call else None))
        return True

    def written(self, steps) -> str:
        out = []
        for name, args in steps:
            if name in self.typed.structs:
                fields = ", ".join(f"{f}: {self.values.text(a, t)}" for a, (f, t) in zip(args, self.open_fields(name)))
                out.append(f"var it = {plain_name(name)} {{ {fields} }}" if fields else f"var it = {plain_name(name)} {{}}")
                continue
            tf = self.typed.functions[name]
            shown = [("mut " if p.mode == "inout" else "") + self.values.text(a, k) for p, a, k in zip(tf.ast.params, args, self.kinds(tf)) if a is not IT]
            method = bool(tf.ast.params) and tf.ast.params[0].name == "self"
            text = f"({', '.join(shown[method and args[0] is not IT:])})"
            text = f"{'it' if args[0] is IT else shown[0].removeprefix('mut ')}.{tf.ast.name}{text}" if method else plain_name(tf.ast.name) + text
            out.append(text)
        return "; ".join(out)


IT = object()


def find(typed, path, **options) -> AutoTest:
    test = AutoTest(typed, path, **options)
    on_deep_stack(test.search)
    return test


def on_deep_stack(what):
    """What `what` returns. A recursion of the program is one of the interpreter."""
    failed, made = [], []

    def work():
        old = sys.getrecursionlimit()
        sys.setrecursionlimit(300 * size)
        try:
            made.append(what())
        except BaseException as why:  # shown by the caller's thread
            failed.append(why)
        finally:
            sys.setrecursionlimit(old)
    usual = threading.stack_size()
    thread = threading.Thread(target=work)
    for size in (200, 64, 16, 8):  # megabytes: as many as this system gives to a thread
        try:
            threading.stack_size(size * 1024 * 1024)
            thread.start()
            break
        except (ValueError, RuntimeError):
            if size == 8:
                raise
        finally:
            threading.stack_size(usual)
    thread.join()
    if failed:
        raise failed[0]
    return made[0]
