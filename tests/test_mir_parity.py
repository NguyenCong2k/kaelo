"""Three-way semantic parity: AST interpreter, MIR interpreter, and native debug/release.

The conformance table covers integer widths/boundaries, checked and wrapping arithmetic,
floating-point arithmetic and casts, scalar match, inclusive and labelled loops, division and
shift traps, bitwise/comparison/unary operators, explicit narrowing casts, boolean
short-circuiting, control flow and compound assignments, plus Stage-2 structs/enums/tuples,
Option/Result, text basics, ownership drops, and Stage-3 vectors/arrays/slices/maps/sets, text
methods, closures, function pointers and user methods, Stage-4 parallel loops/scopes,
Mutex/lock, atomics, slice quantifiers, inout places and old() snapshots, and Stage-5 consistency
regressions (f32 constants, fixed-array places, mutable closure captures, nested locks).  Every
success case is run through all four backends and every trap case must stop in AST, MIR and both
native builds.
"""
from __future__ import annotations

import os
import random
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from cases import check, kaelo
from interp.machine import ContractViolation, Interpreter, KaeloRuntimeError
from mir import lower_program, run, MirFuelExhausted, MirTrap
from sema.common import int_bits, int_range, is_unsigned

SOURCE_TYPES = (
    ("i8", "i8"), ("u8", "u8"), ("i16", "i16"), ("u16", "u16"),
    ("i32", "i32"), ("u32", "u32"), ("int", "i64"), ("u64", "u64"),
    ("usize", "usize"),
)
PRIMARY = ("i8", "u8", "int", "u64")


def _arg(value) -> str:
    if type(value) is bool:
        return "true" if value else "false"
    if isinstance(value, str):
        return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'
    return str(value)


def _printed(value) -> str:
    if type(value) is bool:
        return "true" if value else "false"
    return str(value)


class _Table:
    def __init__(self):
        self.defs: list[str] = []
        self.success: list[tuple[str, tuple]] = []
        self.traps: list[tuple[str, tuple]] = []

    def add(self, fn: str, params: str, ret: str, body: str, args, *, trap=False):
        self.defs.append(f"fn {fn}({params}) -> {ret} {{ {body} }}")
        (self.traps if trap else self.success).append((fn, tuple(args)))

    def binary(self, st: str, op: str, a, b, *, ret: str | None = None, trap=False):
        fn = f"f{len(self.defs)}"
        self.add(fn, f"a: {st}, b: {st}", ret or st, f"a {op} b", (a, b), trap=trap)

    def unary(self, st: str, op: str, a, *, trap=False):
        fn = f"f{len(self.defs)}"
        self.add(fn, f"a: {st}", st, f"{op}a", (a,), trap=trap)


def make_table() -> _Table:
    table = _Table()
    # Stage-2 aggregate types shared by the conformance functions below.
    table.defs.extend((
        "struct Pair { a: int, b: int }",
        "struct Named { s: str, n: int }",
        "enum Shape { Dot, Line(int), Box { w: int, h: int } }",
        "struct Dropper { n: int\n mut fn drop() { if self.n > 0 { panic(\"drop\") } } }",
        "fn parity_res(x: int) -> int or str { if x > 0 { Ok(x) } else { Err(\"neg\") } }",
        "fn parity_try_res(x: int) -> int or str { let v = parity_res(x)?\n v + 1 }",
    ))
    for st, canon in SOURCE_TYPES:
        lo, hi = int_range(canon)
        bits = int_bits(canon)
        signed = not is_unsigned(canon)
        # Every width gets representative success cases.
        table.binary(st, "+", 3, 4)
        table.binary(st, "-", 7, 3)
        table.binary(st, "*", 6, 7)
        table.binary(st, "+%", hi, 1)
        table.binary(st, "-%", lo if signed else 0, 1)
        table.binary(st, "*%", hi, 2)
        table.binary(st, "/", -7 if signed else 7, 3)
        table.binary(st, "%", -7 if signed else 7, 3)
        table.binary(st, "&", 6, 3)
        table.binary(st, "|", 6, 3)
        table.binary(st, "^", 6, 3)
        table.binary(st, "<<", 1, bits - 2)
        table.binary(st, ">>", -5 if signed else 5, 1)
        table.unary(st, "~", 5)
        if signed:
            table.unary(st, "-", 5)
        # Comparisons: full op set on the two number families, representative on the rest.
        compares = ("==", "!=", "<", "<=", ">", ">=") if canon in ("i32", "u32") else ("==", "<")
        for op in compares:
            table.binary(st, op, 3, 4, ret="bool")
        # Checked traps for every width.
        table.binary(st, "+", hi, 1, trap=True)
        table.binary(st, "-", lo if signed else 0, 1, trap=True)
        table.binary(st, "*", hi, 2, trap=True)
        table.binary(st, "/", 5, 0, trap=True)
        table.binary(st, "%", 5, 0, trap=True)
        table.binary(st, "<<", 1, bits, trap=True)
        table.binary(st, ">>", 1, bits, trap=True)
        if signed:
            table.binary(st, "<<", 1, -1, trap=True)
            table.binary(st, ">>", 1, -1, trap=True)
            table.binary(st, "/", lo, -1, trap=True)
            table.binary(st, "%", lo, -1, trap=True)
            table.unary(st, "-", lo, trap=True)

    # Explicit casts wrap according to the destination width (not checked).
    for st, _canon in SOURCE_TYPES:
        for value in (300, -1):
            fn = f"cast_{st}_{len(table.defs)}"
            table.add(fn, "x: int", st, f"x as {st}", (value,))
    # Implicit word conversions are checked and must trap on overflow.
    table.add("narrow_usize_ok", "x: int", "usize", "x", (100,))
    table.add("narrow_usize_bad", "x: int", "usize", "x", (-1,), trap=True)
    table.add("narrow_int_bad", "x: usize", "int", "x", ((1 << 64) - 1,), trap=True)

    # Boolean logic and short-circuiting (including traps on the untaken side).
    for a in (False, True):
        for b in (False, True):
            tag = f"{int(a)}_{int(b)}"
            table.add(f"and_{tag}", "a: bool, b: bool", "bool", "a and b", (a, b))
            table.add(f"or_{tag}", "a: bool, b: bool", "bool", "a or b", (a, b))
            table.add(f"implies_{tag}", "a: bool, b: bool", "bool", "a implies b", (a, b))
            table.add(f"eqb_{tag}", "a: bool, b: bool", "bool", "a == b", (a, b))
    table.add("not_true", "a: bool", "bool", "not a", (True,))
    table.add("short_and_safe", "x: int", "bool", "x != 0 and 10 / x > 0", (0,))
    table.add("short_and_value", "x: int", "bool", "x != 0 and 10 / x > 0", (5,))
    table.add("short_or_safe", "x: int", "bool", "x == 0 or 10 / x > 0", (0,))
    table.add("short_and_trap", "x: int", "bool", "x != 0 and 10 / (x - 5) > 0", (5,), trap=True)

    # Control flow, compound assignment, recursion and integer boundary literals.
    table.add("loop_controls", "n: int", "int",
              "var s = 0\n for i in 0..n { if i == 3 { continue }\n if i > 7 { break }\n s += i }\n s", (12,))
    table.add("while_sum", "n: int", "int",
              "var i = 0\n var s = 0\n while i < n { i += 1\n if i % 2 == 0 { continue }\n s += i }\n s", (9,))
    table.add("if_expr", "x: int", "int", "if x > 0 { x * 2 } else { 0 - x }", (-7,))
    table.add("down_return", "x: int", "int", "if x > 0 { return 1 } else { return 2 }", (-1,))
    table.add("fact", "n: int", "int", "if n <= 1 { 1 } else { n * fact(n - 1) }", (6,))
    table.add("min_i64", "", "int", "-9223372036854775808", ())
    table.add("min_i8", "", "i8", "-128", ())
    for op, tag in (("+", "add"), ("-", "sub"), ("*", "mul"), ("/", "div"), ("%", "rem")):
        table.add(f"compound_{tag}", "flag: bool", "int",
                  f"var x = 10\n x {op}= if flag {{ x = 41\n 3 }} else {{ 1 }}\n x", (True,))

    # Deterministic random arithmetic/control-flow programs (wrapping-only => no traps).
    rng = random.Random(20261231)
    wrap_ops = ("+%", "-%", "*%", "&", "|", "^")

    def random_expr(depth):
        if depth <= 0 or rng.random() < 0.3:
            return rng.choice(["x", "y", str(rng.randint(-20, 20))])
        if rng.random() < 0.25:
            cmp_op = rng.choice(("==", "!=", "<", "<=", ">", ">="))
            return f"if x {cmp_op} y {{ {random_expr(depth - 1)} }} else {{ {random_expr(depth - 1)} }}"
        return f"({random_expr(depth - 1)} {rng.choice(wrap_ops)} {random_expr(depth - 1)})"

    for i in range(40):
        table.add(f"rnd_{i}", "x: int, y: int", "int", random_expr(3),
                  (rng.randint(-50, 50), rng.randint(-50, 50)))

    # Floating-point arithmetic/casts, scalar match, inclusive ranges and labelled loops.
    table.add("f64_check", "a: float, b: float", "int", "(a + b * 2.0 == 4.0) as int", (1.5, 1.25))
    table.add("f32_round", "x: int", "int", "x as f32 as int", (16777217,))
    table.add("f32_div", "a: f32, b: f32", "bool", "a / b > 0.0", (1.0, 0.0))
    table.add("f32_zero_div", "a: f32, b: f32", "bool", "(a / b) == (a / b)", (0.0, 0.0))
    table.add("float_to_int", "x: float", "int", "x as int", (-2.9,))
    table.add("float_to_int_bad", "x: float", "int", "x as int", (1e300,), trap=True)
    table.add("float_to_u8_bad", "x: float", "u8", "x as u8", (-0.5,), trap=True)
    table.add("match_literal", "x: int", "int", "match x { 0 => 5, _ => -1 }", (0,))
    table.add("match_range_bind", "x: int", "int",
              "match x { 1..=3 => 7, y if y > 10 => y, _ => -1 }", (11,))
    table.add("match_bool", "x: bool", "bool", "match x { true => false, false => true }", (True,))
    table.add("inclusive_u8", "hi: u8", "int",
              "var s = 0\n for i in (250 as u8)..=hi { s += i as int }\n s", (255,))
    table.add("inclusive_empty", "hi: u8", "int",
              "var s = 0\n for i in (250 as u8)..=hi { s += i as int }\n s", (249,))
    table.add("labelled_loops", "n: int", "int",
              "var s = 0\n outer: for i in 0..n { for j in 0..n { if j == 2 { continue outer }\n"
              " if i == 2 and j == 1 { break outer }\n s += 1 } }\n s", (4,))
    # Stage-1 scalar completeness: contracts, scalar inout, defer and numeric methods.
    table.defs.append("fn bumpv(mut x: int) -> int { x += 1\n x }")
    table.defs.append("fn use_bumpv() -> int { var n = 7\n let r = bumpv(mut n)\n r * 100 + n }")
    table.success.append(("use_bumpv", ()))
    table.defs.append("fn checked_add(a: int, b: int) -> int\n"
                      "  require a >= 0 and b >= 0\n"
                      "  ensure result == a + b\n"
                      "{ a + b }")
    table.success.append(("checked_add", (2, 3)))
    table.defs.append("fn qcheck(n: u8) -> int\n"
                      "  require forall i in 0..n: i <= n\n"
                      "{ n as int }")
    table.success.append(("qcheck", (4,)))
    table.add("defer_value", "x: int", "int", "var s = 0\n defer { s += 10 }\n s += x\n s", (3,))
    table.add("method_sqrt", "x: float", "int", "x.sqrt().round() as int", (9.0,))
    table.add("method_popcnt", "x: u8", "int", "x.popcnt() + x.clz()", (12,))
    table.add("method_nan", "", "bool", "(0.0 / 0.0).is_nan()", ())
    table.defs.append("fn panic_neg(x: int) -> int { if x < 0 { panic(\"neg\") }\n x }")
    table.traps.append(("panic_neg", (-1,)))
    table.defs.append("fn defer_panic_native(x: int) -> int { defer { panic(\"bye\") }\n x }")
    table.traps.append(("defer_panic_native", (1,)))
    # Stage-2 aggregates, option/result, text basics and ownership drops.
    table.add("agg_point", "x: int", "int", "let p = Pair { a: x, b: x + 2 }\n p.a * 10 + p.b", (3,))
    table.add("agg_mutate", "x: int", "int",
              "var p = Pair { a: x, b: 2 }\n p.a = 7\n p.b += p.a\n p.a * 100 + p.b", (3,))
    table.add("agg_tuple", "x: int", "int",
              "let t = (x, x + 1, (x + 2))\n let (a, b) = (t.0, t.1)\n a * 10 + b + t.2", (4,))
    table.add("agg_enum", "x: int", "int",
              "let s = if x > 0 { Shape.Line(x) } else { Shape.Box { w: 2, h: 3 } }\n"
              " match s { Dot => 0, Line(n) => n * 2, Box { w, h } => w * h }", (5,))
    table.add("agg_option", "x: int", "int",
              "let o: int? = if x > 0 { Some(x) } else { None }\n"
              " match o { Some(v) => v + 1, None => -1 }", (4,))
    table.add("agg_option_ops", "x: int", "int",
              "let o: int? = if x > 0 { Some(x) } else { None }\n"
              " (o ?? 7) + (o.is_some() as int) * 10 + (o.is_none() as int) * 100", (-2,))
    table.add("agg_result_try", "x: int", "int",
              "match parity_try_res(x) { Ok(v) => v, Err(e) => 0 - e.len as int }", (4,))
    table.add("agg_text", "x: int", "int",
              "let p = Named { s: \"hello\", n: x }\n p.s.len as int * 100 + p.n", (3,))
    table.add("agg_truth", "a: int, b: int", "bool",
              "Pair { a: a, b: b } == Pair { a: a, b: b }", (2, 3))
    table.add("agg_truth_false", "a: int, b: int", "bool",
              "(a, b) == (a, b + 1)", (2, 3))
    table.add("agg_text_eq", "", "bool", "\"abc\" == \"abc\" and \"abc\" != \"abd\"", ())
    table.add("agg_borrow_enum", "x: int", "int",
              "let e = Shape.Line(x)\n match e { Line(n) => n + 1, _ => 0 }", (4,))
    table.add("drop_safe_native", "x: int", "int", "let d = Dropper { n: 0 }\n x + 1", (4,))
    table.add("drop_local_native", "x: int", "int", "let d = Dropper { n: 1 }\n x", (4,), trap=True)
    table.add("drop_move_native", "x: int", "int",
              "let d = Dropper { n: 1 }\n let e = d\n e.n", (4,), trap=True)
    # Stage-3 collections, text, closures and function pointers.
    table.add("s3_vec_ops", "x: int", "int",
              "var v = [3, 1, 4]\n v.push(x)\n v.sort()\n v.reverse()\n v.pop()\n"
              " v.insert(1, 9)\n let r = v.remove(2)\n var s = 0\n for y in v { s += y }\n"
              " s * 100 + r", (5,))
    table.add("s3_vec_loop_mut", "x: int", "int",
              "var v = [1, 2, 3]\n for mut y in v { y += x }\n"
              " v[0] * 100 + v[1] * 10 + v[2]", (4,))
    table.add("s3_array_copy", "x: int", "int",
              "var a: [int; 3] = [4, 1, 3]\n var b = a\n b[0] = x\n a.swap(0, 2)\n"
              " a.sort()\n a[0] * 100 + b[0] * 10 + b[1] + a[2]", (9,))
    table.add("s3_array_fill", "x: int", "int",
              "var a: [int; 4] = [x; 4]\n a[2] += 5\n a.sum()", (2,))
    table.add("s3_slice_split", "x: int", "int",
              "var v = [1, 2, 3, 4, 5]\n let (a, b) = split_at(mut v, 2)\n a[0] = x\n"
              " b.swap(0, 1)\n a.len as int * 1000 + b.len as int * 100 + v[0] * 10 + v[3]", (7,))
    table.add("s3_map_ops", "x: int", "int",
              "var m: Map[str, int] = {\"a\": 1, \"b\": 2}\n m[\"a\"] += x\n"
              " m.insert(\"c\", 9)\n m.remove(\"b\")\n"
              " m.len as int * 1000 + m[\"a\"] * 10 + m[\"c\"]", (4,))
    table.add("s3_map_iter", "x: int", "int",
              "var m: Map[str, int] = {\"a\": x, \"b\": 2}\n"
              " for (k, mut v) in m { v *= 3 }\n m[\"a\"] + m[\"b\"]", (5,))
    table.add("s3_set_ops", "x: int", "int",
              "var s: Set[int] = {}\n s.insert(1)\n s.insert(x)\n s.insert(1)\n"
              " let had = s.contains(x)\n s.remove(1)\n"
              " s.len as int * 10 + (if had { 1 } else { 0 })", (3,))
    table.add("s3_text_ops", "s: str", "int",
              "let t = s.upper().reversed()\n t.len as int * 100 + (s.find(\"l\") ?? 0) as int * 10"
              " + s.count(\"l\") as int + (if s.starts_with(\"he\") { 1 } else { 0 })", ("hello",))
    table.add("s3_text_replace", "x: int", "int",
              "let s = \"a-b-c\"\n let r = s.replace(\"-\", \"--\")\n"
              " let parts = \"x,y,z\".split(\",\")\n let cap = \"hello\".capitalize()\n"
              " r.len as int * 1000 + parts.len as int * 100 + cap.len as int + x", (3,))
    table.add("s3_string_mut", "x: int", "int",
              "var s = \"ab\"\n s.push_str(\"cd\")\n s.push_byte('e')\n s.clear()\n"
              " s.push_str(\"xy\")\n s.len as int * 100 + x", (4,))
    table.add("s3_std_list", "x: int", "int",
              "let v = [5, 2, 8, 1]\n let a = v.filter(|y| y > x).map(|y| y * 2)\n"
              " let total = v.fold(0, |acc, y| acc + y)\n var u = v.clone()\n"
              " u.sort_by(|p, q| q - p)\n (if v.any(|y| y == 8) { 1000 } else { 0 })"
              " + (if v.all(|y| y > 0) { 100 } else { 0 }) + a.sum() + total + u[0]", (2,))
    table.add("s3_closure_capture", "x: int", "int",
              "let k = 3\n let f = |v: int| v * 2 + k\n f(x) + f(1)", (4,))
    table.add("s3_map_slot", "x: int", "int",
              "var m: Map[str, [int]] = {}\n m[\"a\"].push(x)\n m[\"a\"].push(2)\n"
              " var c: Map[int, int] = {}\n c[x] += 4\n m[\"a\"].len as int * 100 + m[\"a\"][0] + c[x]", (3,))
    table.add("s3_list_more", "x: int", "int",
              "let v = [3, 1, 2, 1, 3, x]\n let u = v.unique()\n let cs = v.chunks(2)\n"
              " let cnt = v.counts()\n let sorted = v.sorted()\n"
              " u.len as int * 1000 + cs.len as int * 100 + cnt[x] * 10 + sorted[0]", (4,))
    table.defs.append("fn s3_triple(x: int) -> int { x * 3 }")
    table.defs.append("fn s3_apply_twice(x: int, f: fn(int) -> int) -> int { f(f(x)) }")
    table.add("s3_fn_ptr", "x: int", "int",
              "let f: fn(int) -> int = s3_triple\n f(x) + s3_apply_twice(x, s3_triple)", (3,))
    table.defs.append("struct S3Box { v: int\n mut fn bump(n: int) { self.v += n }\n"
                      " fn get() -> int { self.v * 2 } }")
    table.add("s3_user_method", "x: int", "int",
              "var b = S3Box { v: x }\n b.bump(5)\n b.get() + b.v", (3,))
    table.add("s3_vec_index_trap", "x: int", "int", "let v = [1, 2]\n v[x]", (5,), trap=True)
    table.defs.append("fn s3_panic_dyn(x: int) -> int { panic(f\"boom {x}\") }")
    table.traps.append(("s3_panic_dyn", (3,)))
    # Stage-4 parallel loops/scopes, Mutex/lock, atomics, slice quantifiers, inout places,
    # closures with block returns, array value semantics and old() snapshots.
    table.add("s4_parallel_for", "x: int", "int",
              "var v: [int; 4] = [0; 4]\n parallel for i in 0..4 { v[i] = x + i as int }\n"
              " v[0] + v[1] + v[2] + v[3]", (5,))
    table.add("s4_parallel_scope", "x: int", "int",
              "var a = 0\n var b = 0\n parallel { spawn { a = x } spawn { b = x + 1 } }\n"
              " a * 10 + b", (4,))
    table.add("s4_mutex_lock", "x: int", "int",
              "let m = Mutex.new(1)\n parallel for i in 0..x { lock v = m { v += i } }\n"
              " m.into_inner()", (5,))
    table.add("s4_mutex_early", "x: int", "int",
              "var m = Mutex.new(x)\n for i in 0..3 { lock v = m { v += 1\n if i == 1 { break } } }\n"
              " m.into_inner()", (0,))
    table.add("s4_atomic", "x: int", "int",
              "let n = AtomicI64.new(5)\n let old = n.fetch_add(x)\n"
              " let b = AtomicBool.new(false)\n let s = b.swap(true)\n"
              " old * 100 + n.load() * 10 + (if s { 0 } else { 1 }) + (if b.load() { 0 } else { 2 })",
              (3,))
    table.defs.append("fn s4_sum_pos(a: Slice[int]) -> int\n require forall y in a: y > 0\n"
                      " ensure result >= 0\n{ var s = 0\n for y in a { s += y }\n s }")
    table.add("s4_quantifier", "x: int", "int",
              "var v = [x, x + 1, x + 2]\n s4_sum_pos(v.as_mut_slice())", (2,))
    table.defs.append("fn s4_bump(mut n: int) { n += 1 }")
    table.add("s4_inout_field", "x: int", "int",
              "var p = Pair { a: x, b: 2 }\n s4_bump(mut p.a)\n p.a * 10 + p.b", (3,))
    table.defs.append("fn s4_each(v: [int], f: fn(int) -> int) -> int { var s = 0\n"
                      " for y in v { s += f(y) }\n s }")
    table.add("s4_block_return", "x: int", "int",
              "var calls = 0\n let b = s4_each([1, 2, 3], |y| { calls += 1\n"
              " return y + calls })\n b * 10 + calls + x", (4,))
    table.add("s4_map_array_copy", "x: int", "int",
              "var m: Map[str, [int; 2]] = {}\n m[\"a\"] = [1, 2]\n m[\"b\"] = m[\"a\"]\n"
              " m[\"b\"][0] = x\n m[\"b\"][0] + m[\"a\"][0] + m[\"a\"][1]", (30,))
    table.defs.append("fn s4_push_checked(mut v: [int], x: int)\n"
                      " ensure v.len == old(v.len) + 1\n{ v.push(x) }")
    table.add("s4_old_snapshot", "x: int", "int",
              "var v = [4]\n s4_push_checked(mut v, x)\n v[0] * 10 + v[1]", (9,))
    table.defs.append("struct S4Inner { n: int\n mut fn inc() { self.n += 1 } }")
    table.defs.append("struct S4Outer { c: S4Inner }")
    table.add("s4_nested_method", "x: int", "int",
              "var o = S4Outer { c: S4Inner { n: x } }\n o.c.inc()\n o.c.n", (3,))
    # Stage-5 consistency regressions: f32 constants/literals, fixed-array places, mutable
    # closure captures, nested locks and fixed-array contracts.
    table.defs.append("const S5_X: f32 = 16777216.0")
    table.defs.append("const S5_Y: f32 = 16777217.0")
    table.defs.append("const S5_SAME: bool = S5_X == S5_Y")
    table.defs.append("const S5_EXPR: f32 = (16777216.0 + 1.0) - 16777216.0")
    table.add("s5_f32_consts", "x: int", "int",
              "let a: f32 = 16777216.0\n let b: f32 = 16777217.0\n let d: f32 = 1.0\n"
              " let e = (a + d) - a\n"
              " (if S5_SAME and a == b { 1 } else { 0 }) * 100 + S5_EXPR as int * 10"
              " + e as int + x", (5,))
    table.add("s5_split_fixed", "x: int", "int",
              "var a: [int; 4] = [1, 2, 3, 4]\n let (l, r) = split_at(mut a, 2)\n"
              " l[0] = x\n r[0] = x + 1\n a[0] * 10 + a[2]", (9,))
    table.defs.append("struct S5H { arr: [int; 3] }")
    table.add("s5_sort_field", "x: int", "int",
              "var h = S5H { arr: [3, 1, 2] }\n h.arr.sort()\n h.arr[0] + x", (1,))
    table.add("s5_slice_field", "x: int", "int",
              "var h = S5H { arr: [3, 1, 2] }\n let s = h.arr.as_mut_slice()\n"
              " s[0] = x\n h.arr[0]", (9,))
    table.add("s5_sort_tuple", "x: int", "int",
              "var t: ([int; 3], int) = ([3, 1, 2], 0)\n t.0.sort()\n t.0[0] + x", (1,))
    table.add("s5_sort_direct", "x: int", "int",
              "var a: [int; 3] = [3, 1, 2]\n a.sort_by(|p, q| p - q)\n a[0] + x", (1,))
    table.defs.append("struct S5S { x: int }")
    table.add("s5_closure_struct", "x: int", "int",
              "var h = S5S { x: x }\n var v = [3, 1, 2]\n"
              " v.sort_by(|p, q| { h.x += 1\n p - q })\n"
              " h.x * 100 + v[0] * 10 + v[2]", (1,))
    table.defs.append("struct S5C { n: int, v: [int]\n mut fn inc() { self.n += 1\n"
                      " self.v.push(1) } }")
    table.add("s5_closure_field", "x: int", "int",
              "var h = S5C { n: x, v: [] }\n var v = [3, 1, 2]\n"
              " v.sort_by(|p, q| { h.inc()\n p - q })\n"
              " h.n * 1000 + h.v.len as int * 100 + v[0] * 10 + v[2]", (1,))
    table.add("s5_closure_fixed_array", "x: int", "int",
              "var cap: [int; 3] = [0; 3]\n var v = [3, 1, 2]\n"
              " v.sort_by(|p, q| { cap[0] += 1\n cap[2] = cap[0]\n p - q })\n"
              " cap[0] * 100 + cap[2] * 10 + v[0] + x", (1,))
    table.add("s5_closure_owned_reassign", "x: int", "int",
              "var w = [1, 2]\n var v = [3, 1, 2]\n"
              " v.sort_by(|p, q| { w = [p, q]\n p - q })\n"
              " w[0] * 1000 + w[1] * 100 + v[0] * 10 + v[2] + x", (1,))
    table.defs.append("fn s5_borrowed_capture(mut v: [int]) -> int {"
                      " var arr = [3, 1, 2]\n"
                      " arr.sort_by(|p, q| { v[0] = v[0] + 1\n p - q })\n"
                      " v[0] * 100 + arr[0] * 10 + arr[2] }")
    table.add("s5_closure_borrowed_capture", "x: int", "int",
              "var v = [x]\n s5_borrowed_capture(mut v) * 100 + v.len as int", (9,))
    table.defs.append("fn s5_put(mut v: [int; 4])\n ensure v[0] == old(v[0]) + 1"
                      " and v.len == old(v.len)\n{ let (l, r) = split_at(mut v, 2)\n"
                      " l[0] += 1\n let _z = r.len }")
    table.add("s5_ensure_fixed", "x: int", "int",
              "var a: [int; 4] = [1, 2, 3, 4]\n s5_put(mut a)\n a[0] * 10 + a[1] + x", (3,))
    table.defs.append("struct S5M { m: Mutex[int]\n mut fn outer() -> int {"
                      " lock q = self.m { return self.inner() } }\n"
                      " fn inner() -> int { lock q = self.m { return 1 } } }")
    table.add("s5_mutex_twice", "x: int", "int",
              "var a = S5M { m: Mutex.new(x) }\n a.outer()", (1,), trap=True)
    return table


def _ast(typed, fn, args):
    try:
        return ("ok", Interpreter(typed).call_function(fn, list(args)))
    except (KaeloRuntimeError, ContractViolation) as exc:
        return ("trap", str(exc))


def _mir(program, fn, args):
    try:
        return ("ok", run(program, fn, list(args)))
    except MirFuelExhausted as exc:
        return ("fuel", str(exc))
    except MirTrap as exc:
        return ("trap", str(exc))


def _same_value(left, right):
    return type(left) is type(right) and left == right


# Functions in the conformance table that intentionally still take the AST fallback path.
# Every other table function must be emitted through the MIR pilot, so a feature cannot
# silently pass this table on the AST path after losing MIR coverage.
KNOWN_PILOT_FALLBACKS = frozenset({
    "agg_truth", "agg_truth_false", "defer_panic_native", "defer_value",
    "implies_0_0", "implies_0_1", "implies_1_0", "implies_1_1", "method_popcnt",
    "s3_array_copy", "s3_array_fill", "s3_list_more", "s3_map_iter", "s3_map_ops",
    "s3_map_slot", "s3_set_ops", "s3_std_list", "s3_string_mut", "s3_text_ops",
    "s3_text_replace", "s3_vec_ops", "s4_atomic", "s4_map_array_copy",
    "s4_mutex_early", "s4_mutex_lock", "s4_parallel_for", "s4_parallel_scope",
    "s5_closure_field", "s5_closure_fixed_array", "s5_closure_owned_reassign",
    "s5_closure_struct", "s5_mutex_twice",
})


def _normal_stop(text: str) -> str:
    return text.replace("i64", "int")


class MirParity(unittest.TestCase):
    def test_three_way_conformance_table(self):
        table = make_table()
        success_lines = "\n".join(
            f"    print({fn}({', '.join(_arg(a) for a in args)}))" for fn, args in table.success
        )
        trap_lines = "\n".join(
            f'    if which == "{i}" {{ print({fn}({", ".join(_arg(a) for a in args)})) }}'
            for i, (fn, args) in enumerate(table.traps)
        )
        source = "\n".join(table.defs) + f'''
fn main() {{
  let args = env.args()
  if args.len == 0 {{
{success_lines}
  }} else {{
    let which = args[0]
{trap_lines}
  }}
}}
'''
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        from codegen import generate
        from core.config import BuildConfig
        from core.layout import host_target
        from tools.compile import plan_contracts
        target = host_target() or ("win64" if os.name == "nt" else "linux64")
        pilot_cfg = BuildConfig(target=target, profile="release", checked=True, clang_flags=(), mir_pilot=True)
        pilot_plan, _doubts, _calls = plan_contracts(typed, "exe", False, False, pilot_cfg)
        _pilot_text, pilot_wrong, pilot = generate(typed, pilot_cfg, contract_plan=pilot_plan)
        self.assertEqual([], pilot_wrong)
        table_fns = {fn for fn, _ in (*table.success, *table.traps)}
        fallback = {fn for fn in table_fns if pilot.pilot.get(fn) != "mir"}
        self.assertLessEqual(fallback, KNOWN_PILOT_FALLBACKS, sorted(fallback - KNOWN_PILOT_FALLBACKS))
        program = lower_program(typed, [fn for fn, _ in (*table.success, *table.traps)])
        expected_lines, failures = [], []
        for fn, args in table.success:
            a, m = _ast(typed, fn, args), _mir(program, fn, args)
            if a[0] != "ok" or m[0] != "ok" or not _same_value(a[1], m[1]):
                failures.append(f"success {fn}{args}: AST={a} MIR={m}")
                continue
            expected_lines.append(_printed(a[1]))
        for fn, args in table.traps:
            a, m = _ast(typed, fn, args), _mir(program, fn, args)
            if a[0] != "trap" or m[0] != "trap":
                failures.append(f"trap {fn}{args}: AST={a} MIR={m}")
        self.assertEqual([], failures)

        with tempfile.TemporaryDirectory(prefix="kaelo-mir-parity-") as tmp:
            source_path = Path(tmp) / "parity.klo"
            source_path.write_text(source, encoding="utf-8", newline="\n")
            exe_ext = ".exe" if os.name == "nt" else ".out"
            for profile, flags in (("debug", ("--debug",)), ("release", ())):
                exe = Path(tmp) / f"parity_{profile}{exe_ext}"
                built = kaelo("build", source_path, "-o", exe, *flags)
                self.assertEqual(built.returncode, 0, built.stdout[-2000:] + built.stderr[-2000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=120)
                self.assertEqual(ran.returncode, 0, f"{profile}: {ran.stdout} {ran.stderr}")
                self.assertEqual(expected_lines, ran.stdout.splitlines(), profile)
                exe_errors = []

                def run_trap(i):
                    done = subprocess.run([str(exe), str(i)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                    stderr = done.stderr.strip()
                    if (done.returncode != 101 or not stderr.startswith("stopped: ") or " at parity.klo:" not in stderr):
                        exe_errors.append(
                            f"{profile} trap#{i} returned {done.returncode}: got {stderr or done.stdout!r}")
                with ThreadPoolExecutor(max_workers=min(8, max(1, len(table.traps)))) as pool:
                    list(pool.map(run_trap, range(len(table.traps))))
                self.assertEqual([], exe_errors)

    def test_verifier_instruction_type_matrix(self):
        from mir import (
            Binary, Block, Branch, Call, Cast, Compare, Const, Copy, Intrinsic, Jump, Local,
            MirFunction, MirProgram, MirVerifyError, Return, Trap, Unary, verify_program,
        )

        def block_fn(name, locals_, instructions, terminator, *, ret="i64", params=(), blocks=None):
            body = blocks or (Block("entry", tuple(instructions), terminator),)
            return MirFunction(name, tuple(params), ret, tuple(locals_), tuple(body), "entry")

        i64a = Local(0, "a", "i64", kind="param")
        i64b = Local(1, "b", "i64", kind="param")
        flag = Local(2, "p", "bool", kind="param")
        ri = Local(3, "ri", "i64")
        rb = Local(4, "rb", "bool")
        u8 = Local(5, "u", "u8")
        ri_join = Local(6, "ri_join", "i64", mutable=True)
        locals4 = (i64a, i64b, flag, ri, rb)
        g = MirFunction("g", (0, 1), "i64", (i64a, i64b), (Block("entry", (), Return(0)),), "entry")
        valid = [
            MirProgram((block_fn("const", (ri,), (Const(3, 7, "i64"),), Return(3)),)),
            MirProgram((block_fn("copy", (i64a, ri), (Copy(3, 0),), Return(3), params=(0,)),)),
            MirProgram((block_fn("binary", (i64a, i64b, ri), (Binary(3, "+", 0, 1, "i64"),), Return(3), params=(0, 1)),)),
            MirProgram((block_fn("unary", (flag, rb), (Unary(4, "not", 2, "bool"),), Return(4), ret="bool", params=(2,)),)),
            MirProgram((block_fn("compare", (i64a, i64b, rb), (Compare(4, "<", 0, 1, "i64"),), Return(4), ret="bool", params=(0, 1)),)),
            MirProgram((block_fn("cast", (i64a, u8), (Cast(5, 0, "i64", "u8", False),), Return(5), ret="u8", params=(0,)),)),
            MirProgram((block_fn("call", (i64a, i64b, ri), (Call(3, "g", (0, 1), "i64"),), Return(3), params=(0, 1)), g)),
            MirProgram((MirFunction(
                "branch", (0, 1, 2), "i64", (i64a, i64b, flag, ri_join),
                (Block("entry", (), Branch(2, "yes", "no")),
                 Block("yes", (Copy(6, 0),), Return(6)),
                 Block("no", (Copy(6, 1),), Return(6))), "entry",
            ),)),
            MirProgram((block_fn("jump", (), (), Jump("next"), ret=None, blocks=(
                Block("entry", (), Jump("next")), Block("next", (), Return(None)),
            )),)),
            MirProgram((block_fn("const_f64", (Local(3, "d", "f64"),), (Const(3, 1.5, "f64"),), Return(3), ret="f64"),)),
            MirProgram((block_fn("const_f32", (Local(3, "d", "f32"),), (Const(3, 0.5, "f32"),), Return(3), ret="f32"),)),
            MirProgram((block_fn("binary_f64", (Local(0, "a", "f64", kind="param"), Local(1, "b", "f64", kind="param"),
                                                Local(3, "d", "f64")),
                                 (Binary(3, "/", 0, 1, "f64"),), Return(3), ret="f64", params=(0, 1)),)),
            MirProgram((block_fn("unary_f32", (Local(0, "a", "f32", kind="param"), Local(3, "d", "f32")),
                                 (Unary(3, "-", 0, "f32"),), Return(3), ret="f32", params=(0,)),)),
            MirProgram((block_fn("compare_f64", (Local(0, "a", "f64", kind="param"), Local(1, "b", "f64", kind="param"),
                                                  Local(2, "r", "bool")),
                                 (Compare(2, "<", 0, 1, "f64"),), Return(2), ret="bool", params=(0, 1)),)),
            MirProgram((block_fn("cast_to_f32", (Local(0, "a", "i64", kind="param"), Local(3, "d", "f32")),
                                 (Cast(3, 0, "i64", "f32", False),), Return(3), ret="f32", params=(0,)),)),
            MirProgram((block_fn("cast_from_f64", (Local(0, "a", "f64", kind="param"), Local(3, "d", "i64")),
                                 (Cast(3, 0, "f64", "i64", False),), Return(3), ret="i64", params=(0,)),)),
            MirProgram((block_fn("trap", (), (), Trap("stop"), ret=None),)),
            MirProgram((block_fn("intrinsic_abs", (Local(0, "a", "i64", kind="param"), Local(3, "d", "i64")),
                                 (Intrinsic(3, "abs", (0,), "i64", "i64"),), Return(3), params=(0,)),)),
            MirProgram((block_fn("intrinsic_nan", (Local(0, "a", "f64", kind="param"), Local(3, "d", "bool")),
                                 (Intrinsic(3, "is_nan", (0,), "f64", "bool"),), Return(3), ret="bool", params=(0,)),)),
            MirProgram((block_fn("mutable_param", (Local(0, "x", "i64", mutable=True, kind="param"), Local(1, "t", "i64")),
                                 (Const(1, 5, "i64"), Copy(0, 1)), Return(0), params=(0,)),)),
            MirProgram((
                MirFunction("bumpm", (0,), "i64",
                            (Local(0, "x", "i64", mutable=True, kind="param"), Local(1, "t", "i64")),
                            (Block("entry", (Const(1, 1, "i64"), Binary(0, "+", 0, 1, "i64")), Return(0)),), "entry"),
                MirFunction("call_bumpm", (0,), "i64",
                            (Local(0, "a", "i64", mutable=True, kind="param"), Local(1, "r", "i64")),
                            (Block("entry", (Call(1, "bumpm", (0,), "i64", ((0, 0),)),), Return(1)),), "entry"),
            )),
            MirProgram((MirFunction(
                "mutable_join", (), "i64", (Local(0, "x", "i64", mutable=True), Local(1, "t", "i64")),
                (Block("entry", (Const(0, 1, "i64"), Const(1, 2, "i64"), Copy(0, 1)), Return(0)),), "entry",
            ),)),
        ]
        for program in valid:
            verify_program(program)

        invalid = [
            MirProgram((block_fn("const_range", (ri,), (Const(3, 1 << 63, "i64"),), Return(3)),)),
            MirProgram((block_fn("const_bool", (ri,), (Const(3, True, "i64"),), Return(3)),)),
            MirProgram((block_fn("copy_type", locals4, (Copy(3, 2),), Return(3), params=(0, 1, 2)),)),
            MirProgram((block_fn("binary_op", locals4, (Binary(3, "**", 0, 1, "i64"),), Return(3), params=(0, 1, 2)),)),
            MirProgram((block_fn("binary_bool", locals4, (Binary(4, "+", 0, 1, "bool"),), Return(4), ret="bool", params=(0, 1, 2)),)),
            MirProgram((block_fn("binary_operand", locals4, (Binary(3, "+", 0, 2, "i64"),), Return(3), params=(0, 1, 2)),)),
            MirProgram((block_fn("unary_not_int", locals4, (Unary(3, "not", 0, "i64"),), Return(3), params=(0, 1, 2)),)),
            MirProgram((block_fn("unary_minus_bool", locals4, (Unary(4, "-", 2, "bool"),), Return(4), ret="bool", params=(0, 1, 2)),)),
            MirProgram((block_fn("compare_dest", locals4, (Compare(3, "<", 0, 1, "i64"),), Return(3), params=(0, 1, 2)),)),
            MirProgram((block_fn("compare_operand", locals4, (Compare(4, "<", 0, 2, "i64"),), Return(4), ret="bool", params=(0, 1, 2)),)),
            MirProgram((block_fn("cast_bool", locals4 + (u8,), (Cast(5, 2, "bool", "u8", False),), Return(5), ret="u8", params=(0, 1, 2)),)),
            MirProgram((block_fn("call_unknown", locals4, (Call(3, "missing", (0,), "i64"),), Return(3), params=(0, 1, 2)), g)),
            MirProgram((block_fn("call_arity", locals4, (Call(3, "g", (0,), "i64"),), Return(3), params=(0, 1, 2)), g)),
            MirProgram((block_fn("call_type", locals4, (Call(3, "g", (0, 2), "i64"),), Return(3), params=(0, 1, 2)), g)),
            MirProgram((block_fn("call_return", locals4, (Call(3, "g", (0, 1), "u8"),), Return(3), params=(0, 1, 2)), g)),
            MirProgram((block_fn("jump_missing", (), (), Jump("missing"), ret=None),)),
            MirProgram((block_fn("branch_type", locals4, (), Branch(0, "entry", "entry"), params=(0, 1, 2)),)),
            MirProgram((block_fn("return_type", locals4, (Copy(3, 0),), Return(2), params=(0, 1, 2)),)),
            MirProgram((MirFunction(
                "uninitialized", (2,), "i64",
                (i64a, i64b, flag, ri, Local(6, "t", "i64")),
                (Block("entry", (), Branch(2, "yes", "no")),
                 Block("yes", (Const(6, 1, "i64"),), Jump("join")),
                 Block("no", (), Jump("join")),
                 Block("join", (), Return(6))), "entry",
            ),)),
            MirProgram((MirFunction(
                "duplicate_block", (), None, (),
                (Block("entry", (), Return(None)), Block("entry", (), Return(None))), "entry",
            ),)),
            MirProgram((block_fn("const_float_type", (Local(3, "d", "f64"),), (Const(3, 1, "f64"),), Return(3), ret="f64"),)),
            MirProgram((block_fn("const_f32_range", (Local(3, "d", "f32"),), (Const(3, 3.5e38, "f32"),), Return(3), ret="f32"),)),
            MirProgram((block_fn("const_f64_nan", (Local(3, "d", "f64"),), (Const(3, float("nan"), "f64"),), Return(3), ret="f64"),)),
            MirProgram((block_fn("binary_f64_op", (Local(0, "a", "f64", kind="param"), Local(1, "b", "f64", kind="param"),
                                                  Local(3, "d", "f64")),
                                 (Binary(3, "&", 0, 1, "f64"),), Return(3), ret="f64", params=(0, 1)),)),
            MirProgram((block_fn("binary_f64_dest", (Local(0, "a", "f64", kind="param"), Local(1, "b", "f64", kind="param"),
                                                     Local(3, "d", "i64")),
                                 (Binary(3, "+", 0, 1, "f64"),), Return(3), ret="i64", params=(0, 1)),)),
            MirProgram((block_fn("unary_f32_tilde", (Local(0, "a", "f32", kind="param"), Local(3, "d", "f32")),
                                 (Unary(3, "~", 0, "f32"),), Return(3), ret="f32", params=(0,)),)),
            MirProgram((block_fn("cast_float_checked", (Local(0, "a", "f64", kind="param"), Local(3, "d", "i64")),
                                 (Cast(3, 0, "f64", "i64", True),), Return(3), ret="i64", params=(0,)),)),
            MirProgram((block_fn("trap_empty", (), (), Trap(""), ret=None),)),
            MirProgram((block_fn("intrinsic_unknown", (Local(0, "a", "i64", kind="param"), Local(3, "d", "i64")),
                                 (Intrinsic(3, "nope", (0,), "i64", "i64"),), Return(3), params=(0,)),)),
            MirProgram((block_fn("intrinsic_result", (Local(0, "a", "f64", kind="param"), Local(3, "d", "f64")),
                                 (Intrinsic(3, "is_nan", (0,), "f64", "f64"),), Return(3), ret="f64", params=(0,)),)),
            MirProgram((block_fn("intrinsic_arg_type", (Local(0, "a", "i64", kind="param"), Local(3, "d", "f64")),
                                 (Intrinsic(3, "abs", (0,), "f64", "f64"),), Return(3), ret="f64", params=(0,)),)),
            MirProgram((block_fn("immutable_twice", (Local(0, "x", "i64"), Local(1, "t", "i64")),
                                 (Const(0, 1, "i64"), Const(1, 2, "i64"), Copy(0, 1)), Return(0)),)),
            MirProgram((
                MirFunction("bumpm", (0,), "i64",
                            (Local(0, "x", "i64", mutable=True, kind="param"), Local(1, "t", "i64")),
                            (Block("entry", (Const(1, 1, "i64"), Binary(0, "+", 0, 1, "i64")), Return(0)),), "entry"),
                MirFunction("call_missing_inout", (0,), "i64",
                            (Local(0, "a", "i64", mutable=True, kind="param"), Local(1, "r", "i64")),
                            (Block("entry", (Call(1, "bumpm", (0,), "i64"),), Return(1)),), "entry"),
            )),
            MirProgram((block_fn(
                "call_extra_inout",
                (Local(0, "a", "i64", mutable=True, kind="param"), Local(1, "b", "i64", kind="param"), Local(2, "r", "i64")),
                (Call(2, "g", (0, 1), "i64", ((0, 0),)),), Return(2), params=(0, 1)), g)),
            MirProgram((
                MirFunction("bumpm", (0,), "i64",
                            (Local(0, "x", "i64", mutable=True, kind="param"), Local(1, "t", "i64")),
                            (Block("entry", (Const(1, 1, "i64"), Binary(0, "+", 0, 1, "i64")), Return(0)),), "entry"),
                MirFunction("call_immutable_target", (0,), "i64",
                            (Local(0, "a", "i64", kind="param"), Local(1, "r", "i64")),
                            (Block("entry", (Call(1, "bumpm", (0,), "i64", ((0, 0),)),), Return(1)),), "entry"),
            )),
            MirProgram((
                MirFunction("bumpm", (0,), "i64",
                            (Local(0, "x", "i64", mutable=True, kind="param"), Local(1, "t", "i64")),
                            (Block("entry", (Const(1, 1, "i64"), Binary(0, "+", 0, 1, "i64")), Return(0)),), "entry"),
                MirFunction("call_duplicate_inout", (0,), "i64",
                            (Local(0, "a", "i64", mutable=True, kind="param"), Local(1, "r", "i64")),
                            (Block("entry", (Call(1, "bumpm", (0,), "i64", ((0, 0), (0, 0))),), Return(1)),), "entry"),
            )),
        ]
        for index, program in enumerate(invalid):
            with self.subTest(index=index):
                with self.assertRaises(MirVerifyError):
                    verify_program(program)


    def test_verifier_aggregate_instruction_matrix(self):
        from mir import (
            Block, Const, Drop, EnumDef, EnumTest, Forget, GetField, GetTuple,
            GetVariantField, Local, MakeEnum, MakeStruct, MakeTuple, MirFunction, MirProgram,
            MirVerifyError, Move, ReleaseVariant, Return, StructDef, TextConvert, TextEqual,
            TextLength, verify_program,
        )

        sdef = StructDef("S", (("x", "i64"), ("y", "i64")))
        odef = StructDef("O", (("n", "i64"),), drop="O__drop")
        edef = EnumDef("E", (("A", ()), ("B", ("i64",))))
        oedef = EnumDef("OE", (("Nil", ()), ("One", ("O",))))
        wdef = StructDef("W", (("o", "O"),))
        owning = frozenset({"OE", "W"})

        def fn(name, locals_, instructions, term, *, ret="i64", params=(), structs=(), enums=(), own=()):
            return MirFunction(name, tuple(params), ret, tuple(locals_),
                               (Block("entry", tuple(instructions), term),), "entry")

        def prog(f, structs=(), enums=(), own=()):
            return MirProgram((f,), structs, enums, frozenset(own))

        x = Local(0, "x", "i64")
        y = Local(1, "y", "i64")
        b = Local(2, "b", "bool")
        st = Local(2, "s", "S")
        out = Local(3, "out", "i64")
        valid = [
            prog(fn("struct", (x, y, st, out),
                     (Const(0, 3, "i64"), Const(1, 4, "i64"), MakeStruct(2, "S", (0, 1)),
                      GetField(3, 2, "S", 1)), Return(3), structs=(sdef,)), structs=(sdef,)),
            prog(fn("enum", (Local(0, "v", "i64"), Local(1, "e", "E"), Local(2, "t", "bool"), Local(3, "out", "i64")),
                     (Const(0, 5, "i64"), MakeEnum(1, "E", 1, (0,)), EnumTest(2, 1, "E", 1),
                      GetVariantField(3, 1, "E", 1, 0)), Return(3), enums=(edef,)), enums=(edef,)),
            prog(fn("tuple", (x, Local(1, "t", "(i64, i64)"), out),
                     (Const(0, 7, "i64"), MakeTuple(1, "(i64, i64)", (0, 0)), GetTuple(3, 1, 0)),
                     Return(3)), structs=()),
            prog(fn("text", (Local(0, "s", "Str"), Local(1, "str", "String"),
                             Local(2, "ln", "usize"), Local(3, "eq", "bool")),
                     (Const(0, "hi", "Str"), TextConvert(1, 0, "Str", "String"),
                      TextLength(2, 1, "String"), TextEqual(3, 0, 1)), Return(3), ret="bool")),
            prog(fn("owned", (Local(0, "n", "i64"), Local(1, "a", "O", owned=True),
                              Local(2, "b", "O", owned=True)),
                     (Const(0, 1, "i64"), MakeStruct(1, "O", (0,)), Move(2, 1), Drop(2)),
                     Return(None), ret=None, structs=(odef,)), structs=(odef,)),
            prog(fn("release", (Local(0, "n", "i64"), Local(1, "o", "O", owned=True),
                                Local(2, "e", "OE", owned=True)),
                     (Const(0, 1, "i64"), MakeStruct(1, "O", (0,)),
                      MakeEnum(2, "OE", 1, (1,)), ReleaseVariant(2, "OE", 1, ())),
                     Return(None), ret=None, structs=(odef,), enums=(oedef,), own=owning),
                 structs=(odef,), enums=(oedef,), own=owning),
            prog(fn("forget", (Local(0, "n", "i64"), Local(1, "o", "O", owned=True)),
                     (Const(0, 1, "i64"), MakeStruct(1, "O", (0,)), Forget(1)),
                     Return(None), ret=None, structs=(odef,)), structs=(odef,)),
            prog(fn("nested_owned", (Local(0, "n", "i64"), Local(1, "o", "O", owned=True),
                                     Local(2, "w", "W", owned=True)),
                     (Const(0, 1, "i64"), MakeStruct(1, "O", (0,)),
                      MakeStruct(2, "W", (1,)), Drop(2)),
                     Return(None), ret=None, structs=(odef, wdef)), structs=(odef, wdef), own=owning),
        ]
        for program in valid:
            verify_program(program)

        def bad(name, locals_, instructions, term, **kw):
            return prog(fn(name, locals_, instructions, term, **kw), structs=kw.get("structs", ()),
                       enums=kw.get("enums", ()), own=kw.get("own", ()))

        invalid = [
            # struct constructors / extractors
            bad("struct_unknown", (x, st), (Const(0, 1, "i64"), MakeStruct(1, "Nope", (0,))), Return(3)),
            bad("struct_arity", (x, st), (Const(0, 1, "i64"), MakeStruct(1, "S", (0,))), Return(3), structs=(sdef,)),
            bad("struct_field_type", (x, st), (Const(0, 1, "i64"), MakeStruct(1, "S", (0, 0))), Return(3), structs=(sdef,)),
            bad("struct_owned_arg", (x, Local(1, "o", "O")), (Const(0, 1, "i64"), MakeStruct(1, "O", (0,))), Return(0), structs=(odef,)),
            bad("struct_owned_dest", (x, Local(1, "o", "O", owned=False)), (Const(0, 1, "i64"), MakeStruct(1, "O", (0,))), Return(0), structs=(odef,)),
            bad("struct_owned_field_arg", (Local(0, "o", "O"), Local(1, "w", "W", owned=True)),
                (MakeStruct(1, "W", (0,)),), Return(None), ret=None, params=(0,), structs=(odef, wdef), own=owning),
            bad("field_unknown", (st, x), (MakeStruct(0, "S", (1, 1)), GetField(2, 0, "S", 2)), Return(2), structs=(sdef,)),
            bad("field_not_struct", (x, out), (Const(0, 1, "i64"), GetField(3, 0, "i64", 0)), Return(3)),
            bad("field_dest_type", (st, b), (MakeStruct(0, "S", (1, 1)), GetField(2, 0, "S", 0)), Return(2), structs=(sdef,)),
            # enums / variant access
            bad("enum_unknown", (x, Local(1, "e", "E")), (Const(0, 1, "i64"), MakeEnum(1, "Nope", 0, ())), Return(0)),
            bad("enum_variant", (x, Local(1, "e", "E")), (Const(0, 1, "i64"), MakeEnum(1, "E", 2, ())), Return(0), enums=(edef,)),
            bad("enum_arity", (x, Local(1, "e", "E")), (Const(0, 1, "i64"), MakeEnum(1, "E", 1, ())), Return(0), enums=(edef,)),
            bad("enum_arg_type", (x, Local(1, "e", "E")), (Const(0, 1, "i64"), MakeEnum(1, "E", 1, (0, 0))), Return(0), enums=(edef,)),
            bad("enumtest_type", (x, Local(1, "e", "E"), b), (MakeEnum(1, "E", 0, ()), EnumTest(2, 1, "E", 0)), Return(2), enums=(edef,)),
            bad("enumtest_variant", (x, Local(1, "e", "E"), b), (MakeEnum(1, "E", 0, ()), EnumTest(2, 1, "E", 5)), Return(2), enums=(edef,)),
            bad("variantfield_index", (x, Local(1, "e", "E"), out), (MakeEnum(1, "E", 0, ()), GetVariantField(3, 1, "E", 1, 1)), Return(3), enums=(edef,)),
            bad("variantfield_variant", (x, Local(1, "e", "E"), out), (MakeEnum(1, "E", 0, ()), GetVariantField(3, 1, "E", 9, 0)), Return(3), enums=(edef,)),
            bad("variantfield_type", (x, Local(1, "e", "E"), b), (MakeEnum(1, "E", 0, ()), GetVariantField(2, 1, "E", 0, 0)), Return(2), enums=(edef,)),
            # tuples
            bad("tuple_type", (x, Local(1, "t", "(i64, i64)")), (Const(0, 1, "i64"), MakeTuple(1, "(i64, i64)", (0,))), Return(0)),
            bad("tuple_non_tuple", (x, Local(1, "t", "i64")), (Const(0, 1, "i64"), MakeTuple(1, "i64", (0,))), Return(0)),
            bad("tuple_index", (x, Local(1, "t", "(i64, i64)"), out), (Const(0, 1, "i64"), MakeTuple(1, "(i64, i64)", (0, 0)), GetTuple(3, 1, 2)), Return(3)),
            bad("tupfield_not_tuple", (x, out), (Const(0, 1, "i64"), GetTuple(3, 0, 0)), Return(3)),
            # ownership / drop / move
            bad("drop_not_owned", (x,), (Const(0, 1, "i64"), Drop(0)), Return(0)),
            bad("forget_not_owned", (x,), (Const(0, 1, "i64"), Forget(0)), Return(0)),
            bad("release_nonowned", (Local(0, "e", "OE"),), (MakeEnum(0, "OE", 0, ()), ReleaseVariant(0, "OE", 0, ())), Return(None), ret=None, enums=(oedef,), own=owning),
            bad("release_keep", (Local(0, "e", "OE", owned=True),), (MakeEnum(0, "OE", 0, ()), ReleaseVariant(0, "OE", 0, (0, 0))), Return(None), ret=None, enums=(oedef,), own=owning),
            bad("release_bad_variant", (Local(0, "e", "OE", owned=True),), (MakeEnum(0, "OE", 0, ()), ReleaseVariant(0, "OE", 3, ())), Return(None), ret=None, enums=(oedef,), own=owning),
            bad("move_then_read", (x, y), (Const(0, 1, "i64"), Move(1, 0)), Return(0)),
            bad("owned_nonowned_type", (Local(0, "x", "i64", owned=True),), (Const(0, 1, "i64"),), Return(0)),
            # text instructions
            bad("textlen_nontext", (x, Local(1, "n", "usize")), (Const(0, 1, "i64"), TextLength(1, 0, "i64")), Return(0)),
            bad("textlen_dest", (Local(0, "s", "Str"), x), (Const(0, "a", "Str"), TextLength(1, 0, "Str")), Return(1)),
            bad("texteq_nontext", (x, b), (Const(0, 1, "i64"), TextEqual(2, 0, 0)), Return(2), ret="bool"),
            bad("textconvert_pair", (Local(0, "s", "Str"), x), (Const(0, "a", "Str"), TextConvert(1, 0, "Str", "i64")), Return(1)),
            bad("const_text_value", (Local(0, "s", "Str"),), (Const(0, 1, "Str"),), Return(None), ret=None),
        ]
        for index, program in enumerate(invalid):
            with self.subTest(index=index):
                with self.assertRaises(MirVerifyError):
                    verify_program(program)

        # param_modes contract: a mutable parameter must be inout and vice versa.
        bad_modes = [
            MirFunction("pm1", (0,), "i64", (Local(0, "x", "i64", kind="param"),),
                        (Block("entry", (), Return(0)),), "entry", param_modes=("inout",)),
            MirFunction("pm2", (0,), "i64", (Local(0, "x", "i64", mutable=True, kind="param"),),
                        (Block("entry", (), Return(0)),), "entry", param_modes=("read",)),
            MirFunction("pm3", (0,), "i64", (Local(0, "x", "i64", kind="param"),),
                        (Block("entry", (), Return(0)),), "entry", param_modes=("read", "read")),
        ]
        for bad_fn in bad_modes:
            with self.subTest(mode=bad_fn.name):
                with self.assertRaises(MirVerifyError):
                    MirProgram((bad_fn,)).verify()

        # Rebind-after-move is allowed; reading the moved local before the rebind is not.
        rebound = MirProgram((fn("rebound", (Local(0, "x", "i64", mutable=True), y),
                                 (Const(0, 1, "i64"), Move(1, 0), Const(0, 2, "i64")),
                                 Return(1)),))
        verify_program(rebound)

if __name__ == "__main__":
    unittest.main()
