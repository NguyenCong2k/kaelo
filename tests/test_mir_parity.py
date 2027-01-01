"""Three-way semantic parity: AST interpreter, MIR interpreter, and native debug/release.

The conformance table covers integer widths/boundaries, checked and wrapping arithmetic,
floating-point arithmetic and casts, scalar match, inclusive and labelled loops, division and
shift traps, bitwise/comparison/unary operators, explicit narrowing casts, boolean
short-circuiting, control flow and compound assignments.  Every success case is run through all
four backends and every trap case must stop in AST, MIR and both native builds.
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
                    if done.returncode == 0:
                        exe_errors.append(f"{profile} trap#{i} returned 0: {done.stdout}")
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


if __name__ == "__main__":
    unittest.main()
