"""Differential and invariant tests for the incremental Kaelo MIR layer.

The MIR subset covers pure scalar integer/boolean functions.  Every supported function is lowered,
verified, and executed by the MIR reference interpreter, then compared with the existing AST
interpreter on the same inputs (including runtime traps).  Unsupported constructs must fail loudly
with `MirUnsupported` rather than being silently approximated.
"""
import dataclasses
import random
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path

from cases import check
from interp.machine import ContractViolation, Interpreter, KaeloRuntimeError
from mir import (
    Block, Branch, Const, Jump, Local, MirFuelExhausted, MirFunction, MirProgram, MirTrap,
    MirUnsupported, MirVerifyError, Return, SCALAR_TYPES, Unary, lower_program, run,
    verify_program,
)


def ast_run(typed, name, args=()):
    """Run through the existing AST interpreter; normalize traps to ('trap',)."""
    vm = Interpreter(typed)
    try:
        return ("ok", vm.call_function(name, list(args)))
    except (KaeloRuntimeError, ContractViolation):
        return ("trap",)


def mir_run(program, name, args=()):
    try:
        return ("ok", run(program, name, list(args)))
    except MirTrap:
        return ("trap",)


class MirTests(unittest.TestCase):
    def assert_same(self, typed, program, name, args=()):
        self.assertEqual(ast_run(typed, name, args), mir_run(program, name, args),
                         f"{name}{tuple(args)} differs between AST and MIR")

    def test_lowers_verifies_and_matches_ast(self):
        source = '''
fn add(a: int, b: int) -> int { a + b }
fn choose(x: int) -> int { if x > 0 { x } else { 0 - x } }
fn sum(n: int) -> int { var s = 0
 var i = 0
 while i < n { s = s + i
 i = i + 1 }
 s }
fn rsum(n: int) -> int { var s = 0
 for i in 0..n { s += i }
 s }
fn down(x: int) -> int { if x > 0 { return 1 } else { return 2 } }
fn call(x: int) -> int { let y = add(x, 2)
 choose(y) }
fn twice(x: int) -> int { let y = add(x, x)
 y * 2 }
fn fact(n: int) -> int { if n <= 1 { 1 } else { n * fact(n - 1) } }
'''
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        tf = typed.functions["twice"]
        before = (dict(tf.expr_types), dict(tf.resolved), dict(tf.call_targets),
                  dict(tf.builtin_calls), dict(tf.decl_types), tuple(typed.function_order))
        program = lower_program(typed, ["call", "sum", "rsum", "down", "twice", "fact"])
        verify_program(program)
        after = (dict(tf.expr_types), dict(tf.resolved), dict(tf.call_targets),
                 dict(tf.builtin_calls), dict(tf.decl_types), tuple(typed.function_order))
        self.assertEqual(before, after)
        self.assertEqual({"call", "add", "choose", "sum", "rsum", "down", "twice", "fact"}, set(program.by_name()))
        call_fn = program.function("call")
        self.assertEqual("entry", call_fn.entry)
        self.assertEqual("i64", call_fn.return_type)
        self.assertEqual(1, len(call_fn.params))
        self.assertTrue(any(isinstance(b.terminator, Return) for b in call_fn.blocks))
        self.assertTrue({"bool", "i64"} <= SCALAR_TYPES and "f64" not in SCALAR_TYPES)
        for name, args in [("add", (2, 3)), ("choose", (-5,)), ("sum", (10,)),
                           ("rsum", (5,)), ("call", (3,)), ("twice", (21,)),
                           ("down", (-1,)), ("down", (1,)), ("fact", (0,)), ("fact", (5,))]:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_differential_control_flow_bools_and_traps(self):
        source = '''
fn loop(x: int) -> int { var s = 0
 for i in 0..x {
   if i == 3 { continue }
   if i > 7 { break }
   s += i
 }
 s }
fn ifx(x: int) -> int { let y = if x > 0 { let z = x + 1
 z * 2 } else { 0 - x }
 y + 1 }
fn wsum(x: int) -> int { var i = 0
 var s = 0
 while i < x { i += 1
   if i % 2 == 0 { continue }
   s += i
 }
 s }
fn bools(a: bool, b: bool) -> int { var n = 0
 if a and b { n += 1 }
 if a or b { n += 2 }
 if a implies b { n += 4 }
 n }
fn short_and(x: int) -> bool { x != 0 and 10 / x > 0 }
fn short_or(x: int) -> bool { x == 0 or 10 / x > 0 }
fn cast_u8(x: int) -> int { let a = x as u8
 a as int }
fn wrap(x: int) -> int { (x +% 1) *% 3 }
fn trap_add(x: int) -> int { x + 1 }
fn trap_sub(x: int) -> int { x - 1 }
fn trap_mul(x: int) -> int { x * 2 }
fn trap_div(x: int, y: int) -> int { x / y }
fn trap_rem(x: int, y: int) -> int { x % y }
fn trap_shift(x: int, y: int) -> int { x << y }
fn trap_neg(x: int) -> int { -x }
fn cmp_add(flag: bool) -> int { var x = 10
 x += if flag { x = 41
 3 } else { 1 }
 x }
fn cmp_sub(flag: bool) -> int { var x = 10
 x -= if flag { x = 41
 3 } else { 1 }
 x }
fn cmp_mul(flag: bool) -> int { var x = 10
 x *= if flag { x = 41
 3 } else { 1 }
 x }
fn cmp_div(flag: bool) -> int { var x = 10
 x /= if flag { x = 41
 3 } else { 1 }
 x }
fn cmp_rem(flag: bool) -> int { var x = 10
 x %= if flag { x = 41
 3 } else { 1 }
 x }
fn min_i64() -> int { -9223372036854775808 }
fn min_i8() -> i8 { -128 }
'''
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["loop", "ifx", "wsum", "bools", "short_and", "short_or", "cast_u8",
                 "wrap", "trap_add", "trap_sub", "trap_mul", "trap_div", "trap_rem",
                 "trap_shift", "trap_neg", "cmp_add", "cmp_sub", "cmp_mul", "cmp_div", "cmp_rem",
                 "min_i64", "min_i8"]
        program = lower_program(typed, names)
        cases = [
            ("loop", (10,)), ("loop", (0,)), ("loop", (3,)),
            ("ifx", (4,)), ("ifx", (-4,)), ("ifx", (0,)),
            ("wsum", (9,)), ("wsum", (0,)),
            ("bools", (True, True)), ("bools", (True, False)),
            ("bools", (False, True)), ("bools", (False, False)),
            ("short_and", (0,)), ("short_and", (5,)), ("short_and", (-5,)),
            ("short_or", (0,)), ("short_or", (5,)), ("short_or", (-5,)),
            ("cast_u8", (257,)), ("cast_u8", (-1,)),
            ("wrap", (9223372036854775807,)), ("wrap", (-3,)),
            ("trap_add", (9223372036854775807,)), ("trap_sub", (-9223372036854775808,)),
            ("trap_mul", (9223372036854775807,)), ("trap_div", (5, 0)),
            ("trap_div", (-9223372036854775808, -1)), ("trap_rem", (5, 0)),
            ("trap_shift", (1, 64)), ("trap_shift", (1, -1)),
            ("trap_neg", (-9223372036854775808,)),
            *[(f"cmp_{name}", (flag,)) for name in ("add", "sub", "mul", "div", "rem") for flag in (True, False)],
            ("min_i64", ()), ("min_i8", ()),
        ]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_randomized_expression_differential(self):
        rng = random.Random(20261231)
        ops = ["+", "-", "*", "+%", "-%", "*%", "&", "|", "^"]

        def expr(depth):
            if depth <= 0 or rng.random() < 0.3:
                return rng.choice(["x", "y", str(rng.randint(-20, 20))])
            if rng.random() < 0.25:
                cmp_op = rng.choice(["<", "<=", ">", ">=", "==", "!="])
                return f"if x {cmp_op} y {{ {expr(depth - 1)} }} else {{ {expr(depth - 1)} }}"
            return f"({expr(depth - 1)} {rng.choice(ops)} {expr(depth - 1)})"

        funcs = [f"fn f{i}(x: int, y: int) -> int {{ {expr(3)} }}" for i in range(30)]
        typed, errors = check("\n".join(funcs) + "\nfn main() {}\n")
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, [f"f{i}" for i in range(30)])
        for i in range(30):
            for _ in range(4):
                args = (rng.randint(-50, 50), rng.randint(-50, 50))
                with self.subTest(fn=f"f{i}", args=args):
                    self.assert_same(typed, program, f"f{i}", args)

    def test_rejects_unsupported_source_and_malformed_mir(self):
        sources = {
            "contracts": ("fn f(x: int) -> int ensure result >= 0 { x }", "contract clauses"),
            "float": ("fn f(x: float) -> float { x + 1.0 }", "type 'f64'"),
            "list": ("fn f(x: [int]) -> int { x[0] }", "type 'Vec[i64]'"),
            "string": ('fn f() -> int { let s = "a"\n 0 }', "type 'Str'"),
            "method": ("fn f(x: int) -> int { x.abs() }", "MethodCall"),
            "match": ("fn f(x: int) -> int { match x { 0 => 1, _ => 0 } }", "Match"),
        }
        for label, (source, reason) in sources.items():
            with self.subTest(label=label):
                typed, errors = check(source)
                self.assertEqual([], [d.message for d in errors], f"{label}: {errors}")
                with self.assertRaises(MirUnsupported) as raised:
                    lower_program(typed, "f")
                self.assertIn(reason, str(raised.exception))

        ok = MirFunction(
            "f", (0,), "i64", (Local(0, "x", "i64", kind="param"),),
            (Block("entry", (), Return(0)),), "entry",
        )
        verify_program(MirProgram((ok,)))
        invalid = [
            dataclasses.replace(ok, blocks=(Block("entry", (), Jump("missing")),)),
            dataclasses.replace(ok, locals=(Local(0, "x", "bool", kind="param"),)),
            MirFunction("g", (), "i64", (Local(0, "t", "i64"),), (Block("entry", (), Return(0)),), "entry"),
            MirFunction("h", (), None, (Local(0, "t", "bool", kind="param"),),
                        (Block("entry", (), Branch(0, "entry", "entry")),), "entry"),
            MirFunction(
                "p", (), "i64", (Local(0, "v", "i64"), Local(1, "c", "bool")),
                (
                    Block("entry", (Const(1, True, "bool"),), Branch(1, "yes", "no")),
                    Block("yes", (Const(0, 7, "i64"),), Jump("join")),
                    Block("no", (), Jump("join")),
                    Block("join", (), Return(0)),
                ), "entry",
            ),
        ]
        for bad in invalid:
            with self.subTest(fn=bad.name):
                with self.assertRaises(MirVerifyError):
                    MirProgram((bad,)).verify()

        def unary_fn(op, typ):
            params = (0,)
            locals_ = (Local(0, "x", typ, kind="param"), Local(1, "y", typ))
            return MirFunction(f"u_{op}_{typ}", params, typ, locals_,
                               (Block("entry", (Unary(1, op, 0, typ),), Return(1)),), "entry")

        for op, typ in (("not", "bool"), ("-", "i64"), ("-", "u8"), ("~", "i64")):
            with self.subTest(valid=(op, typ)):
                verify_program(MirProgram((unary_fn(op, typ),)))
        for op, typ in (("not", "i64"), ("not", "u8"), ("-", "bool"), ("~", "bool")):
            with self.subTest(invalid=(op, typ)):
                with self.assertRaises(MirVerifyError):
                    MirProgram((unary_fn(op, typ),)).verify()

    def test_fuel_budget_and_packaging_contracts(self):
        spin = MirProgram((MirFunction("spin", (), None, (), (Block("entry", (), Jump("entry")),), "entry"),))
        verify_program(spin)
        with self.assertRaises(MirFuelExhausted):
            run(spin, "spin", step_budget=5)
        self.assertTrue(issubclass(MirFuelExhausted, MirTrap))

        typed, errors = check("fn div(x: int, y: int) -> int { x / y }")
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, "div")
        with self.assertRaises(MirTrap) as trapped:
            run(program, "div", (1, 0))
        self.assertNotIsInstance(trapped.exception, MirFuelExhausted)

        from tools.package import build_sdist, build_wheel
        with tempfile.TemporaryDirectory() as tmp:
            with zipfile.ZipFile(Path(tmp) / build_wheel(tmp)) as packed:
                wheel_files = packed.namelist()
            with tarfile.open(Path(tmp) / build_sdist(tmp)) as packed:
                sdist_files = packed.getnames()
        for label, names in (("wheel", wheel_files), ("sdist", sdist_files)):
            with self.subTest(package=label):
                mir_files = [n for n in names if "/mir/" in n]
                self.assertGreaterEqual(len(mir_files), 5)
                self.assertTrue(any(n.endswith("/mir/lower.py") for n in mir_files))
                self.assertTrue(any(n.endswith("/mir/interpret.py") for n in mir_files))


if __name__ == "__main__":
    unittest.main()
