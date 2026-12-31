"""Differential and invariant tests for the incremental Kaelo MIR layer.

The MIR subset covers pure scalar integer/boolean functions.  Every supported function is lowered,
verified, and executed by the MIR reference interpreter, then compared with the existing AST
interpreter on the same inputs (including runtime traps).  Unsupported constructs must fail loudly
with `MirUnsupported` rather than being silently approximated.
"""
import dataclasses
import random
import unittest

from cases import check
from interp.machine import ContractViolation, Interpreter, KaeloRuntimeError
from mir import (
    Block, Branch, Const, Jump, Local, MirFunction, MirProgram, MirTrap, MirUnsupported,
    MirVerifyError, Return, lower_program, run, verify_program,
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

    def test_lowers_control_flow_and_direct_calls(self):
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
fn call(x: int) -> int { let y = add(x, 2)
 choose(y) }
'''
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["call", "sum", "rsum"])
        verify_program(program)
        self.assertEqual({"call", "add", "choose", "sum", "rsum"}, set(program.by_name()))
        call_fn = program.function("call")
        self.assertEqual("entry", call_fn.entry)
        self.assertEqual("i64", call_fn.return_type)
        self.assertEqual(1, len(call_fn.params))
        self.assertTrue(any(isinstance(b.terminator, Return) for b in call_fn.blocks))
        for name, args in [("add", (2, 3)), ("choose", (-5,)), ("sum", (10,)),
                           ("rsum", (5,)), ("call", (3,))]:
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
'''
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["loop", "ifx", "wsum", "bools", "short_and", "short_or", "cast_u8",
                 "wrap", "trap_add", "trap_sub", "trap_mul", "trap_div", "trap_rem",
                 "trap_shift", "trap_neg"]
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
        ]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_recursive_direct_call(self):
        source = 'fn fact(n: int) -> int { if n <= 1 { 1 } else { n * fact(n - 1) } }'
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, "fact")
        for n in (0, 1, 5, 10):
            self.assert_same(typed, program, "fact", (n,))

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

        funcs = []
        for i in range(30):
            funcs.append(f"fn f{i}(x: int, y: int) -> int {{ {expr(3)} }}")
        typed, errors = check("\n".join(funcs) + "\nfn main() {}\n")
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, [f"f{i}" for i in range(30)])
        for i in range(30):
            for _ in range(4):
                args = (rng.randint(-50, 50), rng.randint(-50, 50))
                with self.subTest(fn=f"f{i}", args=args):
                    self.assert_same(typed, program, f"f{i}", args)

    def test_unsupported_constructs_fail_loudly(self):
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

    def test_verifier_rejects_malformed_mir(self):
        ok = MirFunction(
            "f", (0,), "i64", (Local(0, "x", "i64", kind="param"),),
            (Block("entry", (), Return(0)),), "entry",
        )
        verify_program(MirProgram((ok,)))
        bad_target = dataclasses.replace(
            ok, blocks=(Block("entry", (), Jump("missing")),),
        )
        with self.assertRaises(MirVerifyError):
            MirProgram((bad_target,)).verify()
        bad_type = dataclasses.replace(
            ok, blocks=(Block("entry", (), Return(0)),),
            locals=(Local(0, "x", "bool", kind="param"),),
        )
        with self.assertRaises(MirVerifyError):
            MirProgram((bad_type,)).verify()
        bad_uninitialized = MirFunction(
            "g", (), "i64", (Local(0, "t", "i64"),),
            (Block("entry", (), Return(0)),), "entry",
        )
        with self.assertRaises(MirVerifyError):
            MirProgram((bad_uninitialized,)).verify()
        bad_branch = MirFunction(
            "h", (), None, (Local(0, "t", "bool", kind="param"),),
            (Block("entry", (), Branch(0, "entry", "entry")),), "entry",
        )
        # param is not in fn.params, so verifier also rejects the missing param declaration
        with self.assertRaises(MirVerifyError):
            MirProgram((bad_branch,)).verify()
        # A local defined on only one branch cannot be read after the join.
        bad_path = MirFunction(
            "p", (), "i64",
            (Local(0, "v", "i64"), Local(1, "c", "bool")),
            (
                Block("entry", (Const(1, True, "bool"),), Branch(1, "yes", "no")),
                Block("yes", (Const(0, 7, "i64"),), Jump("join")),
                Block("no", (), Jump("join")),
                Block("join", (), Return(0)),
            ), "entry",
        )
        with self.assertRaises(MirVerifyError):
            MirProgram((bad_path,)).verify()

    def test_lowering_does_not_mutate_typed_program(self):
        source = "fn add(a: int, b: int) -> int { a + b }\nfn twice(x: int) -> int { let y = add(x, x)\n y * 2 }"
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        tf = typed.functions["twice"]
        before = (dict(tf.expr_types), dict(tf.resolved), dict(tf.call_targets),
                  dict(tf.builtin_calls), dict(tf.decl_types), tuple(typed.function_order))
        program = lower_program(typed, "twice")
        after = (dict(tf.expr_types), dict(tf.resolved), dict(tf.call_targets),
                 dict(tf.builtin_calls), dict(tf.decl_types), tuple(typed.function_order))
        self.assertEqual(before, after)
        self.assertEqual("ok", mir_run(program, "twice", (21,))[0])
        self.assertEqual(84, run(program, "twice", (21,)))


if __name__ == "__main__":
    unittest.main()
