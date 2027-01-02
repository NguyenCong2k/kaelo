"""Differential and invariant tests for the incremental Kaelo MIR layer.

The MIR subset covers scalar functions, text, structs, enums (including Option/Result), tuples,
constructors, fields/indexes, enum matches, moves/drops and the Stage-1 scalar features.  Every
supported function is lowered, verified, and executed by the MIR reference interpreter, then
compared with the existing AST interpreter on the same inputs (including runtime traps).
Unsupported constructs must fail loudly with `MirUnsupported` rather than being silently
approximated.
"""
import dataclasses
import math
import random
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path

from cases import check
from interp.machine import ContractViolation, Interpreter, KaeloRuntimeError
from mir import (
    Block, Branch, Const, Copy, Jump, Local, MirFuelExhausted, MirFunction, MirProgram, MirTrap,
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


def _same_result(left, right) -> bool:
    if left[0] != right[0]:
        return False
    if left[0] != "ok":
        return True
    a, b = left[1], right[1]
    if type(a) is not type(b):
        return False
    if isinstance(a, float):
        if math.isnan(a) and math.isnan(b):
            return True
        return a == b and (a != 0.0 or math.copysign(1.0, a) == math.copysign(1.0, b))
    return a == b


class MirTests(unittest.TestCase):
    def assert_same(self, typed, program, name, args=()):
        a, m = ast_run(typed, name, args), mir_run(program, name, args)
        self.assertTrue(_same_result(a, m), f"{name}{tuple(args)} differs between AST={a} and MIR={m}")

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
        self.assertTrue({"bool", "i64", "f32", "f64"} <= SCALAR_TYPES)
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
            "channel": ("fn f() -> int { let c: Channel[int] = Channel.new(1)\n c.send(1)\n 1 }",
                        "type 'Channel[i64]'"),
            "raw pointer": ("fn f(p: RawPtr) -> int { 1 }", "type 'RawPtr'"),
            "arena": ("fn f() -> int { var a = Arena.new()\n let s = a.alloc[f32](4)\n return s.len as int }",
                      "type 'Arena'"),
            "extern ffI": ('extern "C" { fn abs(x: i32) -> i32 }\nfn f(x: int) -> int { abs(x as i32) as int }',
                           "call to 'abs'"),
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
        invalid.append(MirFunction(
            "param_write", (0,), "i64", (Local(0, "x", "i64", kind="param"), Local(1, "t", "i64")),
            (Block("entry", (Const(1, 5, "i64"), Copy(0, 1)), Return(0)),), "entry",
        ))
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

    def _trap_text(self, typed, name, args=()):
        vm = Interpreter(typed)
        try:
            vm.call_function(name, list(args))
        except (KaeloRuntimeError, ContractViolation) as exc:
            text = str(exc)
            return text.rsplit("panic: ", 1)[-1].splitlines()[0].strip() if "panic: " in text else "trap"
        return None

    def _mir_trap_text(self, program, name, args=()):
        try:
            run(program, name, list(args))
        except MirTrap as exc:
            text = str(exc)
            return text.rsplit("panic: ", 1)[-1].strip() if "panic: " in text else "trap"
        return None

    def test_aggregate_struct_enum_tuple_differential(self):
        source = """
struct Point { x: int, y: int }
struct Named { name: str, n: int }
struct Wrap[T] { v: T }
enum Shape { Dot, Line(int), Box { w: int, h: int } }
enum Tree { Leaf(int), Node(Point, int) }
enum Choice { Nil, One(int), Pair(int, int) }
fn mk(x: int) -> Point { Point { y: x + 1, x: x } }
fn field(p: Point) -> int { p.x * 10 + p.y }
fn argv(x: int) -> int { field(mk(x)) }
fn mutate(x: int) -> int { var p = Point { x: x, y: 2 }
  p.x = 7
  p.y += p.x
  p.x * 100 + p.y }
fn nestedmut(x: int) -> int { var p = Point { x: x, y: 2 }
  var t = (p, 5)
  t.0.x = 9
  t.1 += 3
  t.0.x * 100 + t.0.y * 10 + t.1 }
fn tup(x: int) -> int { let t = (x, x + 1, 3)
  let (a, b, c) = t
  a * 100 + b * 10 + c }
fn tupidx(x: int) -> int { let t = (x, 4)
  t.0 * 10 + t.1 }
fn shape(s: Shape) -> int { match s { Dot => 0, Line(n) => n * 2, Box { w, h } => w * h } }
fn ushape(x: int) -> int { let s = if x > 0 { Shape.Line(x) } else { Shape.Box { w: 2, h: 3 } }
  shape(s) }
fn tree(t: Tree) -> int { match t { Leaf(n) => n, Node(p, k) => p.x + p.y + k } }
fn utree(x: int) -> int { tree(Tree.Node(Point { x: x, y: 2 }, 5)) }
fn choice(x: int) -> int { let c = if x > 0 { Choice.Pair(x, 2) } else { Choice.One(4) }
  match c { Nil => 0, One(a) => a, Pair(a, b) => a * 10 + b } }
fn nested_opt(x: int) -> int { let o: (int?)? = if x > 0 { Some(Some(x)) } else if x == 0 { Some(None) } else { None }
  match o { Some(Some(v)) => v, Some(None) => 100, None => 200 } }
fn tuplepat(x: int) -> int { let t = (if x > 0 { Some(x) } else { None }, (10, 20))
  match t { (Some(v), (a, b)) => v + a + b, (None, _) => -1, _ => -2 } }
fn tuplem(x: int) -> int { match (x, 2) { (a, b) => a + b } }
fn genstruct(x: int) -> int { let w = Wrap { v: Wrap { v: x } }
  w.v.v + 1 }
fn matchvoid(x: int) -> int { var e: Choice = if x > 0 { Choice.One(1) } else { Choice.Pair(2, 3) }
  var s = 0
  match e { Nil => { s += 1 }, One(a) => { s += a + 2 }, Pair(a, b) => { s += a + b + 3 } }
  s }
fn eqp(x: int) -> bool { mk(x) == mk(x) }
fn eqp2(x: int) -> bool { mk(x) == mk(x + 1) }
fn eqt(x: int) -> bool { (x, x + 1) == (x, x + 1) }
fn eqs(x: int) -> bool { Shape.Line(x) == Shape.Line(x) }
fn eqch(x: int) -> bool { Choice.Pair(x, 2) == Choice.Pair(x, 2) }
fn eqn(x: int) -> bool { Named { name: "abc", n: x } == Named { name: "abc", n: x } }
fn eqn2(x: int) -> bool { Named { name: "abc", n: x } == Named { name: "abd", n: x } }
fn m_guard(x: int) -> int { let c = Choice.One(x)
  match c { One(v) if v > 0 => v + 10, One(v) => v - 1, _ => 0 } }
fn m_copy(x: int) -> int { var p = Point { x: x, y: 3 }
  var q = p
  q.x = 99
  p.x * 100 + q.x }
fn boxed_sum(x: int) -> int { let b = mk(x)
  let t = (b.x, b.y, Shape.Line(x))
  t.0 + t.1 + shape(t.2) }
fn empty() -> int { struct_marker()
  7 }
fn struct_marker() -> int { 1 }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["argv", "mutate", "nestedmut", "tup", "tupidx", "ushape", "utree", "choice", "nested_opt",
                 "tuplepat", "tuplem", "genstruct", "matchvoid", "eqp", "eqp2", "eqt", "eqs", "eqch",
                 "eqn", "eqn2", "m_guard", "m_copy", "boxed_sum", "empty"]
        program = lower_program(typed, names)
        cases = []
        for name in names:
            if name in ("eqp", "eqp2", "eqt", "eqs", "eqch", "eqn", "eqn2"):
                cases += [(name, (0,)), (name, (3,))]
            elif name == "empty":
                cases.append((name, ()))
            else:
                cases += [(name, (-3,)), (name, (0,)), (name, (4,))]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_optional_result_text_differential(self):
        source = """
struct Person { name: str, age: int }
enum Named { A(str), B(int, str), C }
fn greet(name: str) -> int? { if name.len as int > 2 { Some(name.len as int) } else { None } }
fn trygreet(name: str) -> int or str { if name.len as int > 2 { Ok(name.len as int) } else { Err(name) } }
fn usegreet(name: str) -> int { match greet(name) { Some(v) => v, None => -1 } }
fn usegreet2(name: str) -> int { greet(name) ?? 4 }
fn usegreet3(name: str) -> int { (greet(name).is_some() as int) * 10 + (greet(name).is_none() as int) }
fn usegreet4(name: str) -> int { greet(name).ok() ?? -1 }
fn usetry(name: str) -> int { match trygreet(name) { Ok(v) => v, Err(e) => 0 - e.len as int } }
fn usetry2(name: str) -> int { trygreet(name) ?? 9 }
fn usetry3(name: str) -> int { (trygreet(name).is_ok() as int) * 10 + (trygreet(name).is_err() as int) }
fn usetry4(name: str) -> int { trygreet(name).ok() ?? -1 }
fn propagate(name: str) -> int or str { let n = trygreet(name)?
  n * 2 }
fn propuse(name: str) -> int { match propagate(name) { Ok(v) => v, Err(e) => 0 - e.len as int } }
fn person(n: int) -> int { let p = Person { name: "hello", age: n }
  p.name.len as int * 100 + p.age }
fn fieldstr(x: int) -> int { var p = Person { name: "abc", age: x }
  p.name = "hello"
  p.name.len as int + p.age }
fn peq(n: int) -> bool { Person { name: "hello", age: n } == Person { name: "hello", age: n } }
fn peq2(n: int) -> bool { Person { name: "hello", age: n } == Person { name: "hellp", age: n } }
fn ename(x: int) -> int { let e = if x > 0 { Named.A("abcd") } else { Named.B(x, "xy") }
  match e { A(s) => s.len as int, B(n, s) => n + s.len as int, C => 0 } }
fn ename2(x: int) -> int { let e = if x > 0 { Named.C } else { Named.B(x, "xy") }
  match e { A(s) => s.len as int, B(n, s) => n + s.len as int, C => 99 } }
fn textmatch(s: str) -> int { match s { "a" => 1, "bb" => 2, _ => 0 } }
fn texteq(a: str, b: str) -> bool { a == b }
fn textlen(s: str) -> int { s.len as int }
fn utf8len() -> int { "?".len as int }
fn tuple_opt_owned(x: int) -> int { let o: str? = if x > 0 { Some("abc") } else { None }
  let n = match o { Some(s) => s.len as int, None => 0 }
  n }
fn iflet(x: int) -> int { let o = if x > 0 { Some(x) } else { None }
  var r = 0
  if let v = o { r = v + 1 } else { r = -1 }
  r }
fn whilelet(x: int) -> int { var o: int? = if x > 0 { Some(x) } else { None }
  var s = 0
  while let v = o { s += v
    o = None }
  s }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["usegreet", "usegreet2", "usegreet3", "usegreet4", "usetry", "usetry2", "usetry3",
                 "usetry4", "propuse", "person", "fieldstr", "peq", "peq2", "ename", "ename2",
                 "textmatch", "texteq", "textlen", "utf8len", "tuple_opt_owned", "iflet", "whilelet"]
        program = lower_program(typed, names)
        for name in names:
            argses = [("ab",), ("abcd",)] if name in ("usegreet", "usegreet2", "usegreet3", "usegreet4",
                                                      "usetry", "usetry2", "usetry3", "usetry4", "propuse") else None
            if argses is None and name in ("textmatch", "texteq", "textlen"):
                argses = [("a",), ("bb",), ("abc",)]
            if argses is None and name == "utf8len":
                argses = [()]
            if argses is None and name in ("peq", "peq2"):
                argses = [(1,), (2,)]
            if argses is None:
                argses = [(-2,), (0,), (3,)]
            for args in argses:
                with self.subTest(name=name, args=args):
                    self.assert_same(typed, program, name, args)
        # text equality has two arguments
        for a, b in (("abc", "abc"), ("abc", "abd")):
            left = ast_run(typed, "texteq", (a, b))
            right = mir_run(program, "texteq", (a, b))
            self.assertTrue(_same_result(left, right), (a, b, left, right))

    def test_ownership_move_and_drop_differential(self):
        source = """
struct B { n: int
  mut fn drop() { if self.n > 0 { panic("bang") } } }
struct A { n: int
  mut fn drop() { if self.n > 0 { panic("aye") } } }
struct P { a: A, b: B }
struct Holder { x: B }
struct H { n: int, x: B
  mut fn drop() { if self.n > 0 { panic("H") } } }
enum E { Nil, One(B), Two(B, B) }
fn mkB(n: int) -> B { B { n: n } }
fn safe() -> int { let b = B { n: 0 }
  5 }
fn boom() -> int { let b = B { n: 1 }
  5 }
fn moved() -> int { let b = B { n: 1 }
  let c = b
  c.n }
fn give() -> B { B { n: 1 } }
fn caller() -> int { let x = give()
  0 }
fn deferdrop() -> int { let b = B { n: 1 }
  defer { panic("def") }
  0 }
fn replace_ok() -> int { var h = Holder { x: B { n: 0 } }
  h.x = B { n: 0 }
  5 }
fn replace_bad() -> int { var h = Holder { x: B { n: 1 } }
  h.x = B { n: 0 }
  5 }
fn replace_bad2() -> int { var h = Holder { x: B { n: 0 } }
  h.x = B { n: 1 }
  5 }
fn reassign_ok() -> int { var b = B { n: 0 }
  b = B { n: 0 }
  5 }
fn reassign_bad() -> int { var b = B { n: 1 }
  b = B { n: 0 }
  5 }
fn reassign_bad2() -> int { var b = B { n: 0 }
  b = B { n: 1 }
  5 }
fn tuple_ok() -> int { let t = (B { n: 0 }, B { n: 0 })
  let (a, b) = t
  a.n + b.n }
fn tuple_bad() -> int { let t = (B { n: 0 }, B { n: 1 })
  let (a, b) = t
  a.n }
fn eat(b: B) -> int { let c = b
  c.n }
fn use_eat() -> int { let b = B { n: 1 }
  eat(b)
  0 }
fn look(b: B) -> int { b.n }
fn use_look() -> int { let b = B { n: 1 }
  look(b)
  0 }
fn pair_b() -> int { let p = P { a: A { n: 0 }, b: B { n: 1 } }
  0 }
fn pair_a() -> int { let p = P { a: A { n: 1 }, b: B { n: 0 } }
  0 }
fn m_ok(x: int) -> int { let e = if x > 0 { E.One(B { n: 0 }) } else { E.Two(B { n: 0 }, B { n: 0 }) }
  match e { Nil => 0, One(b) => b.n + 1, Two(a, b) => a.n + b.n + 2 } }
fn m_bad(x: int) -> int { let e = if x > 0 { E.One(B { n: 1 }) } else { E.Two(B { n: 0 }, B { n: 1 }) }
  match e { Nil => 0, One(b) => b.n, Two(a, b) => a.n } }
fn m_guard(x: int) -> int { let e = E.One(B { n: x })
  match e { One(b) if b.n < 0 => 99, One(b) => b.n, _ => 0 } }
fn m_wild() -> int { let e = E.Two(B { n: 0 }, B { n: 1 })
  match e { _ => 7 } }
fn nested1() -> int { var t = (B { n: 0 }, (B { n: 0 }, 1))
  t.1.0 = B { n: 0 }
  t.1.1 += 2
  t.1.1 }
fn nested_old_bad() -> int { var t = (B { n: 0 }, (B { n: 1 }, 1))
  t.1.0 = B { n: 0 }
  5 }
fn nested_new_bad() -> int { var t = (B { n: 0 }, (B { n: 0 }, 1))
  t.1.0 = B { n: 1 }
  5 }
struct P2 { h: Holder }
fn deep_place_old_bad() -> int { var p = P2 { h: Holder { x: B { n: 1 } } }
  p.h.x = B { n: 0 }
  5 }
fn deep_place_new_bad() -> int { var p = P2 { h: Holder { x: B { n: 0 } } }
  p.h.x = B { n: 1 }
  5 }
fn hfield(x: int) -> int { var h = H { n: 0, x: B { n: 0 } }
  h.x = B { n: x }
  h.n }
fn hfieldbad(x: int) -> int { var h = H { n: x, x: B { n: 0 } }
  h.x = B { n: 0 }
  h.n }
fn opt_owned(x: int) -> B? { if x > 0 { Some(mkB(0)) } else { None } }
fn opt_bad(x: int) -> B? { if x > 0 { Some(mkB(1)) } else { None } }
fn unwrap_owned(x: int) -> int { let b = opt_owned(x) ?? mkB(0)
  b.n + 3 }
fn unwrap_bad(x: int) -> int { let b = opt_bad(x) ?? mkB(0)
  b.n + 3 }
fn res_try(x: int) -> B or str { let r: B or str = if x > 0 { Ok(mkB(0)) } else { Err("no") }
  let b = r?
  b }
fn use_try(x: int) -> int { match res_try(x) { Ok(b) => b.n + 1, Err(e) => 0 - e.len as int } }
fn loop_owned(n: int) -> int { var s = 0
  for i in 0..n { let b = B { n: i }
    s += 1
    if i == 1 { continue }
    if i == 3 { break } }
  s }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["safe", "boom", "moved", "caller", "deferdrop", "replace_ok", "replace_bad",
                 "replace_bad2", "reassign_ok", "reassign_bad", "reassign_bad2", "tuple_ok",
                 "tuple_bad", "use_eat", "use_look", "pair_b", "pair_a", "m_ok", "m_bad",
                 "m_guard", "m_wild", "nested1", "nested_old_bad", "nested_new_bad",
                 "deep_place_old_bad", "deep_place_new_bad",
                 "hfield", "hfieldbad", "unwrap_owned", "unwrap_bad", "use_try", "loop_owned"]
        program = lower_program(typed, names)
        args_for = {
            "m_ok": [(-1,), (1,)], "m_bad": [(-1,), (1,)], "m_guard": [(-2,), (0,), (2,)],
            "hfield": [(0,), (1,)], "hfieldbad": [(0,), (1,)],
            "unwrap_owned": [(-1,), (1,)], "unwrap_bad": [(-1,), (1,)],
            "use_try": [(-1,), (1,)], "loop_owned": [(0,), (2,), (4,), (5,)],
        }
        for name in names:
            for args in args_for.get(name, [()]):
                with self.subTest(name=name, args=args):
                    a, m = ast_run(typed, name, args), mir_run(program, name, args)
                    self.assertEqual(a[0], m[0], f"{name}{args}: AST={a} MIR={m}")
                    if a[0] == "trap":
                        self.assertEqual(self._trap_text(typed, name, args), self._mir_trap_text(program, name, args),
                                         f"{name}{args}: trap differs")
                    else:
                        self.assertEqual(a[1], m[1], f"{name}{args}: value differs")

    def test_float_scalar_differential(self):
        source = """
const KF: float = 1.5
const K32: f32 = 0.1
fn addf(a: float, b: float) -> float { a + b }
fn subf(a: float, b: float) -> float { a - b }
fn mulf(a: float, b: float) -> float { a * b }
fn divf(a: float, b: float) -> float { a / b }
fn negf(a: float) -> float { -a }
fn recip(x: float) -> float { 1.0 / x }
fn cmp(a: float, b: float) -> int { (a < b) as int * 1 + (a == b) as int * 2 + (a != b) as int * 4 }
fn ordered(x: float, y: float) -> int { (x <= y) as int * 1 + (x > y) as int * 2 + (x >= y) as int * 4 }
fn f32ops(a: f32, b: f32) -> f32 { (a + b) * (a - b) / b }
fn f32lit() -> f32 { let x: f32 = 0.1
  let y: f32 = 0.2
  x + y }
fn cfloat() -> float { KF + 2.0 }
fn cf32() -> f32 { K32 + 0.2 }
fn cast_f32(x: int) -> f32 { x as f32 }
fn cast_f64(x: int) -> float { x as float }
fn to_int(x: float) -> int { x as int }
fn to_u8(x: float) -> u8 { x as u8 }
fn f32_to_f64(x: f32) -> float { x as float }
fn f64_to_f32(x: float) -> f32 { x as f32 }
fn compound(x0: float, y: float) -> float { var x = x0
  x += y
  x -= 1.0
  x *= 2.0
  x /= 3.0
  x }
fn callf(x: float) -> float { addf(recip(x), 2.0) }
fn negzero() -> float { -0.0 }
fn negf32(a: f32) -> f32 { -a }
fn pick(flag: bool, x: float, y: float) -> float { if flag { x } else { y } }
fn nan_eq(x: float) -> bool { x == x }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["addf", "subf", "mulf", "divf", "negf", "recip", "cmp", "ordered", "f32ops", "f32lit",
                 "cfloat", "cf32", "cast_f32", "cast_f64", "to_int", "to_u8", "f32_to_f64", "f64_to_f32",
                 "compound", "callf", "negzero", "negf32", "pick", "nan_eq"]
        program = lower_program(typed, names)
        nan, inf = float("nan"), float("inf")
        cases = [
            ("addf", (1.5, 2.25)), ("subf", (1.5, 2.25)), ("mulf", (1.5, -2.0)),
            ("divf", (1.0, 0.0)), ("divf", (-1.0, 0.0)), ("divf", (0.0, 0.0)),
            ("divf", (1.0, 3.0)), ("divf", (inf, inf)), ("negf", (2.5,)), ("negf", (-0.0,)),
            ("recip", (0.0,)), ("recip", (4.0,)),
            ("cmp", (1.0, 2.0)), ("cmp", (2.0, 2.0)), ("cmp", (nan, 1.0)), ("cmp", (inf, inf)),
            ("ordered", (1.0, 1.0)), ("ordered", (1.0, 2.0)), ("ordered", (nan, 1.0)),
            ("f32ops", (1.5, 2.5)), ("f32ops", (3.4, 1.1)), ("f32lit", ()),
            ("cfloat", ()), ("cf32", ()),
            ("cast_f32", (16777217,)), ("cast_f32", (16777219,)), ("cast_f32", (-16777217,)),
            ("cast_f64", (-16777217,)),
            ("to_int", (2.9,)), ("to_int", (-2.9,)), ("to_int", (-0.0,)),
            ("to_int", (1e300,)), ("to_int", (nan,)), ("to_int", (inf,)),
            ("to_u8", (255.9,)), ("to_u8", (256.0,)), ("to_u8", (-0.5,)),
            ("f32_to_f64", (0.1,)), ("f32_to_f64", (1.5,)),
            ("f64_to_f32", (0.1,)), ("f64_to_f32", (3.5e38,)),
            ("compound", (1.5, 2.75)), ("compound", (0.1, 0.2)),
            ("callf", (2.5,)), ("callf", (0.0,)), ("negzero", ()),
            ("negf32", (0.0,)), ("negf32", (2.5,)),
            ("pick", (True, 1.5, 2.5)), ("pick", (False, 1.5, 2.5)),
            ("nan_eq", (nan,)), ("nan_eq", (1.0,)),
        ]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)
        left = ast_run(typed, "negzero")
        right = mir_run(program, "negzero")
        self.assertEqual((math.copysign(1.0, left[1]), math.copysign(1.0, right[1])), (-1.0, -1.0))

    def test_direct_argument_coercion_matches_ast(self):
        typed, errors = check("fn narrow(x: i8) -> int { x as int }\nfn f32arg(x: f32) -> f32 { x }\n")
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["narrow", "f32arg"])
        for name, args in [("narrow", (300,)), ("narrow", (-129,)), ("narrow", (True,)),
                           ("f32arg", (16777217,)), ("f32arg", (float("nan"),)), ("f32arg", (True,))]:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_match_inclusive_loops_and_labels_differential(self):
        source = """
fn alt(x: int) -> int { match x { 1 | 2 => 10, 3..=5 => 20, _ => 0 } }
fn guarded(x: int) -> int { match x { y if y > 10 => 1, y if y > 5 => 2, y => y } }
fn boolm(x: bool) -> bool { match x { true => false, false => true } }
fn charm(x: u8) -> int { match x { 'a'..='z' => 1, '0'..='9' => 2, ' ' => 3, _ => 0 } }
fn floatm(x: int) -> float { match x { 0 => 1.0, _ => 2.5 } }
fn nested(x: int) -> int { match x { 1 => match x + 1 { 2 => 10, _ => 20 }, _ => { var y = x
  y * 2 } } }
fn leaving(x: int) -> int { match x { 0 => { return 1 }, _ => { return 2 } } }
fn statement(x: int) -> int { var s = 0
  match x { 1 => { s += 10 }, 2 => { s += 20 }, _ => { s += 3 } }
  s }
fn tuplem(x: int) -> int { match (x, 2) { (a, b) => a + b } }
fn inclusive_sum(a: u8, hi: u8) -> int { var s = 0
  for i in a..=hi { s += i as int }
  s }
fn inclusive_continue(hi: u8) -> int { var s = 0
  let skip: u8 = 252
  for i in (250 as u8)..=hi { if i == skip { continue }
    s += i as int }
  s }
fn inclusive_signed(hi: i8) -> int { var s = 0
  for i in (-125 as i8)..=hi { if i == -122 { continue }
    s += i as int }
  s }
fn max_inclusive() -> int { var n = 0
  let hi: u8 = 255
  for i in (254 as u8)..=hi { n += 1 }
  n }
fn labels(n: int) -> int { var s = 0
  outer: for i in 0..n { inner: for j in 0..n { if j == 1 { continue inner }
      if j == 2 { continue outer }
      if i == 1 and j == 1 { break outer }
      s += 1 } }
  s }
fn while_label(n: int) -> int { var s = 0
  outer: while s < n { s += 1
    if s == 2 { continue outer }
    if s == 5 { break outer } }
  s }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["alt", "guarded", "boolm", "charm", "floatm", "nested", "leaving", "statement", "tuplem",
                 "inclusive_sum", "inclusive_continue", "inclusive_signed", "max_inclusive", "labels", "while_label"]
        program = lower_program(typed, names)
        cases = [
            ("alt", (1,)), ("alt", (2,)), ("alt", (3,)), ("alt", (5,)), ("alt", (9,)),
            ("guarded", (12,)), ("guarded", (7,)), ("guarded", (2,)),
            ("boolm", (True,)), ("boolm", (False,)),
            ("charm", (ord("a"),)), ("charm", (ord("z"),)), ("charm", (ord("5"),)),
            ("charm", (ord(" "),)), ("charm", (ord("!"),)),
            ("floatm", (0,)), ("floatm", (3,)),
            ("nested", (1,)), ("nested", (2,)), ("nested", (5,)),
            ("leaving", (0,)), ("leaving", (1,)),
            ("statement", (1,)), ("statement", (2,)), ("statement", (7,)),
            ("tuplem", (5,)), ("tuplem", (0,)),
            ("inclusive_sum", (250, 255)), ("inclusive_sum", (255, 255)), ("inclusive_sum", (5, 3)),
            ("inclusive_continue", (255,)), ("inclusive_continue", (250,)),
            ("inclusive_signed", (-120,)), ("inclusive_signed", (-125,)),
            ("max_inclusive", ()),
            ("labels", (0,)), ("labels", (4,)), ("labels", (9,)),
            ("while_label", (0,)), ("while_label", (3,)), ("while_label", (10,)),
        ]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_contracts_and_inout_scalar_differential(self):
        source = """
fn withdraw(mut money: int, amount: int) -> int
  require amount > 0 and amount <= money
  ensure money == old(money) - amount
  ensure result == amount
{
  money -= amount
  amount
}
fn bump(mut x: int) -> int ensure x == old(x) + 1 and result == x { x += 1
  x }
fn use_bump() -> int { var a = 10
  let r = bump(mut a)
  r * 100 + a }
fn calls_bump() -> int { var z = 1
  let v = withdraw(mut z, 1)
  v + z }
fn bad_require(x: int) -> int require x > 0 { x }
fn bad_ensure(x: int) -> int ensure result > x { x }
fn multi(x: int) -> int ensure result > 0 { if x > 0 { return x } else { return 1 } }
fn nood_void(mut x: int) ensure x == old(x) + 2 { x += 2 }
fn nood_void_bad(mut x: int) ensure x > 0 { x = 0 }
fn call_void() -> int { var q = 5
  nood_void(mut q)
  q }
fn arg_order() -> int { var n = 1
  fn_put(n, bump(mut n), n) }
fn fn_put(a: int, b: int, c: int) -> int { a * 100 + b * 10 + c }
fn direct_order(mut a: int, b: int) -> int ensure a == old(a) + 1 and result == b { a += 1
  b }
fn call_direct_order() -> int { var n = 1
  direct_order(mut n, n) }
fn outer_order() -> int { var n = 1
  direct_order(mut n, bump(mut n)) }
fn positive(x: int) -> bool { x > 0 }
fn contract_call(x: int) -> int
  require positive(x) and x < 100
  ensure result == x + 1
{ x + 1 }
fn use_contract_call() -> int { contract_call(4) }
fn old_expr(x: int, y: int) -> int ensure result == x + y and old(x + y) == x + y { x + y }
fn defaulted(x: int, y: int = 10) -> int ensure result == x + y { x + y }
fn use_default() -> int { defaulted(5) + defaulted(2, 3) }
fn order_return(mut x: int) -> int
  ensure result == old(x) and x == old(x) + 2
{ defer { x += 1 }
  defer { x += 1 }
  return x }
fn call_order_return() -> int { var x = 4
  let r = order_return(mut x)
  r * 100 + x }
fn scoped_defers(mut s: int, f: bool) -> int { defer { s += 1000 }
  if f { defer { s += 100 }
    s += 1
    return s } else { defer { s += 10 }
    s += 2
    return s } }
fn call_scoped(f: bool) -> int { var s = 0
  let r = scoped_defers(mut s, f)
  s * 10 + r }
fn rec_bump(mut x: int, k: int) -> int { if k == 0 { return x }
  rec_bump(mut x, k - 1)
  x += 1
  x }
fn call_rec_bump() -> int { var x = 0
  let r = rec_bump(mut x, 4)
  r * 100 + x }
fn panic_expr(x: int) -> int { if x < 0 { panic("neg") } else { x } }
fn assert_expr(x: int) -> int { assert(x > 0)
  x }
fn assert_contract(x: int) -> int ensure result > 0 { assert(x > 0)
  x }
fn old_quant(mut n: u8) -> int
  ensure forall i in 0..n: i as int <= old(n) as int + 1
{ n += 1
  n as int }
fn call_old_quant() -> int { var n: u8 = 3
  let r = old_quant(mut n)
  r * 100 + n as int }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["withdraw", "bump", "use_bump", "calls_bump", "bad_require", "bad_ensure", "multi",
                 "nood_void", "nood_void_bad", "call_void", "arg_order", "fn_put", "direct_order",
                 "call_direct_order", "outer_order", "positive", "contract_call", "use_contract_call",
                 "old_expr", "defaulted", "use_default", "order_return", "call_order_return",
                 "scoped_defers", "call_scoped", "rec_bump", "call_rec_bump", "panic_expr",
                 "assert_expr", "assert_contract", "old_quant", "call_old_quant"]
        program = lower_program(typed, names)
        cases = [
            ("withdraw", (100, 30)), ("withdraw", (10, 20)), ("withdraw", (0, 0)),
            ("bump", (5,)), ("use_bump", ()), ("calls_bump", ()),
            ("bad_require", (1,)), ("bad_require", (0,)), ("bad_ensure", (1,)),
            ("multi", (5,)), ("multi", (-1,)), ("call_void", ()), ("nood_void_bad", (5,)),
            ("arg_order", ()), ("call_direct_order", ()), ("outer_order", ()),
            ("use_contract_call", ()), ("old_expr", (3, 4)), ("use_default", ()),
            ("call_order_return", ()), ("call_scoped", (True,)), ("call_scoped", (False,)),
            ("call_rec_bump", ()), ("panic_expr", (2,)), ("panic_expr", (-1,)),
            ("assert_expr", (2,)), ("assert_expr", (0,)), ("assert_contract", (2,)),
            ("assert_contract", (-1,)), ("call_old_quant", ()),
        ]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)
        with self.assertRaises(MirTrap) as raised:
            run(program, "bad_require", [0])
        self.assertIn("require", str(raised.exception))
        with self.assertRaises(MirTrap) as raised:
            run(program, "bad_ensure", [1])
        self.assertIn("ensure", str(raised.exception))

    def test_defer_unsafe_and_quantifier_differential(self):
        source = """
fn top() -> int { var x = 1
  defer { x = x * 10 }
  x = x + 2
  x }
fn nested() -> int { var x = 1
  defer { x = x * 10 }
  { var y = 3
    defer { x = x + y }
    x = 5 }
  x }
fn retdef() -> int { var x = 1
  defer { x = 100 }
  return x + 1 }
fn loopdef(n: int) -> int { var s = 0
  for i in 0..n { defer { s = s + 10 }
    if i == 1 { continue }
    if i == 3 { break }
    s = s + 1 }
  s }
fn ifdef(f: bool) -> int { var s = 0
  if f { defer { s = s + 5 }
    s = s + 1 } else { defer { s = s + 7 }
    s = s + 2 }
  s }
fn order() -> int { var s = 0
  defer { s = s * 10 + 1 }
  defer { s = s * 10 + 2 }
  defer { s = s * 10 + 3 }
  s }
fn defer_contract(mut x: int) -> int ensure x == old(x) + 1 { defer { x += 1 }
  x }
fn call_defer_mut() -> int { var q = 4
  let r = defer_contract(mut q)
  r * 10 + q }
fn defer_in_loop_return(n: int) -> int { var s = 0
  for i in 0..n { defer { s += 100 }
    s += 1
    if i == 1 { return s } }
  s }
fn unsafe_stmt() -> int { var x = 1
  unsafe { x += 2 }
  x }
fn unsafe_expr() -> int { var x = 1
  let y = unsafe { x += 2
    x * 3 }
  y + x }
fn defer_break_outer(n: int) -> int { var s = 0
  outer: for i in 0..n { defer { s += 100 }
    for j in 0..n { defer { s += 10 }
      s += 1
      if i == 1 and j == 1 { break outer } } }
  s }
fn defer_trap() -> int { var x = 0
  defer { x = 5 }
  10 / x }
fn defer_in_match(x: int) -> int { var s = 0
  let v = match x { 1 => { defer { s += 10 }
      5 }, _ => { defer { s += 20 }
      7 } }
  s * 100 + v }
fn defer_in_ifexpr(f: bool) -> int { var s = 0
  let v = if f { defer { s += 3 }
    1 } else { defer { s += 4 }
    2 }
  s * 100 + v }
fn defer_in_nested_defer() -> int { var s = 0
  defer { defer { s += 10 }
    s += 1 }
  s = 5
  s }
fn defer_calls(mut x: int) -> int { defer { inc(mut x)
    inc(mut x) }
  x += 1
  x }
fn inc(mut x: int) -> int { x += 1
  x }
fn call_defer_mut2() -> int { var x = 10
  let r = defer_calls(mut x)
  r * 100 + x }
fn defer_in_while(n: int) -> int { var i = 0
  var s = 0
  while i < n { defer { s += 100 }
    i += 1
    if i == 2 { continue }
    s += i
    if i == 4 { break } }
  s }
fn all_ok(n: u8) -> int
  require forall i in 0..n: i as int < n as int + 1
  ensure exists k in 0..n: k as int >= 0 and result == n as int
{ n as int }
fn bad_for(n: u8) -> int
  require forall i in 0..n: i as int < 3
{ n as int }
fn inc_all(n: u8) -> int
  require forall i in (250 as u8)..=n: i >= 250
{ n as int }
fn empties(n: int) -> int
  require forall i in 0..0: false
  require not (exists i in 0..0: true)
{ n }
fn nested_quant(n: u8) -> int
  require forall i in 0..3: exists j in 0..3: i as int + j as int >= 0
{ n as int }
fn defer_panic() -> int { defer { panic("bye") }
  5 }
fn defer_panic_ret() -> int { defer { panic("bye") }
  return 1 }
fn defer_panic_expr(flag: bool) -> int { var s = 0
  let v = match flag { true => { defer { panic("bye") }
      3 }, false => 4 }
  v }
fn defer_panic_ensure(mut x: int) -> int ensure x == old(x) { defer { panic("bye") }
  x }
fn call_defer_panic() -> int { var x = 1
  defer_panic_ensure(mut x) }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["top", "nested", "retdef", "loopdef", "ifdef", "order", "defer_contract", "call_defer_mut",
                 "defer_in_loop_return", "unsafe_stmt", "unsafe_expr", "defer_break_outer", "defer_trap",
                 "defer_in_match", "defer_in_ifexpr", "defer_in_nested_defer", "defer_calls", "inc",
                 "call_defer_mut2", "defer_in_while", "all_ok", "bad_for", "inc_all", "empties", "nested_quant",
                 "defer_panic", "defer_panic_ret", "defer_panic_expr", "defer_panic_ensure", "call_defer_panic"]
        program = lower_program(typed, names)
        cases = [
            ("top", ()), ("nested", ()), ("retdef", ()), ("loopdef", (5,)), ("loopdef", (0,)),
            ("ifdef", (True,)), ("ifdef", (False,)), ("order", ()),
            ("defer_contract", (3,)), ("defer_contract", (-1,)), ("call_defer_mut", ()),
            ("defer_in_loop_return", (5,)), ("defer_in_loop_return", (1,)),
            ("unsafe_stmt", ()), ("unsafe_expr", ()), ("defer_break_outer", (4,)), ("defer_trap", ()),
            ("defer_in_match", (1,)), ("defer_in_match", (3,)),
            ("defer_in_ifexpr", (True,)), ("defer_in_ifexpr", (False,)),
            ("defer_in_nested_defer", ()), ("call_defer_mut2", ()), ("defer_in_while", (6,)),
            ("all_ok", (5,)), ("all_ok", (0,)), ("bad_for", (3,)), ("bad_for", (4,)),
            ("inc_all", (255,)), ("inc_all", (249,)), ("empties", (3,)), ("nested_quant", (2,)),
            ("defer_panic", ()), ("defer_panic_ret", ()), ("defer_panic_expr", (True,)),
            ("defer_panic_expr", (False,)), ("call_defer_panic", ()),
        ]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_numeric_method_differential(self):
        source = """
fn unary(x: float, which: int) -> float {
  if which == 0 { x.sqrt() }
  else if which == 1 { x.floor() }
  else if which == 2 { x.ceil() }
  else if which == 3 { x.round() }
  else if which == 4 { x.sin() }
  else if which == 5 { x.cos() }
  else if which == 6 { x.exp() }
  else if which == 7 { x.ln() }
  else { x.abs() }
}
fn binary(x: float, y: float, which: int) -> float {
  if which == 0 { x.pow(y) }
  else if which == 1 { x.min(y) }
  else { x.max(y) }
}
fn pred(x: float, which: int) -> bool {
  if which == 0 { x.is_nan() }
  else if which == 1 { x.is_inf() }
  else { x.is_finite() }
}
fn iunary(x: int, which: int) -> int {
  if which == 0 { x.abs() }
  else if which == 1 { x.popcnt() }
  else if which == 2 { x.ctz() }
  else { x.clz() }
}
fn ibinary(x: int, y: int, which: int) -> int { if which == 0 { x.min(y) } else { x.max(y) } }
fn f32u(x: f32) -> f32 { x.sqrt() + x.abs() + x.round() + x.floor() + x.ceil() }
fn f32b(x: f32, y: f32) -> f32 { x.min(y) + x.max(y) + x.pow(y) }
fn u8bits(x: u8) -> int { x.popcnt() + x.ctz() + x.clz() }
fn cast_i_sqrt(x: int) -> float { x.sqrt() }
fn powi(x: int, n: int) -> int { x.pow(n) }
fn clampf(x: float, lo: float, hi: float) -> float { x.clamp(lo, hi) }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["unary", "binary", "pred", "iunary", "ibinary", "f32u", "f32b",
                                        "u8bits", "cast_i_sqrt", "powi", "clampf"])
        nan, inf = float("nan"), float("inf")
        values = [0.0, -0.0, 1.0, -1.0, 1.5, 2.5, -2.5, 3.5e38, inf, -inf, nan, 1e-45, 0.1]
        cases = []
        for which in range(9):
            cases += [("unary", (x, which)) for x in values]
        for which in range(3):
            for x in values:
                for y in (0.0, 1.5, 2.5, nan, -2.0):
                    cases.append(("binary", (x, y, which)))
        for which in range(3):
            cases += [("pred", (x, which)) for x in values]
        ints = [0, 1, -1, 5, -5, 100, 2**63 - 1, -(2**63), 1234567890123456789]
        for which in range(4):
            cases += [("iunary", (x, which)) for x in ints]
        for which in range(2):
            for x in ints:
                cases += [("ibinary", (x, y, which)) for y in ints[:4]]
        for x in values:
            cases.append(("f32u", (x,)))
            cases += [("f32b", (x, y)) for y in (0.0, 1.5, nan)]
        cases += [("u8bits", (x,)) for x in (0, 1, 7, 255)]
        cases += [("cast_i_sqrt", (x,)) for x in (-1, 0, 2, 4)]
        cases += [("powi", (x, n)) for x, n in ((2, 0), (2, 10), (-3, 3), (0, 1), (2, -1), (1 << 62, 4))]
        cases += [("clampf", (x, -1.0, 1.0)) for x in (-2.0, -1.0, 0.0, 2.0, nan)]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_collections_text_closures_and_output_differential(self):
        source = """struct P { x: int, y: int
 mut fn bump(n: int) { self.x += n }
 fn sum() -> int { self.x + self.y } }
struct Jar { n: int
  mut fn drop() { if self.n > 0 { panic("jar") } } }
enum Shade { Red, Blue }
fn vec_basic(x: int) -> int {
  var v = [3, 1, 4, 1, 5]
  v.push(x)
  let last = v.pop()
  v.insert(1, 9)
  let removed = v.remove(2)
  v.swap(0, 2)
  v.reverse()
  v.sort()
  v.extend([7, 8])
  v.truncate(6)
  var s = 0
  for item in v { s += item }
  s * 1000 + last * 100 + removed * 10 + v.len as int
}
fn vec_nested(x: int) -> int {
  var grid = [[1, 2], [3, 4]]
  grid[1].push(x)
  grid[0][1] = 9
  var ps = [P { x: 1, y: 2 }, P { x: 3, y: 4 }]
  ps[1].x = x
  for mut p in ps { p.y += 10 }
  grid[1][2] + ps[1].x * 100 + ps[0].y * 1000 + ps[1].y * 10000
}
fn vec_more(x: int) -> int {
  var v = [5, 4, 3, 2, 1]
  let a = v.first() ?? 0
  let b = v.last() ?? 0
  let c = v.get(2) ?? 0
  v.resize(3, x)
  var cl = v.clone()
  cl.push(99)
  v[0] = 7
  a * 100000 + b * 10000 + c * 1000 + v.len as int * 10 + cl.len as int + v[2]
}
fn vec_drop_ok() -> int { var v = [Jar { n: 0 }, Jar { n: 0 }]
  v.clear()
  v.len as int }
fn vec_drop_bad() -> int { var v = [Jar { n: 0 }, Jar { n: 1 }]
  v.clear()
  1 }
fn vec_end_bad() -> int { var v = [Jar { n: 1 }]
  0 }
fn vec_pop_bad() -> int { var v = [Jar { n: 1 }]
  let j = v.pop()
  j.n }
fn map_drop_bad() -> int { var m: Map[int, Jar] = {}
  m.insert(1, Jar { n: 1 })
  m.remove(1)
  1 }
fn map_drop_ok() -> int { var m: Map[int, Jar] = {}
  m.insert(1, Jar { n: 0 })
  m.remove(1)
  m.len as int }
fn arr_ops(x: int) -> int {
  var a: [int; 4] = [4, 1, 3, 2]
  a.swap(0, 3)
  a[1] = x
  var b = a
  b[2] = 99
  a.reverse()
  a.sort()
  var f: [int; 3] = [x; 3]
  f[1] += 5
  a.sum() + b[2] * 1000 + f[1] * 100 + a[0]
}
fn arr_grid(x: int) -> int {
  var g: [[int; 2]; 2] = [[1, 2], [3, 4]]
  g[1][0] = x
  let s = g[1][0] + g[0][1]
  s
}
fn slice_ops(x: int) -> int {
  var v = [1, 2, 3, 4, 5, 6]
  let (a, b) = split_at(mut v, 2)
  a[0] = x
  b.swap(0, 2)
  var total = a.len as int * 1000 + b.len as int * 100
  for y in a { total += y }
  for y in b { total += y }
  total + v[0] * 10 + v[3]
}
fn slice_mut(x: int) -> int {
  var a: [int; 4] = [10, 20, 30, 40]
  let s = a.as_mut_slice()
  s[1] = x
  s.swap(0, 3)
  var t: Slice[int] = s
  t[2] += 1
  a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]
}
fn map_ops(x: int) -> int {
  var m: Map[str, int] = {"a": 1, "b": 2}
  m["c"] = x
  m["a"] += 5
  m.insert("d", 7)
  let has = m.contains("b") and not m.contains("z")
  let got = m.get("c") ?? 0
  let keys = m.keys()
  var total = 0
  for (k, v) in m { total += v }
  for (k, mut v) in m { v += 1 }
  let removed = m.remove("d")
  keys.len as int * 10000 + m.len as int * 1000 + total * 10 + got + (if has { 1 } else { 0 }) + (if removed and m["a"] == 7 { 100 } else { 0 })
}
fn map_key_kinds(x: int) -> int {
  var b: Map[bool, int] = {}
  b.insert(true, 4)
  b.insert(false, 7)
  var e: Map[Shade, int] = {}
  e[Shade.Red] = x
  e[Shade.Blue] = 2
  var t: Map[(int, str), int] = {}
  t[(1, "a")] = 10
  t[(2, "b")] = 20
  e[Shade.Red] += 3
  (b.get(true) ?? 0) * 100000 + e[Shade.Red] * 1000 + (t.get((2, "b")) ?? 0) * 10 + e.len as int
}
fn map_iter_mut(x: int) -> int {
  var m: Map[str, int] = {"a": x, "b": 2}
  for (k, mut v) in m { v += 10 }
  m["a"] * 100 + m["b"]
}
fn set_ops(x: int) -> int {
  var s: Set[int] = {}
  s.insert(1)
  s.insert(x)
  s.insert(1)
  let had = s.contains(x)
  let removed = s.remove(1)
  var t: Set[str] = {}
  t.insert("a")
  t.insert("b")
  s.len as int * 1000 + t.len as int * 100 + (if had { 10 } else { 0 }) + (if removed { 1 } else { 0 }) + (if s.contains(1) { 3 } else { 0 })
}
fn text_ops(s: str) -> int {
  let a = s.upper()
  let b = s.lower()
  let c = s.reversed()
  let d = s.trim()
  let e = s.replace("l", "L")
  let f = s.repeat(2)
  let parts = s.split("l")
  let found = s.find("lo") ?? 0
  let cnt = s.count("l")
  let sw = s.starts_with("he")
  let ew = s.ends_with("lo")
  a.len as int + b.len as int * 10 + c[0] as int * 100 + d.len as int * 1000 + e.len as int * 10000 + f.len as int * 100000 + parts.len as int * 1000000 + found as int * 100 + cnt * 10000000 + (if sw and ew { 7 } else { 0 })
}
fn text_more(s: str) -> int {
  let chars = s.chars()
  let words = s.words()
  let lines = s.lines()
  let n = s.to_int() ?? -1
  let f = "2.5".to_float() ?? 0.0
  let cap = s.capitalize()
  let isdig = "123".is_digit()
  let isalpha = "abc".is_alpha()
  let sub = s[1..s.len - 1]
  let first = s[0]
  chars.len as int * 100000 + words.len as int * 10000 + lines.len as int * 1000 + n * 100 + first as int + sub.len as int + (if isdig and isalpha { 7 } else { 0 }) + cap.len as int
}
fn text_unicode(s: str) -> int {
  s.len as int * 1000 + s.char_count() as int * 100 + s.chars().len as int * 10 + s.reversed().len as int
}
fn std_list(x: int) -> int {
  let v = [5, 2, 8, 1, 9, 2]
  let a = v.map(|y| y * 2 + x)
  let b = v.filter(|y| y > x)
  let c = v.any(|y| y > 8)
  let d = v.all(|y| y > 0)
  let e = v.find(|y| y == 2) ?? -1
  let f = v.count(|y| y == 2)
  let g = v.take(3)
  let h = v.skip(2)
  let total = v.fold(0, |acc, y| acc + y)
  var u = v.clone()
  u.sort_by(|p, q| p - q)
  let a0 = a[0]
  a0 + b.sum() * 10 + (if c { 100 } else { 0 }) + (if d { 1000 } else { 0 }) + e * 10000 + f * 100000 + g.len as int * 1000000 + h.sum() * 10000000 + total
}
fn fn_ptrs(x: int) -> int {
  let f = |v: int| v * 3 + x
  f(4) + apply(x, half) * 100
}
fn half(x: int) -> int { x / 2 }
fn apply(x: int, f: fn(int) -> int) -> int { f(x) + 1 }
fn user_methods(x: int) -> int {
  var p = P { x: x, y: 2 }
  p.bump(3)
  p.sum() * 100 + p.x
}
fn output_case(s: str) -> int {
  let p = P { x: 3, y: 4 }
  print(p)
  print(s.upper())
  let txt = f"{p} {s} {7} {true}"
  txt.len as int
}
fn map_end_bad() -> int { var m: Map[int, Jar] = {}
  m.insert(1, Jar { n: 1 })
  0 }
fn map_replace_bad() -> int { var m: Map[int, Jar] = {}
  m.insert(1, Jar { n: 1 })
  m.insert(1, Jar { n: 0 })
  0 }
fn string_mut() -> int {
  var s = "ab"
  s.push_str("cd")
  s.push_byte('e')
  let n = s.len as int
  let t = s.clone()
  s.clear()
  n * 100 + s.len as int + t.len as int * 10
}
fn string_more() -> int {
  let a = "  xy ".trim_start()
  let b = "  xy ".trim_end()
  let c = "pre_x_y".strip_prefix("pre_") ?? "no"
  let d = "abc.txt".strip_suffix(".txt") ?? "no"
  let e = "a:b:c".split_once(":") ?? ("x", "y")
  let f = "ab".repeat(0).len as int
  let g = "abc".reversed()
  a.len as int * 100000 + b.len as int * 10000 + c.len as int * 1000 + d.len as int * 100 + e.0.len as int * 10 + f + g.len as int
}
fn format_case() -> int {
  let v = [1, 2, 3]
  let m: Map[str, int] = {"a": 1, "b": 2}
  var s: Set[int] = {}
  s.insert(1)
  s.insert(2)
  let e: int? = Some(5)
  let n: int? = None
  print(v)
  print(m)
  print(s)
  print(e)
  print(n)
  print(f"{v} {m} {s} {e} {n} {1.5}")
  print("plain")
  print(7)
  print(true)
  1
}
fn dyn_panic(x: int) -> int {
  if x > 0 { panic(f"bad {x}") }
  x
}
fn assert_case(x: int) -> int {
  assert(x > 0, f"small {x}")
  x
}
fn map_vec_push() -> int {
  var m: Map[str, [int]] = {}
  m["a"].push(1)
  m["a"].push(2)
  m["a"].len as int * 10 + m["a"][1]
}
fn map_str_slot() -> int {
  var m: Map[str, str] = {}
  m["a"] += "x"
  m["a"] += "y"
  m["a"].len as int
}
fn map_count() -> int {
  let v = [3, 1, 2, 1, 3]
  let c = v.counts()
  c[3] * 100 + c[1] * 10 + c[2]
}
fn map_vec_owned_slot() -> int {
  var m: Map[str, [str]] = {}
  m["a"].push("hi")
  m["a"].push("there")
  m["a"].len as int * 10 + m["a"][1].len as int
}
fn list_more() -> int {
  let v = [3, 1, 2, 1, 3]
  let u = v.unique()
  let cs = v.chunks(2)
  let ws = v.windows(2)
  let z = v.zip([10, 20, 30, 40, 50])
  let en = v.enumerate()
  let cnt = v.counts()
  let flat = [[1, 2], [3]].flatten()
  let sorted = v.sorted()
  u.len as int * 100000 + cs.len as int * 10000 + ws.len as int * 1000 + z.len as int * 100 + en.len as int * 10 + cnt.len as int + flat.sum() + sorted[0]
}
fn clone_nested() -> int {
  var v = [[1], [2]]
  var w = v.clone()
  w[0].push(9)
  var m: Map[str, [int]] = {"a": [1]}
  var m2 = m.clone()
  m2["a"].push(7)
  m2.insert("b", [3])
  var s: Set[str] = {}
  s.insert("x")
  var s2 = s.clone()
  s2.insert("y")
  v[0].len as int * 10000 + w[0].len as int * 1000 + m["a"].len as int * 100 + m2["a"].len as int * 10 + m2.len as int + s.len as int + s2.len as int
}
fn vec_replace_old_bad() -> int { var v = [Jar { n: 1 }, Jar { n: 0 }]
  v[0] = Jar { n: 0 }
  1 }
fn vec_replace_new_bad() -> int { var v = [Jar { n: 0 }, Jar { n: 0 }]
  v[0] = Jar { n: 1 }
  1 }
fn vec_assign_old_bad() -> int { var v = [Jar { n: 1 }]
  v = [Jar { n: 0 }]
  1 }
fn vec_insert_remove_bad() -> int { var v = [Jar { n: 0 }]
  v.insert(0, Jar { n: 1 })
  let x = v.remove(1)
  x.n }
fn vec_eq() -> bool {
  let a = [1, 2, 3]
  let b = [1, 2, 3]
  let c = [1, 2, 4]
  a == b and a != c
}
fn map_set_eq() -> bool {
  var a: Map[str, int] = {"x": 1, "y": 2}
  var b: Map[str, int] = {"y": 2, "x": 1}
  var s: Set[int] = {}
  s.insert(1)
  var t: Set[int] = {}
  t.insert(1)
  t.insert(2)
  a == b and s != t
}
fn map_values_items() -> int {
  var m: Map[str, int] = {"a": 1, "b": 2}
  let v = m.values()
  let it = m.items()
  v.sum() * 100 + it.len as int * 10 + it[1].0.len as int
}
fn set_std() -> int {
  var a: Set[int] = {}
  a.insert(1)
  a.insert(2)
  var b: Set[int] = {}
  b.insert(2)
  b.insert(3)
  let u = a.union(b)
  let i = a.intersection(b)
  let d = a.difference(b)
  u.len as int * 100 + i.len as int * 10 + d.len as int + (if a.is_subset(u) { 1 } else { 0 })
}
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["vec_basic", "vec_nested", "vec_more", "vec_drop_ok", "vec_drop_bad", "vec_end_bad",
                 "vec_pop_bad", "map_drop_bad", "map_drop_ok", "map_end_bad", "map_replace_bad",
                 "arr_ops", "arr_grid", "slice_ops", "slice_mut", "map_ops", "map_key_kinds",
                 "map_iter_mut", "set_ops", "text_ops", "text_more", "text_unicode", "std_list",
                 "fn_ptrs", "user_methods", "string_mut", "string_more", "format_case",
                 "dyn_panic", "assert_case", "map_vec_push", "map_str_slot", "map_count",
                 "map_vec_owned_slot", "list_more", "clone_nested", "vec_replace_old_bad",
                 "vec_replace_new_bad", "vec_assign_old_bad", "vec_insert_remove_bad", "vec_eq",
                 "map_set_eq", "map_values_items", "set_std"]
        program = lower_program(typed, names)
        cases = [
            ("vec_basic", (6,)), ("vec_basic", (-3,)), ("vec_nested", (7,)), ("vec_more", (9,)),
            ("vec_drop_ok", ()), ("vec_drop_bad", ()), ("vec_end_bad", ()), ("vec_pop_bad", ()),
            ("map_drop_bad", ()), ("map_drop_ok", ()), ("map_end_bad", ()), ("map_replace_bad", ()),
            ("arr_ops", (5,)), ("arr_grid", (8,)), ("slice_ops", (9,)), ("slice_mut", (7,)),
            ("map_ops", (4,)), ("map_key_kinds", (3,)), ("map_iter_mut", (1,)), ("set_ops", (5,)),
            ("text_ops", ("hello",)), ("text_more", ("12",)), ("text_more", ("abc",)),
            ("text_unicode", ("h\u00e9llo",)), ("std_list", (3,)), ("fn_ptrs", (6,)),
            ("user_methods", (5,)), ("string_mut", ()), ("string_more", ()), ("format_case", ()),
            ("dyn_panic", (0,)), ("dyn_panic", (4,)), ("assert_case", (3,)), ("assert_case", (-1,)),
            ("map_vec_push", ()), ("map_str_slot", ()), ("map_count", ()), ("map_vec_owned_slot", ()),
            ("list_more", ()), ("clone_nested", ()), ("vec_replace_old_bad", ()),
            ("vec_replace_new_bad", ()), ("vec_assign_old_bad", ()), ("vec_insert_remove_bad", ()),
            ("vec_eq", ()), ("map_set_eq", ()), ("map_values_items", ()), ("set_std", ()),
        ]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

        # print/f-string output and dynamic panic/assert messages match the AST interpreter.
        vm = Interpreter(typed)
        out = []
        self.assertEqual(1, run(program, "format_case", output=out))
        vm.call_function("format_case", [])
        self.assertEqual(vm.printed, out)
        self.assertEqual(
            ["[1, 2, 3]\n", '{"a": 1, "b": 2}\n', "{1, 2}\n", "5\n", "None\n",
             '[1, 2, 3] {"a": 1, "b": 2} {1, 2} 5 None 1.5\n', "plain\n", "7\n", "true\n"], out)
        for name, args, expected in (("dyn_panic", (4,), "bad 4"), ("assert_case", (-1,), "small -1")):
            with self.subTest(name=name, args=args):
                self.assertEqual(expected, self._trap_text(typed, name, args))
                self.assertEqual(expected, self._mir_trap_text(program, name, args))

    def test_stage4_parallel_mutex_atomic_and_contracts_differential(self):
        source = """struct A { m: Mutex[int]
  fn get(add: int) -> int { lock v = self.m { v += add
    return v } }
}
struct Box2 { a: int, b: int }

fn mutex_basic() -> int { let a = A { m: Mutex.new(4) }
  let first = a.get(3)
  let second = a.get(10)
  first * 100 + second
}
fn early(mut m: Mutex[int], opt: int?) -> int? {
  lock x = m {
    x += 1
    let v = opt?
    if v > 0 { return x }
    let _z = v
  }
  None
}
fn mutex_early() -> int { var m = Mutex.new(0)
  let none = early(mut m, None)
  let some = early(mut m, 3)
  for i in 0..2 { lock x = m { x += 1
    break } }
  let a: int = none ?? -100
  let b: int = some ?? -100
  m.into_inner() * 10000 + a * 100 + b
}
fn mutex_vec() -> int { let m = Mutex[[int]].new([])
  parallel for i in 0..4 threads 4 {
    lock list = m { list.push(i as int) }
  }
  var v = m.into_inner()
  v.sort()
  v[0] + v[1] * 10 + v[2] * 100 + v[3] * 1000
}
fn par_loop() -> int { var v: [int] = []
  for i in 0..8 { v.push(0) }
  parallel for i in 0..8 { v[i] = i as int * 2 }
  v.sum()
}
fn par_slice() -> int { var v = [0, 0, 0, 0, 0, 0, 0, 0]
  let s = v.as_mut_slice()
  parallel for i in 0..8 { s[i] = i as int * i as int }
  v.sum()
}
fn par_mutex() -> int { let m = Mutex.new(0)
  var n = 4
  parallel for i in 0..10 threads n as usize { lock total = m { total += i } }
  lock total = m { return total }
  0
}
fn par_threads_bad() -> int { let m = Mutex.new(0)
  parallel for i in 0..4 threads 0 { lock total = m { total += i } }
  m.into_inner()
}
fn par_scope() -> int { var a = 0
  var b = 0
  parallel { spawn { a = 5 } spawn { b = 7 } }
  a * 10 + b
}
fn par_scope_arr() -> int { var x = [0, 0, 0, 0]
  parallel { spawn { x[0] = 1
    x[1] = 2 } spawn { x[2] = 3
    x[3] = 4 } }
  x[0] * 1000 + x[1] * 100 + x[2] * 10 + x[3]
}
fn atomic_ops() -> int { let n = AtomicI64.new(5)
  let old = n.fetch_add(3)
  let old2 = n.fetch_sub(1)
  let m = n.fetch_min(4)
  let x = n.fetch_max(10)
  n.store(42)
  let cas = n.compare_exchange(42, 50)
  let cas2 = n.compare_exchange(42, 7)
  let fin = n.load()
  let b = AtomicBool.new(false)
  let b0 = b.swap(true)
  b.store(false)
  let b1 = b.swap(true)
  let bf = b.load()
  old * 100000000 + old2 * 1000000 + m * 100000 + x * 10000 + fin * 100 + (if cas { 50 } else { 0 }) + (if cas2 { 30 } else { 0 }) + (if not b0 and not b1 and bf { 1 } else { 0 })
}
fn sum_pos(a: Slice[int]) -> int
  require forall x in a: x >= 0
  ensure result >= 0
{ var s = 0
  for x in a { s += x }
  s }
fn q_ok() -> int { var v = [1, 2, 3]
  sum_pos(v.as_mut_slice())
}
fn q_bad() -> int { var v = [1, -2, 3]
  sum_pos(v.as_mut_slice())
}
fn q_exists(a: Slice[int]) -> int
  require exists x in a: x > 5
{ 1 }
fn q_ex_ok() -> int { var v = [1, 2, 9]
  q_exists(v.as_mut_slice())
}
fn q_ex_bad() -> int { var v = [1, 2, 4]
  q_exists(v.as_mut_slice())
}
fn q_vec() -> int { var v = [2, 4, 6]
  let all_even = true
  for x in v { }
  sum_pos(v.as_mut_slice())
}
fn inc(mut v: int) { v += 1 }
fn bump_field() -> int { var b = Box2 { a: 1, b: 2 }
  inc(mut b.a)
  inc(mut b.b)
  b.a * 10 + b.b
}
fn bump_index() -> int { var v = [1, 2, 3]
  inc(mut v[1])
  var a: [int; 3] = [4, 5, 6]
  inc(mut a[2])
  v.sum() * 100 + a.sum()
}
fn bump_swap() -> int { var b = Box2 { a: 1, b: 2 }
  swap(mut b.a, mut b.b)
  b.a * 10 + b.b
}
fn swap(mut p: int, mut q: int) { let t = p
  p = q
  q = t }
@gpu
fn gpu_map(x: int) -> int { let v = [x, x + 1, x + 2]
  v.map(|y| y * 2).sum()
}
fn gpu_call() -> int { gpu_map(5) }

fn push_checked(mut v: [int], x: int)
  ensure v.len == old(v.len) + 1 and (v.len == 1 or v[0] == old(v[0]))
{ v.push(x) }
fn old_deep() -> int { var v = [4]
  push_checked(mut v, 9)
  push_checked(mut v, 11)
  v[0] * 100 + v[1] * 10 + v[2]
}
struct C4 { n: int, v: [int]
  mut fn inc() { self.n += 1
    self.v.push(1) } }
struct D4 { c: C4 }
fn nested_method() -> int { var d = D4 { c: C4 { n: 1, v: [] } }
  d.c.inc()
  d.c.n * 10 + d.c.v.len as int
}
fn map_array_copy() -> int { var m: Map[str, [int; 2]] = {}
  m["a"] = [1, 2]
  m["b"] = m["a"]
  m["b"][0] = 30
  m["b"][0] + m["a"][0] + m["a"][1]
}
fn const_slice() -> int { P_CONST.sum() }
const P_CONST: Slice[int] = [2, 3, 5, 7]
fn map_vec_push2() -> int { var m: Map[str, [int]] = {}
  m["a"].push(1)
  m["a"].push(2)
  m["a"].len as int * 10 + m["a"][1]
}
fn map_counts2() -> int { let v = [3, 1, 2, 1, 3]
  let c = v.counts()
  c[3] * 100 + c[1] * 10 + c[2]
}
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["mutex_basic", "early", "mutex_early", "mutex_vec", "par_loop", "par_slice",
                 "par_mutex", "par_threads_bad", "par_scope", "par_scope_arr", "atomic_ops",
                 "sum_pos", "q_ok", "q_bad", "q_exists", "q_ex_ok", "q_ex_bad", "q_vec",
                 "inc", "bump_field", "bump_index", "bump_swap", "swap", "gpu_map", "gpu_call",
                 "push_checked", "old_deep", "nested_method", "map_array_copy",
                 "const_slice", "map_vec_push2", "map_counts2"]
        program = lower_program(typed, names)
        cases = [("mutex_basic", ()), ("mutex_early", ()), ("mutex_vec", ()), ("par_loop", ()),
                 ("par_slice", ()), ("par_mutex", ()), ("par_threads_bad", ()), ("par_scope", ()),
                 ("par_scope_arr", ()), ("atomic_ops", ()), ("q_ok", ()), ("q_bad", ()),
                 ("q_ex_ok", ()), ("q_ex_bad", ()), ("q_vec", ()), ("bump_field", ()),
                 ("bump_index", ()), ("bump_swap", ()), ("gpu_call", ()), ("old_deep", ()),
                 ("nested_method", ()), ("map_array_copy", ()),
                 ("const_slice", ()), ("map_vec_push2", ()), ("map_counts2", ()),
                 ("early", (0, None)), ("early", (1, 3)), ("gpu_map", (5,)),
                 ("sum_pos", ([1, 2, 3],)), ("q_exists", ([1, 2, 9],)), ("inc", (4,)),
                 ("swap", (3, 5))]
        for name, args in cases:
            with self.subTest(name=name, args=args):
                self.assert_same(typed, program, name, args)

    def test_core_semantics_regressions(self):
        source = """
const F32_X: f32 = 16777216.0
const F32_Y: f32 = 16777217.0
const F32_SAME: bool = F32_X == F32_Y
const F32_EXPR: f32 = (16777216.0 + 1.0) - 16777216.0
struct RegC2 { n: int, v: [int]
  mut fn inc() { self.n += 1
    self.v.push(1) } }
struct RegHolder { arr: [int; 3], c: RegC2, s: RegS }
struct RegS { x: int }
struct RegM { m: Mutex[int]
  mut fn outer() -> int { lock q = self.m { return self.inner() } }
  fn inner() -> int { lock q = self.m { return 1 } } }
struct RegBC { v: [int], n: int }
fn f32_consts() -> int {
  let a: f32 = 16777216.0
  let b: f32 = 16777217.0
  let d: f32 = 1.0
  let e = (a + d) - a
  (if F32_SAME and a == b { 1 } else { 0 }) * 100 + F32_EXPR as int * 10 + e as int
}
fn split_fixed() -> int {
  var a: [int; 4] = [1, 2, 3, 4]
  let (l, r) = split_at(mut a, 2)
  l[0] = 9
  r[0] = 8
  a[0] * 10 + a[2]
}
fn sort_field() -> int {
  var h = RegHolder { arr: [3, 1, 2], c: RegC2 { n: 1, v: [] }, s: RegS { x: 1 } }
  h.arr.sort()
  h.arr[0]
}
fn slice_field() -> int {
  var h = RegHolder { arr: [3, 1, 2], c: RegC2 { n: 1, v: [] }, s: RegS { x: 1 } }
  let s = h.arr.as_mut_slice()
  s[0] = 9
  h.arr[0]
}
fn sort_tuple() -> int {
  var t: ([int; 3], int) = ([3, 1, 2], 0)
  t.0.sort()
  t.0[0]
}
fn sort_direct() -> int {
  var a: [int; 3] = [3, 1, 2]
  a.sort_by(|p, q| p - q)
  a[0]
}
fn closure_struct() -> int {
  var h = RegS { x: 1 }
  var v = [3, 1, 2]
  v.sort_by(|p, q| { h.x += 1
    p - q })
  h.x * 1000 + v[0] * 100 + v[1] * 10 + v[2]
}
fn closure_field() -> int {
  var h = RegHolder { arr: [3, 1, 2], c: RegC2 { n: 1, v: [] }, s: RegS { x: 1 } }
  var v = [3, 1, 2]
  v.sort_by(|p, q| { h.c.inc()
    p - q })
  h.c.n * 10000 + h.c.v.len as int * 1000 + v[0] * 100 + v[1] * 10 + v[2]
}
fn closure_nested() -> int {
  var h = RegHolder { arr: [3, 1, 2], c: RegC2 { n: 1, v: [] }, s: RegS { x: 1 } }
  var v = [3, 1, 2]
  v.sort_by(|p, q| { h.arr.swap(0, 1)
    p - q })
  h.arr[0] * 100 + h.arr[1] * 10 + h.arr[2] + v[0]
}
fn closure_owned_vec() -> int {
  var b = RegBC { v: [1], n: 0 }
  var arr = [3, 1, 2]
  arr.sort_by(|p, q| { b.n += 1
    b.v.push(2)
    p - q })
  b.n * 1000 + b.v.len as int * 100 + arr[0] * 10 + arr[2]
}
fn closure_string() -> int {
  var txt = "a"
  var arr = [3, 1, 2]
  arr.sort_by(|p, q| { txt.push_str("b")
    p - q })
  txt.len as int * 100 + arr[0] * 10 + arr[2]
}
fn closure_fixed_array() -> int {
  var cap: [int; 3] = [0, 0, 0]
  var arr = [3, 1, 2]
  arr.sort_by(|p, q| { cap[0] += 1
    cap[2] = cap[0]
    p - q })
  cap[0] * 1000 + cap[2] * 100 + arr[0] * 10 + arr[2]
}
fn closure_owned_reassign() -> int {
  var v = [1, 2]
  var arr = [3, 1, 2]
  arr.sort_by(|p, q| { v = [p, q]
    p - q })
  v[0] * 1000 + v[1] * 100 + arr[0] * 10 + arr[2]
}
fn put_fixed(mut v: [int; 4])
  ensure v[0] == old(v[0]) + 1 and v.len == old(v.len)
{ let (l, r) = split_at(mut v, 2)
  l[0] += 1
  let _z = r.len }
fn ensure_split() -> int {
  var a: [int; 4] = [1, 2, 3, 4]
  put_fixed(mut a)
  a[0] * 10 + a[1]
}
fn mutex_twice() -> int {
  var a = RegM { m: Mutex.new(1) }
  a.outer()
}
fn map_array_copy() -> int {
  var m: Map[str, [int; 2]] = {}
  m["a"] = [1, 2]
  m["b"] = m["a"]
  m["b"][0] = 30
  m["b"][0] + m["a"][0] + m["a"][1]
}
struct RegOuter { inner: RegHolder }
fn nested_alias_test() -> int {
  var o = RegOuter { inner: RegHolder { arr: [3, 1, 2], c: RegC2 { n: 1, v: [] }, s: RegS { x: 1 } } }
  let s = o.inner.arr.as_mut_slice()
  s[0] = 9
  o.inner.arr.swap(1, 2)
  o.inner.arr[0] * 100 + o.inner.arr[1] * 10 + o.inner.arr[2]
}
fn next_slot(mut calls: [int; 2]) -> int {
  calls[0] += 1
  calls[1] += 10
  calls[0] - 1
}
fn side_effect_index() -> int {
  var rows = [[1, 2], [3, 4]]
  var calls: [int; 2] = [0, 0]
  rows[next_slot(mut calls)].push(9)
  rows[next_slot(mut calls)][0] = 7
  rows[0][0] * 1000 + rows[1][0] * 100 + rows[0][2] * 10 + rows[1][2] + calls[0] + calls[1]
}
fn borrowed_capture(mut v: [int]) -> int {
  var arr = [3, 1, 2]
  arr.sort_by(|p, q| { v[0] = v[0] + 1
    p - q })
  v[0] * 100 + arr[0] * 10 + arr[2]
}
fn closure_borrowed_capture() -> int {
  var v = [9]
  borrowed_capture(mut v) * 100 + v.len as int
}
fn stage2_slot(mut c: [int; 1]) -> int { c[0] += 1
  0 }
fn stage2_old_place(mut v: [int], i: int) -> int
  require i >= 0 and i < v.len
  ensure v[i] == old(v[i]) - 1
{ v[i] -= 1
  v[i] }
fn stage2_call_old_place() -> int {
  var rows = [[10, 20], [30, 40]]
  var c: [int; 1] = [0]
  let r = stage2_old_place(mut rows[stage2_slot(mut c)], 1)
  r * 1000 + rows[0][1] * 100 + rows[1][1] * 10 + c[0]
}
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["f32_consts", "split_fixed", "sort_field", "slice_field", "sort_tuple",
                 "sort_direct", "closure_struct", "closure_field", "closure_nested",
                 "closure_owned_vec", "closure_string", "closure_fixed_array",
                 "closure_owned_reassign", "ensure_split", "mutex_twice", "map_array_copy",
                 "nested_alias_test", "side_effect_index", "closure_borrowed_capture",
                 "stage2_call_old_place"]
        program = lower_program(typed, names)
        for name in names:
            with self.subTest(name=name):
                self.assert_same(typed, program, name)
        # A borrowed mutable owned capture uses its own shared box operation, not a fake move.
        shared = [i for fn in program.functions for b in fn.blocks for i in b.instructions
                  if getattr(i, "kind", None) == "__box_share"]
        self.assertTrue(shared)
        self.assertTrue(all(i.moved == () for i in shared))
        with self.assertRaises(MirTrap) as raised:
            run(program, "mutex_twice")
        self.assertIn("this thread holds this Mutex already", str(raised.exception))

        _, errors = check("fn f() -> int { let x: f32 = 16777217\n 1 }")
        self.assertTrue(any("no exact f32" in d.message for d in errors), errors)
        _, errors = check("const C: f32 = 16777217\nfn f() -> int { 1 }")
        self.assertTrue(any("no exact f32" in d.message for d in errors), errors)
        # One rounding rule shared by core, the AST interpreter and MIR.
        from core.layout import round_float
        from interp.library import _r32
        from mir.scalars import to_f32
        probes = [16777217, 16777219, 9007199254740993, (1 << 60) + 12345,
                  0.1, 3.4028235e38, -16777217, 1.0e-45, 1.0e-46]
        for value in probes:
            want = round_float(value, "f32")
            self.assertEqual(want, _r32(value), value)
            self.assertEqual(want, to_f32(value), value)

    def test_ownership_transfers_reach_successors_and_loop_headers(self):
        from mir.ir import Call, Drop, Forget, Move

        locals_ = (Local(0, "s", "String", kind="param", owned=True),
                   Local(1, "c", "bool", kind="param"))

        sink = MirFunction("sink", (0,), None, locals_[:1],
                           (Block("entry", (Drop(0),), Return(None)),), "entry", param_modes=("",))

        def verify(*blocks, extra=()):
            fn = MirFunction("take", (0, 1), "String", locals_ + extra, blocks, "entry")
            verify_program(MirProgram((fn, sink)))

        end = Block("end", (), Return(0))
        for consume in (Drop(0), Forget(0), Call(None, "sink", (0,), None)):
            with self.subTest(consume=consume), self.assertRaisesRegex(MirVerifyError, "uninitialized local 0"):
                verify(Block("entry", (), Branch(1, "take", "end")),
                       Block("take", (consume,), Jump("end")), end)
        moved = (Local(2, "t", "String", owned=True),)
        with self.assertRaisesRegex(MirVerifyError, "uninitialized local 0"):
            verify(Block("entry", (Move(2, 0),), Jump("end")), end, extra=moved)
        with self.assertRaisesRegex(MirVerifyError, "uninitialized local 0"):
            verify(Block("entry", (), Branch(1, "take", "end")),
                   Block("take", (Drop(0),), Jump("entry")), end)
        verify(Block("entry", (Move(2, 0),), Jump("end")),
               Block("end", (), Return(2)), extra=moved)
        verify(Block("entry", (Move(2, 0), Drop(2)), Jump("reset")),
               Block("reset", (Const(2, "fresh", "String"),), Jump("end")),
               Block("end", (), Return(2)), extra=(dataclasses.replace(moved[0], mutable=True),))

    def test_lowered_mir_ownership_tampering_is_rejected(self):
        from mir import Alias, Builtin
        source = """
fn t0() -> int {
  var v: [[int]] = []
  let w = [2]
  v.push(w)
  v[0][0]
}
fn alias_use() -> int {
  var v = [1, 2]
  v.sort_by(|p, q| p - q)
  v[0]
}
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["t0", "alias_use"])
        program.verify()
        t0 = program.function("t0")
        push = [(bi, instr) for bi, block in enumerate(t0.blocks)
                for ii, instr in enumerate(block.instructions)
                if isinstance(instr, Builtin) and instr.kind == "vec_push" and instr.moved == (1,)]
        self.assertEqual(1, len(push))
        block_index, instr = push[0]
        self.assertEqual((1,), instr.moved)
        tampered_instr = dataclasses.replace(instr, moved=())
        bad_block = dataclasses.replace(
            t0.blocks[block_index],
            instructions=tuple(tampered_instr if x is instr else x for x in t0.blocks[block_index].instructions),
        )
        bad_fn = dataclasses.replace(t0, blocks=tuple(bad_block if i == block_index else b
                                                      for i, b in enumerate(t0.blocks)))
        with self.assertRaises(MirVerifyError) as raised:
            MirProgram((bad_fn, *[f for f in program.functions if f.name != "t0"]),
                       program.structs, program.enums, program.owning).verify()
        self.assertIn("vec_push must move owned argument(s) [1]", str(raised.exception))

        alias_fn = program.function("alias_use")
        hit = None
        for bi, block in enumerate(alias_fn.blocks):
            for ii, ins in enumerate(block.instructions):
                if isinstance(ins, Alias):
                    hit = (bi, ii, ins)
                    break
            if hit:
                break
        self.assertIsNotNone(hit, "expected an Alias instruction from lowering")
        bi, ii, ins = hit
        dest = next(loc for loc in alias_fn.locals if loc.id == ins.dest)
        self.assertFalse(dest.owned)
        owned_locals = tuple(dataclasses.replace(loc, owned=True) if loc.id == dest.id else loc
                             for loc in alias_fn.locals)
        bad_alias_fn = dataclasses.replace(alias_fn, locals=owned_locals)
        with self.assertRaises(MirVerifyError) as raised:
            MirProgram((bad_alias_fn, *[f for f in program.functions if f.name != "alias_use"]),
                       program.structs, program.enums, program.owning).verify()
        self.assertIn("Alias dest", str(raised.exception))
        self.assertIn("must not be an owned local", str(raised.exception))

    def test_verifier_builtin_and_function_pointer_matrix(self):
        from mir import (
            Alias, Block, Branch, Builtin, Call, Const, Copy, Drop, FnRef, Invoke, Jump, Local,
            MakeStruct, MirFunction, MirProgram, MirVerifyError, Return, StructDef, TrapText,
            verify_program,
        )

        def fn(name, locals_, instructions, term, *, ret="i64", params=()):
            return MirFunction(name, tuple(params), ret, tuple(locals_),
                               (Block("entry", tuple(instructions), term),), "entry")

        i64x = Local(0, "x", "i64", kind="param")
        ri = Local(3, "n", "i64")
        g = MirFunction("g", (0,), "i64", (i64x, ri),
                        (Block("entry", (Copy(3, 0),), Return(3)),), "entry")
        vec = Local(0, "v", "Vec[i64]", mutable=True)
        item = Local(1, "item", "i64")
        out = Local(2, "out", "i64")
        owned_vec = Local(0, "v", "Vec[String]", mutable=True, owned=True)
        owned_str = Local(1, "s", "String", owned=True)
        fnptr = Local(1, "f", "fn(i64) -> i64")
        half_str = MirFunction("half_str", (0,), "i64",
                               (Local(0, "s", "String", kind="param"), Local(1, "r", "i64")),
                               (Block("entry", (Const(1, 1, "i64"),), Return(1)),), "entry")
        valid = [
            MirProgram((fn("vec", (vec, item, out),
                           (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                            Const(1, 5, "i64"),
                            Builtin(None, "vec_push", (0, 1), None, True, (), ()),
                            Builtin(2, "__getitem", (0, 1), "i64", True, (), (("internal", True),))),
                           Return(2)),)),
            MirProgram((fn("owned_builtin", (owned_vec, owned_str),
                           (Builtin(0, "vec_new", (), "Vec[String]", False, (), ()),
                            Builtin(1, "lib_new", (), "String", False, (), ()),
                            Builtin(None, "vec_push", (0, 1), None, True, (1,), ()),
                            Drop(0)),
                           Return(None), ret=None),)),
            MirProgram((fn("trap_text", (Local(0, "m", "Str"),), (Const(0, "stop", "Str"),),
                           TrapText(0), ret=None),)),
            MirProgram((
                fn("call_ptr", (i64x, fnptr, ri),
                   (FnRef(1, "g", "fn(i64) -> i64"), Invoke(3, 1, (0,), "i64")),
                   Return(3), params=(0,)),
                g)),
            MirProgram((
                fn("call_owned_ptr",
                   (Local(0, "s", "String", owned=True), Local(1, "f", "fn(String) -> i64"), ri),
                   (Builtin(0, "lib_new", (), "String", False, (), ()),
                    FnRef(1, "half_str", "fn(String) -> i64"),
                    Invoke(3, 1, (0,), "i64")),
                   Return(3)),
                half_str)),
            MirProgram((fn("shared_cells",
                           (Local(0, "m", "Mutex[i64]", owned=True),
                            Local(1, "a", "AtomicI64", owned=True),
                            Local(2, "out", "i64"), Local(3, "five", "i64"),
                            Local(4, "one", "i64")),
                           (Const(3, 5, "i64"),
                            Builtin(0, "lib_mutex_new", (3,), "Mutex[i64]", False, (), ()),
                            Const(4, 1, "i64"),
                            Builtin(1, "lib_atomic_new", (4,), "AtomicI64", False, (), ()),
                            Builtin(2, "lib_into_inner", (0,), "i64", True, (), ()),
                            Drop(1), Drop(0)),
                           Return(2)),)),
            MirProgram((fn("alias", (Local(0, "a", "i64"), Local(1, "b", "i64")),
                           (Const(0, 1, "i64"), Alias(1, 0)), Return(1)),)),
        ]
        for program in valid:
            verify_program(program)

        bad_vec = Local(0, "v", "i64")
        bads = [
            ("unknown_kind", "unknown Builtin", fn(
                "unknown_kind", (ri,), (Builtin(3, "nope", (), "i64", False, (), ()),), Return(3))),
            ("malformed_args", "malformed args", fn(
                "malformed_args", (ri,), (Builtin(3, "__len", (0.5,), "i64", False, (), ()),), Return(3))),
            ("receiver_needs_arg", "needs a receiver", fn(
                "receiver_needs_arg", (ri,), (Builtin(3, "vec_push", (), None, True, (), ()),), Return(3))),
            ("void_dest", "must not have a destination", fn(
                "void_dest", (ri,), (Builtin(3, "vec_push", (3,), None, True, (), ()),), Return(3))),
            ("missing_dest", "needs a destination", fn(
                "missing_dest", (ri,), (Builtin(None, "__len", (3,), "i64", True, (), ()),), Return(0))),
            ("dest_type", "dest has type", fn(
                "dest_type", (bad_vec, ri), (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),), Return(0))),
            ("unsupported_result", "unsupported result type", fn(
                "unsupported_result", (Local(0, "s", "Str"), ri),
                (Builtin(3, "__len", (0,), "Arena", True, (), ()),), Return(3))),
            ("moved_out_of_range", "out of range", fn(
                "moved_out_of_range", (Local(0, "s", "Str"), ri),
                (Builtin(3, "__len", (0,), "i64", True, (4,), ()),), Return(3))),
            ("moved_receiver", "cannot consume its receiver", fn(
                "moved_receiver", (owned_vec, item, ri),
                (Builtin(None, "vec_push", (0, 1), None, True, (0,), ()),), Return(0))),
            ("moved_not_owned", "is not an owned local", fn(
                "moved_not_owned", (vec, item, ri),
                (Builtin(None, "vec_push", (0, 1), None, True, (1,), ()),), Return(0))),
            ("moved_duplicate", "repeats a moved index", fn(
                "moved_duplicate", (owned_vec, owned_str, ri),
                (Builtin(1, "lib_new", (), "String", False, (), ()),
                 Builtin(None, "vec_push", (0, 1), None, True, (1, 1), ()),), Return(0))),
            ("meta_malformed", "malformed metadata", fn(
                "meta_malformed", (Local(0, "s", "Str"), ri),
                (Builtin(3, "__len", (0,), "i64", True, (), (("x",),)),), Return(3))),
            ("trap_text_nontext", "expected text", fn(
                "trap_text_nontext", (Local(0, "n", "i64"),), (Const(0, 1, "i64"),), TrapText(0), ret=None)),
            ("trap_text_unset", "possibly uninitialized text", MirFunction(
                "trap_text_unset", (0,), None,
                (Local(0, "c", "bool", kind="param"), Local(1, "m", "Str")),
                (Block("entry", (), Branch(0, "a", "b")),
                 Block("a", (Const(1, "x", "Str"),), Jump("join")),
                 Block("b", (), Jump("join")),
                 Block("join", (), TrapText(1))), "entry")),
            ("push_int_receiver", "receiver is not a Vec", fn(
                "push_int_receiver", (i64x, ri),
                (Const(3, 1, "i64"), Builtin(None, "vec_push", (0, 3), None, True, (), ())),
                Return(0), params=(0,))),
            ("vec_pop_result", "result has type 'usize'", fn(
                "vec_pop_result",
                (Local(0, "v", "Vec[i64]", mutable=True), Local(4, "n", "usize")),
                (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                 Builtin(4, "vec_pop", (0,), "usize", True, (), ())),
                Return(4))),
            ("vec_new_result", "result is not a Vec", fn(
                "vec_new_result", (ri,),
                (Builtin(3, "vec_new", (), "i64", False, (), ()),), Return(3))),
            ("slice_view_result", "slice result must be Slice", fn(
                "slice_view_result",
                (Local(0, "v", "Vec[i64]", mutable=True), Local(4, "bad", "i64")),
                (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                 Builtin(4, "slice_view", (0,), "i64", True, (), (("full", True),))),
                Return(4))),
            ("vec_push_missing_moved", "must move owned argument(s) [1]",
             fn("vec_push_missing_moved",
                (Local(0, "v", "Vec[Vec[i64]]", owned=True, mutable=True),
                 Local(1, "w", "Vec[i64]", owned=True)),
                (Builtin(0, "vec_new", (), "Vec[Vec[i64]]", False, (), ()),
                 Builtin(1, "vec_new", (), "Vec[i64]", False, (), ()),
                 Builtin(None, "vec_push", (0, 1), None, True, (), ())),
                Return(None), ret=None)),
            ("array_of_missing_moved", "must move owned argument(s) [0]",
             fn("array_of_missing_moved",
                (Local(0, "w", "Vec[i64]", owned=True),
                 Local(1, "a", "Array[Vec[i64], 1]", owned=True)),
                (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                 Builtin(1, "array_of", (0,), "Array[Vec[i64], 1]", False, (), ())),
                Return(None), ret=None)),
            ("box_share_extra_moved", "marks unconsumed argument(s) [0] as moved",
             fn("box_share_extra_moved",
                (Local(0, "w", "Vec[i64]", owned=True),
                 Local(1, "b", "Vec[Vec[i64]]")),
                (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                 Builtin(1, "__box_share", (0,), "Vec[Vec[i64]]", False, (0,), ())),
                Return(None), ret=None)),
            ("lib_insert_missing_moved", "must move owned argument(s) [1]",
             fn("lib_insert_missing_moved",
                (Local(0, "m", "HashMap[String, i64]", owned=True, mutable=True),
                 Local(1, "k", "String", owned=True), Local(2, "v", "i64")),
                (Builtin(0, "lib_map_new", (), "HashMap[String, i64]", False, (), ()),
                 Builtin(1, "lib_new", (), "String", False, (), ()),
                 Const(2, 1, "i64"),
                 Builtin(None, "lib_insert", (0, 1, 2), None, True, (), ())),
                Return(None), ret=None)),
            ("alias_owned_dest", "Alias dest 1 must not be an owned local", fn(
                "alias_owned_dest",
                (Local(0, "v", "Vec[i64]", owned=True), Local(1, "w", "Vec[i64]", owned=True)),
                (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                 Alias(1, 0)),
                Return(None), ret=None)),
        ]
        g_owned = MirFunction("g_owned", (0,), None,
                              (Local(0, "v", "Vec[i64]", kind="param", owned=True),),
                              (Block("entry", (), Return(None)),), "entry", param_modes=("",))
        struct_bad = StructDef("BoxV", (("v", "Vec[i64]"),))
        more_bads = [
            ("use_after_call", "possibly uninitialized local 0",
             MirProgram((fn("use_after_call",
                            (Local(0, "v", "Vec[i64]", owned=True), Local(1, "n", "usize")),
                            (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                             Call(None, "g_owned", (0,), None),
                             Builtin(1, "__len", (0,), "usize", True, (), ())),
                            Return(1), ret="usize"), g_owned))),
            ("use_after_struct", "possibly uninitialized local 0",
             MirProgram((fn("use_after_struct",
                            (Local(0, "v", "Vec[i64]", owned=True),
                             Local(1, "s", "BoxV", owned=True), Local(2, "n", "usize")),
                            (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                             MakeStruct(1, "BoxV", (0,)),
                             Builtin(2, "__len", (0,), "usize", True, (), ())),
                            Return(2), ret="usize"),), (struct_bad,), (), frozenset({"BoxV"}))),
            ("duplicate_struct_owned", "moves the same owned local more than once",
             MirProgram((fn("duplicate_struct_owned",
                            (Local(0, "v", "Vec[i64]", owned=True),
                             Local(1, "s", "TwoV", owned=True)),
                            (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                             MakeStruct(1, "TwoV", (0, 0))),
                            Return(None), ret=None),),
                        (StructDef("TwoV", (("a", "Vec[i64]"), ("b", "Vec[i64]"))),),
                        (), frozenset({"TwoV"}))),
            ("duplicate_invoke_owned", "gives away the same owned local more than once",
             MirProgram((fn("duplicate_invoke_owned",
                            (Local(0, "v", "Vec[i64]", owned=True),
                             Local(1, "f", "fn(Vec[i64], Vec[i64]) -> i64"), ri),
                            (Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                             FnRef(1, "two_vecs", "fn(Vec[i64], Vec[i64]) -> i64"),
                             Invoke(3, 1, (0, 0), "i64")), Return(3)),
                        MirFunction("two_vecs", (0, 1), "i64",
                                    (Local(0, "a", "Vec[i64]", kind="param", owned=True),
                                     Local(1, "b", "Vec[i64]", kind="param", owned=True),
                                     ri), (Block("entry", (Const(3, 1, "i64"),), Return(3)),),
                                    "entry", param_modes=("", ""))))),
        ]
        for label, needle, program in more_bads:
            with self.subTest(label=label):
                with self.assertRaises(MirVerifyError) as raised:
                    verify_program(program)
                self.assertIn(needle, str(raised.exception))
        for label, needle, bad_fn in bads:
            with self.subTest(label=label):
                with self.assertRaises(MirVerifyError) as raised:
                    MirProgram((bad_fn,)).verify()
                self.assertIn(needle, str(raised.exception))

        i64_fn = "fn(i64) -> i64"
        ptr_bads = [
            ("fnref_not_fn", "non-function type", fn(
                "fnref_not_fn", (ri,), (FnRef(3, "g", "i64"),), Return(3))),
            ("fnref_dest_type", "dest has type", fn(
                "fnref_dest_type", (ri,), (FnRef(3, "g", i64_fn),), Return(3))),
            ("fnref_empty", "empty callee", fn(
                "fnref_empty", (ri, Local(4, "f", i64_fn)), (FnRef(4, "", i64_fn),), Return(0))),
            ("fnref_unknown", "unknown function", fn(
                "fnref_unknown", (ri, Local(4, "f", i64_fn)), (FnRef(4, "missing", i64_fn),), Return(0))),
            ("fnref_signature", "does not match", fn(
                "fnref_signature", (ri, Local(4, "f", "fn(i64, i64) -> i64")),
                (FnRef(4, "g", "fn(i64, i64) -> i64"),), Return(0))),
            ("invoke_non_fn", "non-function type", fn(
                "invoke_non_fn", (ri, Local(1, "f", "i64")), (Invoke(3, 1, (), "i64"),), Return(3))),
            ("invoke_arity", "passes 0 args", fn(
                "invoke_arity", (i64x, fnptr, ri),
                (FnRef(1, "g", i64_fn), Invoke(3, 1, (), "i64")), Return(3), params=(0,))),
            ("invoke_return", "declares return", fn(
                "invoke_return", (i64x, fnptr, ri),
                (FnRef(1, "g", i64_fn), Invoke(3, 1, (0,), "bool")), Return(3), params=(0,))),
            ("invoke_arg_type", "expected i64", fn(
                "invoke_arg_type", (i64x, fnptr, ri, Local(4, "b", "bool", kind="param")),
                (FnRef(1, "g", i64_fn), Invoke(3, 1, (4,), "i64")), Return(3), params=(0, 4))),
            ("invoke_owned_unowned", "gives away an unowned local", fn(
                "invoke_owned_unowned",
                (Local(0, "s", "String"), Local(1, "f", "fn(String) -> i64"), ri),
                (FnRef(1, "half_str", "fn(String) -> i64"), Invoke(3, 1, (0,), "i64")), Return(3))),
            ("invoke_void_dest", "void Invoke must not have a destination", fn(
                "invoke_void_dest", (i64x, Local(1, "f", "fn(i64)"), ri),
                (FnRef(1, "gvoid", "fn(i64)"), Invoke(3, 1, (0,), None)), Return(3), params=(0,))),
            ("invoke_missing_dest", "non-void Invoke needs a destination", fn(
                "invoke_missing_dest", (i64x, fnptr, ri),
                (FnRef(1, "g", i64_fn), Invoke(None, 1, (0,), "i64")), Return(3), params=(0,))),
            ("invoke_consumed_read", "possibly uninitialized", fn(
                "invoke_consumed_read",
                (Local(0, "s", "String", owned=True), Local(1, "f", "fn(String) -> i64"),
                 Local(2, "out", "i64"), Local(3, "size", "usize")),
                (Builtin(0, "lib_new", (), "String", False, (), ()),
                 FnRef(1, "half_str", "fn(String) -> i64"),
                 Invoke(2, 1, (0,), "i64"),
                 Builtin(3, "__len", (0,), "usize", True, (), ())),
                Return(2))),
        ]
        gvoid = MirFunction("gvoid", (0,), None, (i64x,),
                            (Block("entry", (), Return(None)),), "entry")
        for label, needle, bad_fn in ptr_bads:
            with self.subTest(label=label):
                with self.assertRaises(MirVerifyError) as raised:
                    MirProgram((bad_fn, g, gvoid, half_str)).verify()
                self.assertIn(needle, str(raised.exception))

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
