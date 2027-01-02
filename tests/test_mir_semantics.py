"""Đợt 3: MIR semantics by instruction group, boundary cases, and deliberate corruption."""
from __future__ import annotations

import dataclasses
import random
import unittest

from cases import check
from interp.machine import ContractViolation, Interpreter, KaeloRuntimeError
from tools.autotest import Values
from mir import (
    Binary, Block, Builtin, Call, Cast, Const, Copy, Drop, Forget, FnRef, GetField, GetTuple,
    Invoke, Local, MirFunction, MirProgram, MirVerifyError, Move, Return, StructDef, TextLength,
    Trap, Unary, lower_program, run, verify_program,
)
from mir.interpret import MirTrap


def _source(*lines: str) -> str:
    return "\n".join(lines) + "\n"


def _lower(source: str, *names: str):
    typed, errors = check(source)
    assert not errors, [d.message for d in errors]
    program = lower_program(typed, list(names))
    program.verify()
    return typed, program


def _ast(typed, name, args):
    vm = Interpreter(typed)
    tf = typed.functions[name]
    kinds = [tf.param_types.get(p.node_id, p.type) for p in tf.ast.params]
    values = Values(typed, (), (), random.Random(0))
    try:
        given = [values.give(vm, a, k) for a, k in zip(args, kinds)]
        return ("ok", vm.call_function(name, given, [p.mode == "inout" for p in tf.ast.params]))
    except (KaeloRuntimeError, ContractViolation) as exc:
        return ("trap", str(exc))


def _mir(program, name, args):
    try:
        return ("ok", run(program, name, list(args)))
    except MirTrap as exc:
        return ("trap", str(exc))


def _fn(name, locals_, instructions, terminator, *, ret="i64", params=(), modes=(), evidence=()):
    return MirFunction(name, tuple(params), ret, tuple(locals_),
                       (Block("entry", tuple(instructions), terminator),), "entry",
                       param_modes=tuple(modes), check_evidence=tuple(evidence))


class MirSemantics(unittest.TestCase):
    def _parity(self, typed, program, name, args, expected=None, trap=False):
        a, m = _ast(typed, name, args), _mir(program, name, args)
        self.assertEqual(a[0], "trap" if trap else "ok", (name, args, a, m))
        self.assertEqual(m[0], a[0], (name, args, a, m))
        if not trap:
            self.assertEqual(a[1], m[1], (name, args, a, m))
            if expected is not None:
                self.assertEqual(expected, m[1], (name, args))

    # ---- integer arithmetic -------------------------------------------------
    def test_integer_arithmetic_boundaries_and_tampered_operands(self):
        lo, hi = -(1 << 63), (1 << 63) - 1
        source = _source(
            "fn add(a: int, b: int) -> int { a + b }",
            "fn wrap(a: int, b: int) -> int { a +% b }",
            "fn div(a: int, b: int) -> int { a / b }",
            "fn rem(a: int, b: int) -> int { a % b }",
            "fn shift(a: int, b: int) -> int { a << b }",
            "fn neg(a: int) -> int { -a }",
            "fn cast_u8(x: int) -> u8 { x as u8 }",
            "fn checked(n: int) -> int { let x: usize = n\n x as int }",
        )
        typed, program = _lower(source, "add", "wrap", "div", "rem", "shift", "neg", "cast_u8", "checked")
        cases = [
            ("add", (hi - 1, 1), hi, False), ("add", (hi, 1), None, True),
            ("add", (lo, -1), None, True),
            ("wrap", (hi, 1), lo, False), ("wrap", (lo, -1), hi, False),
            ("div", (-7, 3), -2, False), ("div", (7, -3), -2, False),
            ("div", (1, 0), None, True), ("div", (lo, -1), None, True),
            ("rem", (-7, 3), -1, False), ("rem", (1, 0), None, True),
            ("rem", (lo, -1), None, True),
            ("shift", (1, 62), 1 << 62, False), ("shift", (1, 64), None, True),
            ("shift", (1, -1), None, True),
            ("neg", (5,), -5, False), ("neg", (lo,), None, True),
            ("cast_u8", (300,), 44, False), ("cast_u8", (-1,), 255, False),
            ("checked", (5,), 5, False), ("checked", (-1,), None, True),
        ]
        for name, args, expected, trap in cases:
            with self.subTest(name=name, args=args):
                self._parity(typed, program, name, args, expected, trap)

        # Deliberately malformed scalar MIR is rejected by the verifier.
        a = Local(0, "a", "i64", kind="param")
        b = Local(1, "b", "i64", kind="param")
        flag = Local(2, "p", "bool", kind="param")
        out_i = Local(3, "r", "i64")
        out_b = Local(4, "r", "bool")
        bad = [
            _fn("bad_op", (a, b, out_i), (Binary(3, "**", 0, 1, "i64"),), Return(3), params=(0, 1)),
            _fn("bad_type", (a, b, out_i), (Binary(3, "+", 0, 1, "bool"),), Return(3), params=(0, 1)),
            _fn("bad_unary", (flag, out_b), (Unary(4, "~", 2, "bool"),), Return(4), ret="bool", params=(2,)),
            _fn("bad_cast", (a, out_i), (Cast(3, 0, "i64", "f64", True),), Return(3), params=(0,)),
            _fn("bad_const", (out_i,), (Const(3, hi + 1, "i64"),), Return(3)),
        ]
        for fn in bad:
            with self.subTest(fn=fn.name), self.assertRaises(MirVerifyError):
                verify_program(MirProgram((fn,)))

        # A const_arith_safe certificate is checked independently against the CFG.
        facts = (("guard", "overflow"), ("op", "+"), ("rule", "const_arith_safe"),
                 ("rule_version", 1), ("status", "proven_sema"), ("typ", "i64"))
        good = _fn("cert", (Local(0, "a", "i64"), Local(1, "b", "i64"), Local(2, "r", "i64")),
                   (Const(0, 40, "i64"), Const(1, 2, "i64"), Binary(2, "+", 0, 1, "i64", site=7)),
                   Return(2), evidence=((7, facts),))
        verify_program(MirProgram((good,)))
        overflow = dataclasses.replace(good, blocks=(Block("entry", (
            Const(0, hi, "i64"), Const(1, 1, "i64"), Binary(2, "+", 0, 1, "i64", site=7)),
            Return(2)),))
        with self.assertRaisesRegex(MirVerifyError, "check_evidence"):
            verify_program(MirProgram((overflow,)))

    # ---- array read / write -------------------------------------------------
    def test_array_read_write_boundaries_and_index_metadata(self):
        source = _source(
            "fn at(v: [int], i: int) -> int { v[i] }",
            "fn set(mut v: [int], i: int, x: int) -> int { v[i] = x\n v[i] }",
            "fn map_set(k: int, x: int) -> int { var m: Map[int, int] = {}\n m[k] = x\n m[k] }",
        )
        typed, program = _lower(source, "at", "set", "map_set")
        for name, args, expected, trap in [
            ("at", ([1, 2, 3], 0), 1, False), ("at", ([1, 2, 3], 2), 3, False),
            ("at", ([], 0), None, True), ("at", ([1], 1), None, True),
            ("at", ([1], -1), None, True),
            ("set", ([1, 2, 3], 1, 9), 9, False), ("set", ([], 0, 9), None, True),
            ("set", ([1], 1, 9), None, True), ("set", ([1], -1, 9), None, True),
            ("map_set", (1, 7), 7, False),
        ]:
            with self.subTest(name=name, args=args):
                self._parity(typed, program, name, args, expected, trap)

        # The lowered checked read carries check_site and can be tampered with.
        lowered = program.function("at")
        get = next(i for b in lowered.blocks for i in b.instructions
                   if isinstance(i, Builtin) and i.kind == "__getitem")
        site = dict(get.meta)["check_site"]
        evidence = lowered.check_evidence
        for label, meta, text in (
            ("missing provenance", (), "needs check_site evidence or internal=True"),
            ("both provenance kinds", (("check_site", site), ("internal", True)), "both check_site and internal"),
            ("non-bool internal", (("internal", "yes"),), "internal metadata must be a bool"),
        ):
            with self.subTest(label=label):
                changed = dataclasses.replace(get, meta=meta)
                block = next(b for b in lowered.blocks if get in b.instructions)
                new_blocks = tuple(dataclasses.replace(b, instructions=tuple(changed if x is get else x for x in b.instructions))
                                   if b is block else b for b in lowered.blocks)
                fn = dataclasses.replace(lowered, blocks=new_blocks, check_evidence=evidence)
                with self.assertRaisesRegex(MirVerifyError, text):
                    verify_program(MirProgram((fn, *[f for f in program.functions if f.name != "at"]),
                                              program.structs, program.enums, program.owning))

        # A malformed write index provenance is rejected too; an internal index is accepted.
        write_site = next(i for b in program.function("set").blocks for i in b.instructions
                          if isinstance(i, Builtin) and i.kind == "__setitem")
        self.assertIn("check_site", dict(write_site.meta))
        internal = _fn("internal_read",
                       (Local(0, "v", "Vec[i64]", kind="param"), Local(1, "i", "usize", kind="param"),
                        Local(2, "x", "i64")),
                       (Builtin(2, "__getitem", (0, 1), "i64", True, (), (("internal", True),)),),
                       Return(2), params=(0, 1))
        verify_program(MirProgram((internal,)))
        self.assertTrue(any(isinstance(i, Builtin) and i.kind == "lib_insert" and not i.meta
                            for b in program.function("map_set").blocks for i in b.instructions))

    # ---- Move / Copy / Alias / extractors ----------------------------------
    def test_move_copy_alias_and_extractor_rules(self):
        vec = "Vec[i64]"
        text = "String"
        take_len = _fn(
            "take_len", (Local(0, "s", text, kind="param", owned=True),
                         Local(1, "n", "usize", owned=False)),
            (TextLength(1, 0, text),), Return(1), ret="usize", params=(0,), modes=("",),
        )
        verified = _fn(
            "verified",
            (Local(0, "s", text, kind="param", owned=True),
             Local(1, "t", text, owned=True), Local(2, "n", "usize")),
            (Move(1, 0), TextLength(2, 1, text)), Return(2), ret="usize", params=(0,), modes=("",),
        )
        verify_program(MirProgram((verified, take_len)))
        self.assertEqual(3, run(MirProgram((verified, take_len)), "verified", ["abc"]))

        # Copying an unowned scalar and borrowing an owned value are allowed.
        lent = _fn("lent",
                   (Local(0, "s", text, kind="param", owned=True),
                    Local(1, "view", text, owned=False), Local(2, "n", "usize")),
                   (Copy(1, 0), TextLength(2, 1, text)), Return(2), ret="usize", params=(0,), modes=("",))
        verify_program(MirProgram((lent,)))
        self.assertEqual(3, run(MirProgram((lent,)), "lent", ["abc"]))

        # Dropping an already moved-from owned local is a documented no-op; dropping a scalar is not.
        moved_then_dropped = _fn(
            "moved_then_dropped",
            (Local(0, "s", text, kind="param", owned=True),
             Local(1, "t", text, owned=True), Local(2, "r", "i64")),
            (Move(1, 0), Drop(0), Drop(1), Const(2, 7, "i64")), Return(2),
            params=(0,), modes=("",),
        )
        verify_program(MirProgram((moved_then_dropped,)))
        self.assertEqual(7, run(MirProgram((moved_then_dropped,)), "moved_then_dropped", ["abc"]))

        bad = [
            ("self move", _fn("self_move",
                              (Local(0, "s", vec, kind="param", owned=True),),
                              (Move(0, 0),), Return(None), ret=None, params=(0,), modes=("",))),
            ("copy two owners", _fn("copy_two_owners",
                                    (Local(0, "s", vec, kind="param", owned=True),
                                     Local(1, "t", vec, owned=True)),
                                    (Copy(1, 0),), Return(None), ret=None, params=(0,), modes=("",))),
            ("drop scalar", _fn("drop_scalar", (Local(0, "x", "i64", kind="param"),),
                                (Drop(0),), Return(None), ret=None, params=(0,))),
            ("forget unowned", _fn("forget_unowned",
                                   (Local(0, "x", vec, kind="param"),),
                                   (Forget(0),), Return(None), ret=None, params=(0,), modes=("read",))),
            ("read after move", _fn("read_after_move",
                                    (Local(0, "s", text, kind="param", owned=True),
                                     Local(1, "t", text, owned=True), Local(2, "n", "usize")),
                                    (Move(1, 0), TextLength(2, 0, text)), Return(2), ret="usize",
                                    params=(0,), modes=("",))),
        ]
        for label, fn in bad:
            with self.subTest(label=label), self.assertRaises(MirVerifyError):
                verify_program(MirProgram((fn,)))

        box = StructDef("Box", (("s", text),))
        pair = "(String, i64)"
        for label, fn in (
            ("field alias owned",
             _fn("field_alias",
                 (Local(0, "b", "Box", kind="param"), Local(1, "s", text, owned=True)),
                 (GetField(1, 0, "Box", 0, True),), Return(None), ret=None, params=(0,), modes=("read",))),
            ("tuple alias owned",
             _fn("tuple_alias",
                 (Local(0, "p", pair, kind="param"), Local(1, "s", text, owned=True)),
                 (GetTuple(1, 0, 0, True),), Return(None), ret=None, params=(0,), modes=("read",))),
        ):
            with self.subTest(label=label):
                with self.assertRaisesRegex(MirVerifyError, "alias dest .* must not be owned"):
                    verify_program(MirProgram((fn,), structs=(box,)))

    # ---- Drop runs destructors ---------------------------------------------
    def test_drop_runs_destructors_and_read_after_drop_is_rejected(self):
        source = _source(
            "struct D { n: int",
            "  mut fn drop() { if self.n > 0 { panic(\"drop\") } } }",
            "fn held(x: int) -> int { let d = D { n: x }",
            "  d.n }",
        )
        typed, program = _lower(source, "held")
        self._parity(typed, program, "held", (0,), 0, False)
        self._parity(typed, program, "held", (1,), None, True)

    # ---- Call / Invoke / inout ---------------------------------------------
    def test_call_invoke_inout_and_owned_argument_rules(self):
        source = _source(
            "fn bump(mut x: int) -> int { x += 1\n x }",
            "fn both(mut a: int, mut b: int) -> int { a += 1\n b += 2\n a * 10 + b }",
            "fn caller(x: int, y: int) -> int { var a = x\n var b = y\n let r = both(mut a, mut b)\n r + a * 100 + b * 1000 }",
        )
        typed, program = _lower(source, "bump", "both", "caller")
        self._parity(typed, program, "bump", (4,), 5, False)
        self._parity(typed, program, "bump", ((1 << 63) - 1,), None, True)
        self._parity(typed, program, "caller", (2, 3), 35 + 300 + 5000, False)
        self._parity(typed, program, "caller", ((1 << 63) - 1, 0), None, True)

        text = "String"
        take = _fn("take", (Local(0, "s", text, kind="param", owned=True), Local(1, "n", "usize")),
                   (TextLength(1, 0, text),), Return(1), ret="usize", params=(0,), modes=("",))
        read = _fn("read", (Local(0, "s", text, kind="param"), Local(1, "n", "usize")),
                   (TextLength(1, 0, text),), Return(1), ret="usize", params=(0,), modes=("read",))
        owned = _fn("owned", (Local(0, "s", text, owned=True), Local(1, "n", "usize")),
                    (Const(0, "abc", text), Call(1, "take", (0,), "usize")), Return(1),
                    ret="usize")
        verify_program(MirProgram((owned, take, read)))
        self.assertEqual(3, run(MirProgram((owned, take, read)), "owned"))

        read_owned = _fn("read_owned",
                         (Local(0, "s", text, owned=True), Local(1, "n", "usize"), Local(2, "m", "usize")),
                         (Const(0, "abc", text), Call(1, "read", (0,), "usize"),
                          TextLength(2, 0, text)), Return(1), ret="usize")
        # A read parameter does not consume its owned argument; reading it after the call is valid.
        verify_program(MirProgram((read_owned, read)))
        self.assertEqual(3, run(MirProgram((read_owned, read)), "read_owned"))

        # A call whose owned argument is read afterwards is rejected.
        consumed = _fn("consumed",
                       (Local(0, "s", text, owned=True), Local(1, "n", "usize"), Local(2, "m", "usize")),
                       (Const(0, "abc", text), Call(1, "take", (0,), "usize"),
                        TextLength(2, 0, text)), Return(1), ret="usize")
        with self.assertRaisesRegex(MirVerifyError, "possibly uninitialized local 0"):
            verify_program(MirProgram((consumed, take)))

        # Owned return needs an owning destination for Call and Invoke.
        maker = _fn("maker", (), (Const(0, "x", text),), Return(0), ret=text)
        call_dest = _fn("call_dest", (Local(0, "s", text),),
                        (Call(0, "maker", (), text),), Return(None), ret=None)
        with self.assertRaisesRegex(MirVerifyError, "returns owned String into unowned local"):
            verify_program(MirProgram((call_dest, maker)))
        sig = f"fn() -> {text}"
        invoke_dest = _fn("invoke_dest", (Local(0, "f", sig), Local(1, "s", text)),
                          (FnRef(0, "maker", sig), Invoke(1, 0, (), text)), Return(None), ret=None)
        with self.assertRaisesRegex(MirVerifyError, "returns owned String into unowned local"):
            verify_program(MirProgram((invoke_dest, maker)))

        # Duplicate inout targets/arguments are rejected.
        two = _fn("two",
                  (Local(0, "a", "i64", mutable=True, kind="param"),
                   Local(1, "b", "i64", mutable=True, kind="param")),
                  (), Return(None), ret=None, params=(0, 1), modes=("inout", "inout"))
        for label, call in (
            ("duplicate target", Call(None, "two", (0, 1), None, ((0, 0), (1, 0)))),
            ("duplicate argument", Call(None, "two", (0, 0), None, ((0, 0), (1, 0)))),
        ):
            caller = _fn("dup", (Local(0, "x", "i64", mutable=True, kind="param"),
                                 Local(1, "y", "i64", mutable=True, kind="param")),
                         (call,), Return(None), ret=None, params=(0, 1))
            with self.subTest(label=label), self.assertRaises(MirVerifyError):
                verify_program(MirProgram((caller, two)))

        # Even without explicit param_modes, an owned by-value parameter consumes its argument.
        legacy = MirFunction("legacy", (0,), None,
                             (Local(0, "s", text, kind="param", owned=True),),
                             (Block("entry", (Drop(0),), Return(None)),), "entry")
        caller = _fn("legacy_caller", (Local(0, "s", text, kind="param"),),
                     (Call(None, "legacy", (0,), None),), Return(None), ret=None,
                     params=(0,), modes=("read",))
        with self.assertRaisesRegex(MirVerifyError, "gives away an unowned local 0"):
            verify_program(MirProgram((caller, legacy)))

    # ---- one final check: metadata in the verifier is not a substitute for runtime traps ----
    def test_runtime_traps_are_kept_for_verified_programs(self):
        program = MirProgram((_fn("trap_here", (), (), Trap("kept"), ret=None),))
        verify_program(program)
        out = _mir(program, "trap_here", ())
        self.assertEqual("trap", out[0])
        self.assertIn("kept", out[1])


if __name__ == "__main__":
    unittest.main()
