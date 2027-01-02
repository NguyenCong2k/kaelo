"""Regression tests for the expanded static audit findings."""
from __future__ import annotations

import dataclasses
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from cases import check
from test_mir_pilot import _build, _generate

ROOT = Path(__file__).resolve().parents[1]


def _codes(errors) -> set[str]:
    return {getattr(d.code, "name", str(d.code)) for d in errors}


class AuditCorrectness(unittest.TestCase):
    def _build_both(self, source: str, name: str, *, debug: bool = False):
        outcomes = []
        for pilot in (False, True):
            done, exe = _build(source, f"{name}_{'p' if pilot else 'a'}", pilot=pilot, debug=debug)
            self.assertEqual(0, done.returncode, done.stderr[-1500:])
            ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
            outcomes.append((ran.returncode, ran.stdout, ran.stderr))
        self.assertEqual(outcomes[0], outcomes[1])
        return outcomes[0]

    def test_slice_old_snapshot_and_contract_snapshot_lifetime(self):
        source = """fn set_first(mut s: Slice[int]) -> int
  ensure old(s[0]) == 0 and s[0] == 1 { s[0] = 1
  0 }
fn main() -> int { var v = [0, 2]
 set_first(mut v) }
"""
        typed, text, result, _report = _generate(source, pilot=True, profile="debug")
        self.assertEqual("mir", result.pilot["set_first"])
        self.assertEqual((0, "", ""), self._build_both(source, "snapshot_slice", debug=True))

        from mir import lower_program
        unused = "fn only_len(v: [int]) -> int ensure v.len >= 0 { v.len as int }\n"
        typed, errors = check(unused)
        self.assertEqual([], [d.message for d in errors])
        fn = lower_program(typed, "only_len").function("only_len")
        self.assertFalse([loc.name for loc in fn.locals if loc.name.startswith("_old_")])
        self.assertFalse([ins for block in fn.blocks for ins in block.instructions
                          if getattr(ins, "kind", None) == "__clone"])

        used = "fn keep_len(mut v: [int]) -> int ensure v.len == old(v.len) { var w = v.clone()\n  w.len as int }\n"
        typed, errors = check(used)
        self.assertEqual([], [d.message for d in errors])
        fn = lower_program(typed, "keep_len").function("keep_len")
        old = next(loc for loc in fn.locals if loc.name == "_old_v")
        self.assertTrue(old.owned)
        self.assertTrue(any(type(ins).__name__ == "Drop" and ins.local == old.id
                            for block in fn.blocks if block.label.startswith("ensure_ok")
                            for ins in block.instructions))

    def test_sort_by_fixed_array_abi_and_boolean_intrinsics(self):
        source = """struct Row { a: [int; 2] }
fn sort_rows() -> int {
  var v = [Row { a: [2, 0] }, Row { a: [1, 0] }]
  v.sort_by(|p, q| p.a[0] - q.a[0])
  v[0].a[0]
}
fn predicates(x: float) -> int {
  let a = x.is_nan()
  let b = x.is_inf()
  let c = x.is_finite()
  (a or b or c) as int
}
fn main() { print(sort_rows(), predicates(1.0)) }
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["sort_rows"])
        self.assertEqual("mir", result.pilot["predicates"])
        self.assertEqual((0, "1 1\n", ""), self._build_both(source, "sort_abi"))

    def test_caller_stays_mir_when_callee_body_is_unsupported(self):
        source = """fn helper(n: int) -> int { let c: Channel[int] = Channel.new(1)
 c.send(n)
 n }
fn caller(n: int) -> int { helper(n) + 1 }
fn main() { print(caller(2)) }
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["caller"])
        self.assertNotEqual("mir", result.pilot["helper"])
        self.assertEqual((0, "3\n", ""), self._build_both(source, "caller_fallback"))

    def test_capacity_after_resize_and_extend_matches(self):
        source = """fn cap_resize() -> int {
  var v = [1]
  v.resize(3, 0)
  v.capacity() as int * 10 + v.len as int
}
fn cap_extend() -> int {
  var v: [int] = []
  v.extend_from_slice([1, 2, 3, 4, 5])
  v.capacity() as int * 10 + v.len as int
}
fn main() { print(cap_resize(), cap_extend()) }
"""
        self.assertEqual((0, "33 55\n", ""), self._build_both(source, "capacity"))

    def test_contract_predicate_callback_and_pattern_rules(self):
        cases = {
            "fn f(x: int) -> int require x { 1 }": ("E207_NON_BOOL_CONDITION", "needs a bool"),
            "fn f(x: int) -> int ensure x + 1 { 1 }": ("E207_NON_BOOL_CONDITION", "needs a bool"),
            "fn bump(mut x: int) -> int { x += 1\n x }\n"
            "fn f() -> int { let p: fn(int) -> int = bump\n p(1) }":
                ("E204_TYPE_MISMATCH", "cannot be a function pointer"),
            "fn apply(f: fn() -> int) -> int { f() }\n"
            "fn f(g: fn() -> int) -> int ensure apply(g) == 0 { g() }":
                ("E215_IMPURE_CONTRACT", "call through a function value"),
            "enum E { V { a: int, b: int } }\n"
            "fn f(e: E) -> int { match e { E.V { a: 1, a: 2 } => 1, _ => 0 } }":
                ("E217_DUPLICATE_DEFINITION", "stands twice"),
        }
        for source, (code, phrase) in cases.items():
            with self.subTest(source=source):
                _typed, errors = check(source)
                self.assertIn(code, _codes(errors))
                self.assertTrue(any(phrase in d.message for d in errors), [d.message for d in errors])

    def test_default_argument_helpers_are_distinct_per_type(self):
        with tempfile.TemporaryDirectory(prefix="kaelo-defaults-") as tmp:
            folder = Path(tmp)
            (folder / "a.klo").write_text(
                "const K1: int = 10\nconst K2: int = 20\n"
                "pub struct A { pub fn get(n: int = K1) -> int { n } }\n"
                "pub struct B { pub fn get(n: int = K2) -> int { n } }\n", encoding="utf-8")
            (folder / "b.klo").write_text(
                'import "a.klo" as a\nfn main() { print(a.A {}.get(), a.B {}.get()) }\n', encoding="utf-8")
            for extra in ([], ["--interp"]):
                done = subprocess.run([sys.executable, "-B", str(ROOT / "kaelo.py"), "run",
                                       str(folder / "b.klo"), *extra], capture_output=True, text=True,
                                      encoding="utf-8", timeout=120)
                self.assertEqual((0, "10 20\n"), (done.returncode, done.stdout), extra)

    def test_prover_helper_write_totality_safety_and_higham_constant_loop(self):
        from tools.prove import Prover
        from tools.safety import analyze_function
        source = """fn apply(f: fn(int) -> int, x: int) -> int { f(x) }
fn safe_read(i: int) -> bool { let a = [1, 2, 3]
  let _x = a[i]
  true }
fn safe_write(i: int) -> bool { var a = [1, 2, 3]
  a[i] = 0
  true }
fn fr(i: int) -> int ensure safe_read(i) { i }
fn fw(i: int) -> int ensure safe_write(i) { i }
fn seq_sum_const(a: [float; 4]) -> float { var s = 0.0
  for i in 0..4 { s += a[i] }
  s }
fn par_sum_const(a: [float; 4]) -> float
  require forall x in a: x >= -10.0 and x <= 10.0
  ensure (result - seq_sum_const(a)).abs() <= 0.000001
{ var s = 0.0
  parallel for i in 0..4 { s += a[i] }
  s }
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        entry = analyze_function(typed, "apply")
        self.assertEqual("unknown", entry["status"])
        self.assertIn("call", {item["kind"] for item in entry["unknown"]})
        prover = Prover(typed)
        self.assertEqual([False], [p.proven for p in prover.promises("fr")[0]])
        self.assertEqual([False], [p.proven for p in prover.promises("fw")[0]])
        self.assertEqual([True], [p.proven for p in prover.promises("par_sum_const")[0]])

    def test_length_equality_certificate_rejects_reassigned_local(self):
        from mir import MirProgram, MirVerifyError, lower_program, verify_program
        from mir.ir import Compare, Const
        source = """fn f(a: Slice[int], b: Slice[int]) -> int {
  var s = 0
  if a.len == b.len {
    for i in 0..a.len { s += b[i] }
  }
  s
}
"""
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        prog = lower_program(typed, "f")
        fn = prog.function("f")
        verify_program(prog)
        entry = next(block for block in fn.blocks if block.label == "entry")
        cmp = next(ins for ins in entry.instructions if isinstance(ins, Compare) and ins.op == "==")
        length_local = cmp.right
        locals_ = tuple(dataclasses.replace(loc, mutable=True) if loc.id == length_local else loc
                        for loc in fn.locals)
        blocks = tuple(dataclasses.replace(b, instructions=b.instructions + (Const(length_local, 0, "usize"),))
                       if b.label == "then" else b for b in fn.blocks)
        bad = dataclasses.replace(fn, locals=locals_, blocks=blocks)
        with self.assertRaises(MirVerifyError):
            verify_program(MirProgram((bad,), prog.structs, prog.enums, prog.owning))

    def test_verifier_tracks_variants_and_dropped_aliases(self):
        from mir import (Alias, Block, Branch, Const, Drop, EnumDef, EnumTest, GetField, GetVariantField,
                         Local, MakeEnum, MakeStruct, MirFunction, MirProgram, MirVerifyError, Return,
                         StructDef, verify_program)
        edef = EnumDef("E", (("A", ("i64",)), ("B", ("i64",))))
        good = MirProgram((MirFunction("f", (0,), "i64", (Local(0, "e", "E", kind="param"),
                          Local(1, "t", "bool"), Local(2, "o", "i64"), Local(3, "z", "i64")),
                          (Block("entry", (EnumTest(1, 0, "E", 1),), Branch(1, "yes", "no")),
                           Block("yes", (GetVariantField(2, 0, "E", 1, 0),), Return(2)),
                           Block("no", (Const(3, 0, "i64"),), Return(3))), "entry"),), enums=(edef,))
        verify_program(good)
        bad_variant = MirProgram((MirFunction("f", (0,), "i64", (Local(0, "e", "E", kind="param"),
                              Local(1, "o", "i64")),
                              (Block("entry", (GetVariantField(1, 0, "E", 0, 0),), Return(1)),), "entry"),),
                              enums=(edef,))
        with self.assertRaises(MirVerifyError):
            verify_program(bad_variant)
        sdef = StructDef("S", (("x", "i64"),))
        alias_bad = MirProgram((MirFunction("f", (), "i64", (Local(0, "s", "S", owned=True),
                                Local(1, "a", "S"), Local(2, "x", "i64"), Local(3, "v", "i64")),
                                (Block("entry", (Const(2, 1, "i64"), MakeStruct(0, "S", (2,)), Alias(1, 0),
                                                Drop(0), GetField(3, 1, "S", 0)), Return(3)),), "entry"),),
                                structs=(sdef,), owning=frozenset({"S"}))
        with self.assertRaises(MirVerifyError):
            verify_program(alias_bad)

    def test_verifier_move_updates_discriminant_dataflow(self):
        from mir import (Alias, Block, Branch, Const, Copy, EnumDef, EnumTest, GetVariantField, Jump, Local,
                         MakeEnum, MirFunction, MirProgram, MirVerifyError, Move, ReleaseVariant, Return,
                         verify_program)
        edef = EnumDef("E", (("A", ("i64",)), ("B", ("i64",))))

        def run(locals_, blocks, *, owning=frozenset(), ret="i64"):
            program = MirProgram((MirFunction("f", (), ret, tuple(locals_), tuple(blocks), "entry"),),
                                 enums=(edef,), owning=owning)
            verify_program(program)

        def base_locals():
            return [Local(0, "y", "E", mutable=True), Local(1, "x", "E"),
                    Local(2, "t", "bool"), Local(3, "o", "i64", mutable=True),
                    Local(4, "a", "i64"), Local(5, "b", "i64")]

        forged = (
            Block("entry", (Const(4, 1, "i64"), Const(5, 2, "i64"), MakeEnum(0, "E", 0, (4,)),
                            MakeEnum(1, "E", 1, (5,)), EnumTest(2, 0, "E", 0)), Branch(2, "yes", "no")),
            Block("yes", (Move(0, 1), GetVariantField(3, 0, "E", 0, 0)), Return(3)),
            Block("no", (Const(3, 0, "i64"),), Return(3)),
        )
        with self.assertRaises(MirVerifyError):
            run(base_locals(), forged)

        valid = (Block("entry", (Const(2, False, "bool"), Const(4, 1, "i64"), Const(5, 2, "i64"),
                                 MakeEnum(0, "E", 0, (4,)), MakeEnum(1, "E", 1, (5,)), Move(0, 1),
                                 GetVariantField(3, 0, "E", 1, 0)), Return(3)),)
        run(base_locals(), valid)
        copy_valid = (Block("entry", (Const(2, False, "bool"), Const(4, 1, "i64"), Const(5, 2, "i64"),
                                      MakeEnum(0, "E", 0, (4,)), MakeEnum(1, "E", 1, (5,)), Copy(0, 1),
                                      GetVariantField(3, 0, "E", 1, 0)), Return(3)),)
        run(base_locals(), copy_valid)

        merge_bad = (
            Block("entry", (Const(4, 1, "i64"), Const(5, 2, "i64"), MakeEnum(0, "E", 0, (4,)),
                            MakeEnum(1, "E", 1, (5,)), EnumTest(2, 1, "E", 1)), Branch(2, "yes", "no")),
            Block("yes", (Move(0, 1),), Jump("join")),
            Block("no", (), Jump("join")),
            Block("join", (GetVariantField(3, 0, "E", 0, 0),), Return(3)),
        )
        with self.assertRaises(MirVerifyError):
            run(base_locals(), merge_bad)

        owned_locals = [Local(0, "y", "E", mutable=True, owned=True), Local(1, "x", "E", owned=True),
                        Local(2, "a", "i64"), Local(3, "b", "i64")]

        def release_case(variant):
            return (Block("entry", (Const(2, 1, "i64"), Const(3, 2, "i64"), MakeEnum(0, "E", 0, (2,)),
                                    MakeEnum(1, "E", 1, (3,)), Move(0, 1),
                                    ReleaseVariant(0, "E", variant, ())), Return(None)),)

        with self.assertRaises(MirVerifyError):
            run(owned_locals, release_case(0), owning=frozenset({"E"}), ret=None)
        run(owned_locals, release_case(1), owning=frozenset({"E"}), ret=None)

        def alias_locals():
            return [Local(0, "y", "E", mutable=True), Local(1, "x", "E"), Local(2, "al", "E"),
                    Local(3, "o", "i64"), Local(4, "a", "i64"), Local(5, "b", "i64")]

        def alias_case(variant):
            return (Block("entry", (Const(4, 1, "i64"), Const(5, 2, "i64"), MakeEnum(0, "E", 0, (4,)),
                                    Alias(2, 0), MakeEnum(1, "E", 1, (5,)), Move(0, 1),
                                    GetVariantField(3, 2, "E", variant, 0)), Return(3)),)

        run(alias_locals(), alias_case(1))
        with self.assertRaises(MirVerifyError):
            run(alias_locals(), alias_case(0))

        same_locals = [Local(0, "y", "E", mutable=True), Local(1, "al", "E", mutable=True),
                       Local(2, "o", "i64"), Local(3, "a", "i64")]
        same_root = (Block("entry", (Const(3, 1, "i64"), MakeEnum(0, "E", 0, (3,)), Alias(1, 0),
                                     MakeEnum(0, "E", 0, (3,)), Move(1, 0),
                                     GetVariantField(2, 1, "E", 0, 0)), Return(2)),)
        run(same_locals, same_root)

    def test_mcp_json_truncation_stays_json_and_fails(self):
        from tools.mcp import LONGEST, bounded
        payload = json.dumps({"ok": True, "text": "x" * (LONGEST + 10)})
        says, fine = bounded(payload, True, as_json=True)
        self.assertFalse(fine)
        decoded = json.loads(says)
        self.assertFalse(decoded["ok"])
        self.assertTrue(decoded["truncated"])

    def test_replace_fn_refuses_when_file_changes_during_check(self):
        from tools import fmt
        from tools.check import examined as real_examined
        from tools.report import Refused
        with tempfile.TemporaryDirectory(prefix="kaelo-replace-") as tmp:
            folder = Path(tmp)
            target = folder / "case.klo"
            target.write_text("fn f(n: int) -> int { n }\n", encoding="utf-8")
            new = folder / "new.klo"
            new.write_text("fn f(n: int) -> int { n + 1 }\n", encoding="utf-8")
            ns = SimpleNamespace(file=str(target), new=str(new), name="f",
                                 allow_contract_change=False, strict=False, json_mode=False,
                                 project_path=None, include_dirs=[])
            changed = "fn f(n: int) -> int { n + 2 }\n"

            def racing(*args, **kwargs):
                target.write_text(changed, encoding="utf-8")
                return {"broken": [], "imported_broken": [], "holes": []}

            with mock.patch("tools.check.examined", side_effect=racing):
                with self.assertRaises(Refused):
                    fmt.replace_fn(ns)
            self.assertEqual(changed, target.read_text(encoding="utf-8"))

    def test_lsp_rechecks_imported_file_revision(self):
        from tools.lsp import Server, Text
        from syntax.modules import instead
        with tempfile.TemporaryDirectory(prefix="kaelo-lsp-import-") as tmp:
            folder = Path(tmp)
            imported = folder / "a.klo"
            imported.write_text("pub struct S { x: int }\n", encoding="utf-8")
            source = folder / "b.klo"
            content = 'import "a.klo" as a\nfn f(s: a.S) -> int { s.x }\n'
            source.write_text(content, encoding="utf-8")
            text = Text(source.as_uri(), content)
            server = Server(lambda _message: None)
            server.open[text.uri] = text
            try:
                first = server.program(text)
                self.assertIsNotNone(first)
                imported.write_text("pub struct S { x: int, y: int }\n", encoding="utf-8")
                second = server.program(text)
                self.assertIsNot(first, second)
                key = next(name for name in second.structs if name.endswith("S"))
                self.assertEqual(("x", "y"), tuple(name for name, _type in second.structs[key]))
            finally:
                instead.clear()

    def test_win64_target_triple_and_emit_ll_project_output(self):
        source = "fn main() -> int { 7 }\n"
        _typed, text, _result, _report = _generate(source, pilot=False, target="win64")
        self.assertIn('target triple = "x86_64-pc-windows-msvc"', text)
        with tempfile.TemporaryDirectory(prefix="kaelo-project-ll-") as tmp:
            folder = Path(tmp)
            (folder / "kaelo.toml").write_text('[project]\nname = "p"\nentry = "p.klo"\n', encoding="utf-8")
            (folder / "p.klo").write_text("fn main() { print(1) }\n", encoding="utf-8")
            build_dir = folder / "build" / "release"
            build_dir.mkdir(parents=True)
            sentinel = build_dir / "p.dll"
            sentinel.write_bytes(b"keep this dll")
            done = subprocess.run([sys.executable, "-B", str(ROOT / "kaelo.py"), "build",
                                   "--project", str(folder / "kaelo.toml"), "--emit=ll"],
                                  capture_output=True, text=True, encoding="utf-8", timeout=120)
            self.assertEqual(0, done.returncode, done.stdout + done.stderr)
            self.assertEqual(b"keep this dll", sentinel.read_bytes())
            self.assertTrue((build_dir / "p.ll").is_file())


if __name__ == "__main__":
    unittest.main()
