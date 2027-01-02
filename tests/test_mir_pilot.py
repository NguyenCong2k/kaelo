"""Stage 4: per-function MIR -> LLVM pilot, equivalence with AST codegen, and fallback reporting."""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from cases import check

ROOT = Path(__file__).resolve().parents[1]
CLI = [sys.executable, "-B", str(ROOT / "kaelo.py")]
EXE = ".exe" if os.name == "nt" else ".out"


def _generate(source: str, *, pilot: bool, profile: str = "release", target: str | None = None):
    from codegen import generate
    from core.config import BuildConfig, ContractPlan
    from tools.compile import plan_contracts

    typed, errors = check(source)
    assert not errors, [d.message for d in errors]
    target = target or ("win64" if os.name == "nt" else "linux64")
    cfg = BuildConfig(target=target, profile=profile, clang_flags=(), mir_pilot=pilot)
    if profile == "debug":
        plan = ContractPlan()
    else:
        plan, _doubts, _calls = plan_contracts(typed, "exe", False, False, cfg)
    text, wrong, result = generate(typed, cfg, contract_plan=plan)
    assert not wrong, wrong
    return typed, text, result, result.decision_log.report(cfg)


def _build(source: str, name: str, *, pilot: bool, debug: bool) -> tuple[subprocess.CompletedProcess, Path]:
    """Build a native executable; `pilot=False` is the independent AST-codegen oracle used by tests."""
    from core.layout import host_target
    from tools.compile import compile_program
    from tools.front import Front

    folder = Path(tempfile.mkdtemp(prefix="kaelo-pilot-build-"))
    source_path = folder / "case.klo"
    source_path.write_text(source, encoding="utf-8", newline="\n")
    exe = folder / (name + EXE)
    target = host_target() or "win64"
    try:
        profile = "debug" if debug else "release"
        checked = Front(str(source_path)).read(mode=profile, target=target)
        compile_program(checked, exe, "exe", target=target, profile=profile, mir_pilot=pilot)
        return subprocess.CompletedProcess([], 0, "", ""), exe
    except Exception as wrong:
        return subprocess.CompletedProcess([], 1, str(wrong), ""), exe


SUCCESS_SOURCE = """fn add_i64(a: int, b: int) -> int { a + b }
fn arith_i32(a: i32, b: i32) -> i32 {
  let sum = a + b
  (sum * (2 as i32)) - (b / (3 as i32)) + (b % (5 as i32))
}
fn wrap8(a: u8, b: u8) -> u8 { (a *% b) +% (a -% b) }
fn bitmix(x: u64) -> u64 { (x >> 3) ^ (x & 255) | (x << 2) }
fn cmp_bool(a: int, b: int) -> bool { a < b and b != 0 or not (a == b) }
fn choose(a: int, b: int) -> int { if a > b { a } else { b } }
fn fact(n: int) -> int {
  var s = 1
  var i = 2
  while i <= n { s = s * i
    i += 1 }
  s
}
fn loop_ctrl(n: int) -> int {
  var s = 0
  for i in 0..n { if i == 2 { continue }
    if i == 7 { break }
    s += i as int }
  s
}
fn sum_slice(v: Slice[int]) -> int {
  var s = 0
  for i in 0..v.len { s += v[i] }
  s
}
fn sum_slice_n(v: Slice[int], n: usize) -> int {
  var s = 0
  for i in 0..n { s += v[i] }
  s
}
fn read_at(v: Slice[int], i: usize) -> int { v[i] }
fn fill_slice(mut v: Slice[int], x: int) {
  for i in 0..v.len { v[i] = x }
}
fn set_at(mut v: Slice[int], i: usize, x: int) { v[i] = x }
fn sum_squares(v: Slice[int], n: usize) -> int {
  var s = 0
  for i in 0..n { let x = v[i]
    if x > 0 { s += x * x } else { s -= x } }
  s
}
fn main() -> int {
  print(add_i64(40, 2), arith_i32(100 as i32, -7 as i32), wrap8(200 as u8, 13 as u8))
  print(bitmix(123456789 as u64), cmp_bool(2, 3), cmp_bool(3, 3), choose(-4, 9))
  print(fact(10), loop_ctrl(12))
  var a = [3, -2, 5, 4]
  let view = a.as_slice()
  print(sum_slice(view), sum_slice_n(view, 3), read_at(view, 2), sum_squares(view, 4))
  var mut_view = a.as_mut_slice()
  fill_slice(mut mut_view, 2)
  set_at(mut mut_view, 1, 8)
  print(sum_slice(view), a[1], sum_squares(view, 4))
  0
}
"""


class MirPilot(unittest.TestCase):
    def test_pilot_routes_eligible_functions_and_reports_fallbacks(self):
        source = "\n".join([
            "fn plain(a: int, b: int) -> int { a + b }",
            "fn loop(v: Slice[int]) -> int { var s = 0",
            "  for i in 0..v.len { s += v[i] }",
            "  s }",
            "fn with_contract(n: int) -> int require n > 0 { n }",
            "fn takes_vec(v: [int]) -> int { v[0] }",
            "fn mut_vec(mut v: [int]) -> int { v.len as int }",
            "fn hoisted(v: [int], n: int) -> int { var s = 0",
            "  for i in 0..n { s += v[i] }",
            "  s }",
            "fn calls(a: int) -> int { plain(a, 1) }",
            "struct Box { x: int",
            "  fn get() -> int { 1 } }",
            "fn with_array(n: int) -> int { var a: [int; 3] = [1, 2, 3]",
            "  a[n as usize] }",
            "fn par(n: int) -> int { var out = 0",
            "  parallel for i in 0..n { out += i as int }",
            "  out }",
            "",
        ])
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["plain"])
        self.assertEqual("mir", result.pilot["loop"])
        # Contracts are lowered to MIR (Trap + obligation_id) and use the same pilot path.
        self.assertEqual("mir", result.pilot["with_contract"])
        self.assertEqual("mir", result.pilot["calls"])   # simple scalar internal call
        # Read-only and mutating Vec arguments cross as the same `%vec` ABI as AST codegen.
        self.assertEqual("mir", result.pilot["takes_vec"])
        self.assertEqual("mir", result.pilot["mut_vec"])
        # Functions whose loop bounds would be hoisted by the AST clear plan stay on AST
        # until the pilot implements the same conditional fast path and decision report.
        self.assertEqual("loop bounds hoist plan outside pilot", result.pilot["hoisted"])
        # `Box.get` arrives as a method canonical, everything else gives a clear reason.
        self.assertEqual("mir", result.pilot["with_array"])   # fixed arrays cross MIR
        self.assertEqual("mir", result.pilot["Box__get"])      # struct methods cross MIR
        self.assertNotEqual("mir", result.pilot["par"])
        # The AST path is untouched when the flag is off.
        _typed, _text, old, _report = _generate(source, pilot=False)
        self.assertTrue(all(v == "pilot disabled" for v in old.pilot.values()))

    def test_pilot_clear_plan_runs_only_for_unproven_index_loops(self):
        source = "\n".join([
            "fn while_index(v: Slice[int], n: int) -> int { var i = 0",
            "  var s = 0",
            "  while i < n { s += v[i]",
            "    i += 1 }",
            "  s }",
            "fn proven(v: Slice[int]) -> int { var s = 0",
            "  for i in 0..v.len { s += v[i] }",
            "  s }",
            "fn foreach(v: Slice[int]) -> int { var s = 0",
            "  for x in v { s += x }",
            "  s }",
            "fn plain_loop(n: int) -> int { var s = 0",
            "  for i in 0..n { s += 1 }",
            "  s }",
            "fn hoisted(v: Slice[int], n: int) -> int { var s = 0",
            "  for i in 0..n { s += v[i] }",
            "  s }",
            "",
        ])
        from codegen import clear
        real = clear.plan
        calls = []

        def spy(tf, typed, loop, checked, tracked=frozenset()):
            calls.append(tf.ast.name)
            return real(tf, typed, loop, checked, tracked)

        clear.plan = spy
        try:
            _typed, _text, result, _report = _generate(source, pilot=True)
        finally:
            clear.plan = real
        self.assertEqual("mir", result.pilot["proven"])
        self.assertEqual("mir", result.pilot["foreach"])
        self.assertEqual("mir", result.pilot["plain_loop"])
        self.assertEqual("loop bounds hoist plan outside pilot", result.pilot["hoisted"])
        self.assertEqual("loop bounds hoist plan outside pilot", result.pilot["while_index"])
        # clear.plan is never paid for loops whose Index nodes are sema-proven or absent.
        self.assertEqual({"hoisted", "while_index"}, set(calls))

    def test_lowering_session_defers_and_discards_rejected_functions(self):
        from mir.lower import LoweringSession
        source = "\n".join([
            "fn ok(a: int) -> int { a + 1 }",
            "fn bad(n: int) -> int { let v = [n, 2]",
            "  v[0] }",
            "",
        ])
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        session = LoweringSession(typed)
        fn = session.lower_unverified("bad")
        self.assertEqual("bad", fn.name)
        self.assertNotIn("bad", session._verified)
        session.discard_pending()
        self.assertNotIn("bad", session.lowerer.result)
        ok = session.lower("ok")
        self.assertEqual("ok", ok.name)
        self.assertIn("ok", session._verified)
        self.assertIs(ok, session.lower("ok"))

    def test_lowering_session_defers_callees_until_gate_accepts(self):
        from mir.lower import LoweringSession, _Builder
        source = "fn helper(x: int) -> int { x + 1 }\nfn caller(x: int) -> int { helper(x) + 1 }\n"
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        session = LoweringSession(typed)
        fn = session.lower_unverified("caller", dependencies=False)
        self.assertEqual(["caller"], list(session.lowerer.result))
        self.assertEqual(("helper",), session.lowerer.dependencies["caller"])
        self.assertEqual("caller", fn.name)
        session.discard_pending()
        self.assertNotIn("caller", session.lowerer.result)
        self.assertNotIn("helper", session.lowerer.result)
        built = []
        original = _Builder.__init__

        def counting(builder, *args, **kwargs):
            built.append(args[1] if len(args) > 1 else kwargs.get("name"))
            original(builder, *args, **kwargs)

        _Builder.__init__ = counting
        try:
            session = LoweringSession(typed)
            session.lower_unverified("caller", dependencies=False)
            self.assertEqual(["caller"], built)
            session.verify_pending(resolve=True)
        finally:
            _Builder.__init__ = original
        self.assertEqual(["caller", "helper"], built)
        self.assertTrue({"caller", "helper"} <= session._verified)

    def test_lowering_session_resolves_closure_callees_deferred(self):
        from mir.lower import LoweringSession
        source = "\n".join([
            "fn sorter(v: [int]) -> int {",
            "  var w = [2, 1]",
            "  w.sort_by(|a, b| b.cmp(a))",
            "  w[0] + v[0]",
            "}",
            "fn caller(n: int) -> int {",
            "  var v = [n, 1]",
            "  v.push(0)",
            "  sorter(v) + v.len as int",
            "}",
            "",
        ])
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        session = LoweringSession(typed)
        session.lower_unverified("sorter", dependencies=False)
        self.assertEqual(("sorter__closure_1",), session.lowerer.dependencies["sorter"])
        self.assertEqual(("std__order__i64",),
                         session.lowerer.dependencies["sorter__closure_1"])
        session.verify_pending(resolve=True)
        self.assertTrue({"sorter", "sorter__closure_1", "std__order__i64"} <= session._verified)

    def test_lowering_session_contract_policy_restores_default(self):
        from mir.lower import LoweringSession
        source = "fn guarded(n: int) -> int require n > 0 ensure result > n { n + 1 }\n"
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        session = LoweringSession(typed)
        full = session.lower("guarded")
        off = session.lower("guarded", {"guarded": {"requires": (), "ensures": ()}})
        self.assertNotEqual(full.blocks, off.blocks)
        back = session.lower("guarded")
        self.assertEqual(full.blocks, back.blocks)
        self.assertEqual(tuple(), session.lowerer.contract_policy.get("guarded", {}).get("requires", ()))
        self.assertNotIn("guarded", session.lowerer.contract_policy)

    def test_lowering_session_rolls_back_failed_dependencies(self):
        from mir.ir import MirUnsupported
        from mir.lower import LoweringSession
        source = "\n".join([
            'extern "C" { fn abs(x: i32) -> i32 }',
            "fn good(x: i32) -> i32 { x + 1 }",
            "fn bad(x: i32) -> i32 { abs(x) }",
            "fn caller(x: i32) -> i32 { good(x) + bad(x) }",
            "fn keep(x: i32) -> i32 { x * 2 }",
            "",
        ])
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        session = LoweringSession(typed)
        session.lower("keep")
        with self.assertRaises(MirUnsupported):
            session.lower_unverified("caller")
        self.assertEqual(["keep"], list(session.lowerer.result))
        self.assertEqual({"keep"}, session._verified)
        self.assertEqual({}, session._pending)
        session.lower_unverified("caller", dependencies=False)
        with self.assertRaises(MirUnsupported):
            session.verify_pending(resolve=True)
        self.assertEqual(["keep", "caller"], list(session.lowerer.result))
        self.assertEqual({"keep"}, session._verified)
        self.assertEqual(["caller"], list(session._pending))
        session.discard_pending()
        self.assertEqual(["keep"], list(session.lowerer.result))

    def test_lowering_session_policy_change_invalidates_pending_and_verified(self):
        from mir.lower import LoweringSession
        source = "fn guarded(n: int) -> int require n > 0 ensure result > n { n + 1 }\n"
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        session = LoweringSession(typed)
        full = session.lower("guarded")
        off = session.lower_unverified("guarded", {"guarded": {"requires": (), "ensures": ()}})
        self.assertNotEqual(full.blocks, off.blocks)
        self.assertNotIn("guarded", session._verified)
        self.assertEqual(["guarded"], list(session._pending))
        session.discard_pending()
        self.assertNotIn("guarded", session.lowerer.result)
        back = session.lower("guarded")
        self.assertEqual(full.blocks, back.blocks)
        self.assertIn("guarded", session._verified)

    def test_lowering_session_strict_resolution_does_not_reuse_skip_cache(self):
        from mir.ir import MirUnsupported
        from mir.lower import LoweringSession
        source = "\n".join([
            "fn helper(n: int) -> int { let c: Channel[int] = Channel.new(1)",
            "  c.send(n)",
            "  n }",
            "fn caller(n: int) -> int { helper(n) + 1 }",
            "fn caller2(n: int) -> int { helper(n) + 2 }",
            "",
        ])
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        session = LoweringSession(typed)
        session.lower_unverified("caller", dependencies=False)
        session.verify_pending(resolve=True, skip_unsupported=True)
        self.assertIn("caller", session._verified)
        self.assertNotIn("helper", session.lowerer.result)
        self.assertEqual(["caller"], list(session.lowerer.result))
        self.assertEqual(["caller"], session.lowerer.added_log)
        session.lower_unverified("caller2", dependencies=False)
        with self.assertRaises(MirUnsupported):
            session.verify_pending(resolve=True)
        self.assertEqual(["caller", "caller2"], list(session.lowerer.result))
        self.assertEqual({"caller"}, session._verified)
        session.discard_pending()
        self.assertEqual(["caller"], list(session.lowerer.result))
        self.assertEqual(["caller"], session.lowerer.added_log)
        session.lower_unverified("caller2", dependencies=False)
        session.verify_pending(resolve=True, skip_unsupported=True)
        self.assertTrue({"caller", "caller2"} <= session._verified)
        self.assertEqual(["caller", "caller2"], list(session.lowerer.result))
        self.assertEqual(["caller", "caller2"], session.lowerer.added_log)
        strict = LoweringSession(typed)
        with self.assertRaises(MirUnsupported):
            strict.lower("caller")
        self.assertEqual([], list(strict.lowerer.result))
        self.assertEqual([], strict.lowerer.added_log)

    def test_lowering_session_added_log_cleanup_keeps_deferred_closure_flow(self):
        from mir.ir import MirUnsupported
        from mir.lower import LoweringSession
        source = "\n".join([
            "fn guarded(n: int) -> int require n > 0 ensure result > n { n + 1 }",
            "fn good(x: int) -> int { x + 1 }",
            "fn zbad(x: int) -> int { let c: Channel[int] = Channel.new(1)",
            "  c.send(x)",
            "  x }",
            "fn chain(x: int) -> int { good(x) + zbad(x) }",
            "fn sorter(v: [int]) -> int {",
            "  var w = [2, 1]",
            "  w.sort_by(|a, b| b.cmp(a))",
            "  w[0] + v[0]",
            "}",
            "",
        ])
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        session = LoweringSession(typed)

        def clean():
            log = session.lowerer.added_log
            self.assertEqual(len(log), len(set(log)))
            self.assertEqual(set(log), set(session.lowerer.result))

        full = session.lower("guarded")
        self.assertEqual(["guarded"], session.lowerer.added_log)
        clean()
        for _ in range(3):
            off = session.lower_unverified("guarded", {"guarded": {"requires": (), "ensures": ()}})
            self.assertNotEqual(full.blocks, off.blocks)
            clean()
            self.assertEqual(["guarded"], session.lowerer.added_log)
            session.discard_pending()
            self.assertEqual({}, session.lowerer.result)
            self.assertEqual([], session.lowerer.added_log)
            back = session.lower("guarded")
            self.assertEqual(full.blocks, back.blocks)
            self.assertEqual(["guarded"], session.lowerer.added_log)
            clean()

        session.lower_unverified("chain", dependencies=False)
        clean()
        self.assertEqual(["guarded", "chain"], session.lowerer.added_log)
        session.discard_pending()
        self.assertEqual(["guarded"], session.lowerer.added_log)
        clean()
        with self.assertRaises(MirUnsupported):
            session.lower_unverified("chain")
        clean()
        self.assertEqual(["guarded"], session.lowerer.added_log)

        session.lower_unverified("sorter", dependencies=False)
        self.assertEqual(("sorter__closure_1",), session.lowerer.dependencies["sorter"])
        self.assertEqual(("std__order__i64",), session.lowerer.dependencies["sorter__closure_1"])
        session.verify_pending(resolve=True)
        self.assertTrue({"guarded", "sorter", "sorter__closure_1", "std__order__i64"} <= session._verified)
        self.assertEqual(["guarded", "sorter__closure_1", "sorter", "std__order__i64"],
                         session.lowerer.added_log)
        clean()

        before = len(session.lowerer.added_log)
        session.lower_unverified("guarded", {"guarded": {"requires": (), "ensures": ()}})
        self.assertEqual(before, len(session.lowerer.added_log))
        clean()
        session.discard_pending()
        clean()
        self.assertNotIn("guarded", session.lowerer.result)
        back = session.lower("guarded")
        self.assertEqual(full.blocks, back.blocks)
        clean()
        self.assertIn("guarded", session.lowerer.result)

    def test_pilot_fallback_groups_report_explicit_reasons(self):
        source = "\n".join([
            "fn plain(a: int) -> int { a + 1 }",
            "fn vec_owned(n: int) -> int { let v = [n, 2]",
            "  v[0] }",
            "fn vec_mut(mut v: [int]) -> int { v[0] }",
            "fn vec_push(n: int) -> int { var v = [n]",
            "  v.push(2)",
            "  v.len as int }",
            "fn vec_clone(v: [int]) -> int { let w = v.clone()",
            "  w.len as int }",
            "fn sorted_by(n: int) -> int { var v = [3, n, 1]",
            "  v.sort_by(|a, b| a - b)",
            "  v[0] }",
            "fn closure_capture(n: int) -> int { var k = n",
            "  let f = |x: int| { k = k + 1",
            "    k + x }",
            "  f(2) }",
            "fn parallel_sum(n: int) -> int { var out = 0",
            "  parallel for i in 0..n { out += 1 }",
            "  out }",
            "@gpu fn kernel(n: int) -> int { n + 1 }",
            "fn library_caller(v: Slice[int]) -> int { v.sum() }",
            "fn hoisted(v: [int], n: int) -> int { var s = 0",
            "  for i in 0..n { s += v[i] }",
            "  s }",
            "fn checked_cast(n: int) -> int { let v = [n, 1]",
            "  v.count(n) }",
            "fn main() -> int { plain(1) }",
            "",
        ])
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["plain"])
        expected = {
            "main": "entry point or synthetic function",
            "vec_owned": "mir",
            "vec_mut": "mir",
            "vec_push": "mir",
            "vec_clone": "mir",
            "sorted_by": "mir",
            "closure_capture": "mir",
            "parallel_sum": "parallel code outside pilot",
            "kernel": "attributes",
            "library_caller": "mir",
            "hoisted": "loop bounds hoist plan outside pilot",
            "checked_cast": "mir",
        }
        for name, reason in expected.items():
            self.assertEqual(reason, result.pilot[name], name)
        # Generic monomorphizations from std/ keep their own reason.
        self.assertIn("generic function", result.pilot.get("std__list_sum_number__i64", ""))

    def test_pilot_checked_integer_casts_match_ast_and_trap(self):
        source = "fn take(x: usize) -> int { x as int }\nfn f(n: int) -> int { take(n) }\n"
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["f"])
        self.assertEqual("mir", result.pilot["take"])
        for arg, code, says in (("5", 5, None), ("-1", 101, "does not fit in usize")):
            source_call = source + f"fn main() -> int {{ f({arg}) }}\n"
            seen = []
            for pilot in (False, True):
                proc, exe = _build(source_call, f"cast{arg}{pilot}", pilot=pilot, debug=False)
                self.assertEqual(0, proc.returncode, proc.stdout)
                done = subprocess.run([str(exe)], capture_output=True, text=True)
                seen.append((done.returncode, says in (done.stdout + done.stderr) if says else True))
                if code == 5:
                    self.assertEqual(code, done.returncode)
                else:
                    self.assertEqual(101, done.returncode)
            self.assertEqual(seen[0], seen[1], arg)

    def test_pilot_owned_vec_scalar_ops_match_ast(self):
        source = """fn f(n: int) -> int {
  var v = [n, 2]
  v.push(3)
  v[0] + v.len as int
}
fn g(n: int) -> int {
  let v = [n, 2]
  v[0] + v[1]
}
fn ops(n: int) -> int {
  var v = [n, 2]
  v.push(3)
  let a = v.pop()
  v[0] = 9
  v.swap(0, 1)
  let w = v.clone()
  let b = v.swap_remove(0)
  v.clear()
  v.reserve(8)
  v.truncate(1)
  a + v.len as int + w[0] + b
}
fn grow(n: int) -> int {
  var v: [int] = []
  var i = 0
  while i < n { v.push(i)
    i += 1 }
  let w = v.clone()
  v.push(99)
  v.len as int + w.len as int + w[0] + v[n]
}
fn early(n: int) -> int {
  var v = [n, 3, 4]
  if n > 0 { return v[1] }
  v.push(5)
  v[0]
}
fn head(v: [int]) -> int { v[0] + v.len as int }
fn calls(n: int) -> int {
  var v = [n, 2]
  v.push(3)
  head(v) + v[2]
}
fn main() -> int { f(5) + g(2) + ops(4) + grow(10) + early(2) + early(-1) + calls(4) }
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        for name in ("f", "g", "ops", "grow", "early", "head", "calls"):
            self.assertEqual("mir", result.pilot[name], name)
        outcomes = []
        for pilot in (False, True):
            proc, exe = _build(source, f"vecops{'p' if pilot else 'a'}", pilot=pilot, debug=False)
            self.assertEqual(0, proc.returncode, proc.stdout)
            done = subprocess.run([str(exe)], capture_output=True, text=True)
            outcomes.append((done.returncode, done.stdout))
        self.assertEqual(outcomes[0], outcomes[1])
        traps = {
            "empty pop": ("fn f(n: int) -> int { var v = [n]\n  v.clear()\n  v.pop() }\nfn main() -> int { f(1) }\n", "pop from an empty list"),
            "swap bounds": ("fn f(n: int) -> int { var v = [n]\n  v.swap(0, 1)\n  0 }\nfn main() -> int { f(1) }\n", "index out of bounds"),
            "remove bounds": ("fn f(n: int) -> int { var v = [n]\n  v.swap_remove(2) }\nfn main() -> int { f(1) }\n", "index out of bounds"),
        }
        for label, (src, says) in traps.items():
            seen = []
            for pilot in (False, True):
                proc, exe = _build(src, f"vectrap{'p' if pilot else 'a'}", pilot=pilot, debug=False)
                self.assertEqual(0, proc.returncode, proc.stdout + label)
                done = subprocess.run([str(exe)], capture_output=True, text=True)
                seen.append((done.returncode, says in (done.stdout + done.stderr)))
            self.assertEqual((101, True), seen[0], label)
            self.assertEqual(seen[0], seen[1], label)

    def test_pilot_remaining_vec_methods_inout_and_return(self):
        source = """fn grow(mut v: [int]) {
  v.push(9)
}
fn make(n: int) -> [int] {
  var v = [n, 2]
  v.push(3)
  v
}
fn ops(n: int) -> int {
  var v = [3, 1, 2]
  v.reverse()
  v.sort()
  v.resize(5, n)
  v.resize(2, n)
  var w = [7, 8]
  v.extend_from_slice(w.as_slice())
  let a: int? = v.pop()
  let b: int? = v.pop()
  let c: int? = v.pop()
  let d: int? = v.pop()
  let e: int? = v.pop()
  let x = a ?? 0
  let y = b ?? 0
  let z = c ?? 0
  let q = d ?? 0
  let r = e ?? -1
  v.push(x + y)
  v.reverse()
  v.sort()
  v.resize(2, 0)
  x * 100000 + y * 10000 + z * 1000 + q * 100 + r * 10 + v.len as int
}
fn caller(n: int) -> int {
  var v = [n]
  grow(mut v)
  let w = make(v[0])
  w[0] + w[2] + v[0] + v.len as int + w.len as int
}
fn main() -> int {
  print(ops(4), caller(5))
  0
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        for name in ("grow", "make", "ops", "caller"):
            self.assertEqual("mir", result.pilot[name], name)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"vecmore_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")

    def test_pilot_nested_struct_and_string_vec_elements(self):
        source = """struct P { x: int, y: int }
fn nested(n: int) -> int {
  var v: [[int]] = []
  v.push([1, 2])
  v.push([5])
  var x = v[0]
  x.push(9)
  v[0].push(8)
  let y = v.pop()
  v.resize(3, [n, n + 1])
  v[0].push(7)
  v.reverse()
  let c = v.clone()
  let old = v.swap_remove(0)
  v.truncate(1)
  v[0].push(6)
  var w: [[int]] = []
  w.extend_from_slice(c.as_slice())
  v.clear()
  x.len as int * 10000 + y.len as int * 1000 + c.len as int * 100 + old.len as int * 10 + w.len as int + v.len as int
}
fn overwrite(n: int) -> int {
  var v: [[int]] = []
  v.push([1])
  v.push([2])
  var b = [n, 2]
  v[0] = b
  b.push(3)
  v[0].push(4)
  v.swap(0, 1)
  v[1][0] = n + 5
  v[0].len as int * 100 + v[1][0] * 10 + b.len as int
}
fn shrink_owned(n: int) -> int {
  var v: [[int]] = []
  v.push([1])
  v.push([2, 3])
  v.push([4, 5, 6])
  v.resize(1, [n])
  var w: [[int]] = []
  w.resize(3, [n, n])
  w.resize(3, [n + 1])
  w[1].push(9)
  v.len as int * 100 + w.len as int * 10 + w[2][0] + (if w[1].len == 3 { 1 } else { 0 })
}
fn struct_vec(n: int) -> int {
  var v = [P { x: 1, y: 2 }, P { x: 3, y: 4 }]
  v[0] = P { x: n, y: 5 }
  v[1].x = n + 1
  v.push(P { x: n * 2, y: 7 })
  v.reverse()
  let p = v.pop()
  v.swap(0, 1)
  p.x + v[0].x + v[1].y
}
fn tuple_vec(n: int) -> int {
  var v: [(int, int)] = []
  v.push((n, 1))
  v.push((2, 3))
  let a = v.pop()
  v[0] = (a.0 + 1, a.1 + 2)
  let b = v.swap_remove(0)
  a.0 + b.0 + b.1
}
fn iter_nested(n: int) -> int {
  var v: [[int]] = []
  v.push([n, 1])
  v.push([2])
  var s = 0
  for x in v { s += x.len as int * 10 + x[0] }
  v.push([3, 4])
  for x in v { s += x.len as int }
  s
}
fn iter_struct(v: [P]) -> int {
  var s = 0
  for p in v { s += p.x * 10 + p.y }
  s
}
fn clear_str(mut v: [str]) {
  v.clear()
}
fn clone_str(v: [str]) -> int {
  var c = v.clone()
  let n = c.len as int
  c.clear()
  n
}
fn main() -> int {
  var s: [str] = []
  s.push(f"a")
  s.push(f"bc")
  var ps = [P { x: 1, y: 2 }, P { x: 3, y: 4 }]
  print(nested(4), overwrite(3), shrink_owned(2), struct_vec(3), tuple_vec(3),
        iter_nested(5), iter_struct(ps), clone_str(s), (if s.len == 2 { 1 } else { 0 }))
  clear_str(mut s)
  print(s.len)
  0
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        for name in ("nested", "overwrite", "shrink_owned", "struct_vec", "tuple_vec",
                     "iter_nested", "iter_struct", "clear_str", "clone_str"):
            self.assertEqual("mir", result.pilot[name], name)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"vecnested_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2500:] + done.stderr[-1500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")

    def test_pilot_generic_vec_passthrough_consumes_arguments_once(self):
        source = """fn keep[T](v: [T]) -> [T] { v }
fn hand[T](v: [T]) -> [T] { keep(v) }
fn main() {
  let v = [1]
  var w = hand(v)
  w.push(2)
  print(v, w)
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["keep__i64"])
        self.assertEqual("mir", result.pilot["hand__i64"])
        outcomes = []
        for pilot in (False, True):
            proc, exe = _build(source, f"vecpass{'p' if pilot else 'a'}", pilot=pilot, debug=False)
            self.assertEqual(0, proc.returncode, proc.stdout)
            done = subprocess.run([str(exe)], capture_output=True, text=True)
            outcomes.append((done.returncode, done.stdout))
        self.assertEqual(outcomes[0], outcomes[1])
        self.assertEqual((0, "[1] [1, 2]\n"), outcomes[0])

    def test_pilot_sort_by_natural_custom_capture_and_struct(self):
        source = """struct P { k: int, v: int }
fn sb(n: int) -> int {
  var v = [3, 1, 2]
  v.sort_by(|a, b| a - b)
  var w = [4, 2, 5]
  w.sort_by(|a, b| a < b)
  let k = n
  v.sort_by(|a, b| if a > k { 1 } else if a < k { -1 } else { 0 })
  v[0] * 100 + w[0] * 10 + v.len as int
}
fn sl(mut s: Slice[int]) -> int {
  s.sort_by(|a, b| b - a)
  s[0] * 10 + s[1]
}
fn caller(n: int) -> int {
  var v = [n, 1, 3, 2]
  var s = v.as_mut_slice()
  let x = sl(mut s)
  v.sort_by(|a, b| if a % 2 == 0 { -1 } else { 1 })
  v[0] * 100 + x
}
fn sort_p(n: int) -> int {
  var v = [P { k: 3, v: 1 }, P { k: n, v: 2 }, P { k: 2, v: 3 }]
  v.sort_by(|a, b| a.k - b.k)
  v[0].k * 100 + v[1].k * 10 + v[2].k
}
fn main() -> int {
  print(sb(2), caller(4), sort_p(1))
  0
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        for name in ("sb", "sl", "caller", "sort_p"):
            self.assertEqual("mir", result.pilot[name], name)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"sortby_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2500:] + done.stderr[-1500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")

    def test_pilot_option_of_owned_vec_copy_and_try_pop(self):
        source = """struct P { x: int }
fn opt_nested(n: int) -> int {
  var v: [[int]] = []
  v.push([n, 1])
  v.push([7])
  let o: [int]? = v.pop()
  var s = 0
  match o { Some(x) => { s = x.len as int * 10 + x[0] }, None => { s = 0 } }
  let e: [int]? = if v.len == 1 { v.pop() } else { None }
  var t = 0
  match e { Some(y) => { t = y[0] }, None => { t = -1 } }
  let c = o
  var d = 0
  match c { Some(z) => { d = z.len as int }, None => { d = 0 } }
  s + t * 1000 + d * 100 + v.len as int
}
fn opt_p(n: int) -> int {
  var v = [P { x: n }, P { x: 2 }]
  let o: P? = v.pop()
  match o { Some(p) => p.x, None => 0 }
}
fn main() -> int {
  print(opt_nested(4), opt_p(9))
  0
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["opt_nested"])
        self.assertEqual("mir", result.pilot["opt_p"])
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"optvec_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")

    def test_pilot_sort_by_mutable_capture_box(self):
        source = """fn cap_mut(n: int) -> int {
  var k = n
  var v = [3, 1, 2]
  v.sort_by(|a, b| if a > k { 1 } else if a < k { -1 } else { 0 })
  var j = n + 1
  v.sort_by(|a, b| if a > j { -1 } else if a < j { 1 } else { 0 })
  v[0] * 100 + v[2] * 10 + k + j
}
fn main() -> int {
  print(cap_mut(2))
  0
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["cap_mut"])
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"capbox_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")

    def test_pilot_vec_of_fixed_arrays(self):
        source = """fn arr_elems(n: int) -> int {
  var v: [[int; 3]] = []
  v.push([n, 2, 3])
  v.push([4, 5, 6])
  let a = v.pop()
  v[0] = [n + 1, 8, 9]
  let b = v.swap_remove(0)
  v.push(a)
  v.reverse()
  let p = v.pop()
  a[0] * 100 + b[1] * 10 + p[2]
}
fn main() -> int {
  print(arr_elems(3))
  0
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["arr_elems"])
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"arrel_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")

    def test_pilot_text_values_methods_and_formatting(self):
        source = '''fn lit_len() -> int {
  let s = "hello"
  s.len as int
}
fn param_len(s: str) -> int {
  s.len as int
}
fn eq_text(a: str, b: str) -> bool {
  a == b
}
fn build(n: int) -> str {
  var s = ""
  s.push_str("x")
  s.push_str(f"{n}")
  s
}
fn cat(a: str, b: str) -> str {
  a + b
}
fn text_more(a: str) -> int {
  let t = a.trim()
  let mid = a[1..a.len - 1]
  let parts = a.split(",")
  var out = ""
  for p in parts { out.push_str(p.trim()) }
  var sum = 0
  for b in mid.as_bytes() { sum += b as int }
  t.len as int * 10000 + mid.len as int * 1000 + parts.len as int * 100 + out.len as int * 10 + sum
}
fn parse(t: str) -> int {
  t.len as int + (if t.contains("bc") { 10 } else { 0 }) + (if t.starts_with("a") { 1 } else { 0 })
}
fn main() -> int {
  print(lit_len(), param_len("abc"), eq_text("x", "y"), build(5).len as int,
        cat("a", "b").len as int, parse("abcd"), text_more(" ab, cd ,ef "))
  print(build(12))
  0
}
'''
        _typed, _text, result, _report = _generate(source, pilot=True)
        for name in ("lit_len", "param_len", "eq_text", "build", "cat", "text_more", "parse"):
            self.assertEqual("mir", result.pilot[name], name)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"textpilot_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")

    def test_pilot_owned_struct_fields_consume_and_custom_drop_replaces(self):
        source = '''struct Account {
  owner: str
  money: int = 0
  note: str?
  fn text() -> str { f"{self.owner}: {self.money}" }
  mut fn add(amount: int)
    require amount > 0
  { self.money += amount }
}
struct In {
  n: str
  mut fn drop() { print("in", self.n) }
}
struct Holder {
  s: In
  replace: bool
  mut fn drop() {
    print("end", self.s.n)
    if self.replace {
      self = Holder { s: In { n: "second" + "_x" }, replace: false }
    }
  }
}
fn replaced() {
  let h = Holder { s: In { n: "first" + "_y" }, replace: true }
  print("made", h.s.n)
}
fn main() {
  var a = Account { owner: "Ann" }
  a.add(50)
  var b = a
  b.owner = "Ben"
  print(a.text(), "|", b.text(), "|", a.note ?? "no note")
  replaced()
}
'''
        _typed, _text, result, _report = _generate(source, pilot=True)
        for name in ("Account__text", "Account__add", "In__drop", "Holder__drop", "replaced"):
            self.assertEqual("mir", result.pilot[name], name)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"ownedstruct_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
            self.assertEqual(0, built[0][0])
            self.assertIn("Ann: 50 | Ben: 50 | no note", built[0][1])
            self.assertIn("made first_y\nend first_y\nin first_y\nend second_x\nin second_x\n", built[0][1])

    def test_pilot_defer_and_block_expressions_match_ast(self):
        source = '''struct Box { x: int }
fn defer_block(v: [int]) -> int {
  var calls = 0
  var h = Box { x: 0 }
  defer { calls += 1 }
  let f = |y: int| { let a = y + 1
    h.x += a
    a * 2 }
  let b = f(v.len)
  b * 10 + h.x + calls
}
fn main() { print(defer_block([1, 2, 3])) }
'''
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["defer_block"])
        for debug in (False, True):
            outcomes = []
            for pilot in (False, True):
                done, exe = _build(source, f"deferblock_{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                outcomes.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(outcomes[0], outcomes[1], f"debug={debug}")
            self.assertEqual(0, outcomes[0][0])
            self.assertEqual("84\n", outcomes[0][1])

    def test_pilot_vec_caller_may_call_fallback_callee(self):
        source = "\n".join([
            "fn sorter(v: [int]) -> int {",
            "  let c: Channel[int] = Channel.new(1)",
            "  c.send(v[0])",
            "  v[0] + v.len as int",
            "}",
            "fn caller(n: int) -> int {",
            "  var v = [n, 1]",
            "  v.push(0)",
            "  sorter(v) + v.len as int",
            "}",
            "fn main() -> int { caller(3) }",
            "",
        ])
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["caller"])
        self.assertNotEqual("mir", result.pilot["sorter"])
        outcomes = []
        for pilot in (False, True):
            proc, exe = _build(source, f"vecfallback{'p' if pilot else 'a'}", pilot=pilot, debug=False)
            self.assertEqual(0, proc.returncode, proc.stdout)
            done = subprocess.run([str(exe)], capture_output=True, text=True)
            outcomes.append((done.returncode, done.stdout))
        self.assertEqual(outcomes[0], outcomes[1])

    def test_pilot_contracts_require_ensure_old_match_ast(self):
        source = "\n".join([
            "fn inc(n: int) -> int",
            "  require n >= 0",
            "  ensure result == old(n) + 1",
            "{ n + 1 }",
            "fn main() -> int { inc(4) }",
            "",
        ])
        bad_call = source.replace("inc(4)", "inc(-1)")
        bad_ensure = "\n".join([
            "fn bad(n: int) -> int",
            "  ensure result > n",
            "{ n }",
            "fn main() -> int { bad(5) }",
            "",
        ])
        for debug in (False, True):
            for snippet, name in ((source, "ok"), (bad_call, "req"), (bad_ensure, "ens")):
                done, exe = _build(snippet, f"contract_{name}_{'dbg' if debug else 'rel'}",
                                   pilot=True, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1500:])
                built = []
                for pilot in (False, True):
                    d, e = _build(snippet, f"contract_{name}_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                  pilot=pilot, debug=debug)
                    self.assertEqual(0, d.returncode, d.stdout[-1500:] + d.stderr[-1500:])
                    ran = subprocess.run([str(e)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                    built.append((ran.returncode, ran.stdout, ran.stderr))
                self.assertEqual(built[0], built[1],
                                 f"{name} debug={debug} pilot differs from AST")
        # Debug native runs stop with the same contract message/location as AST builds.
        for snippet, expected, label in (
                (bad_call, "'require n >= 0' does not hold in 'inc'", "req_msg"),
                (bad_ensure, "'ensure result > n' does not hold in 'bad'", "ens_msg")):
            done, exe = _build(snippet, label, pilot=True, debug=True)
            self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1500:])
            ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
            self.assertNotEqual(0, ran.returncode, label)
            self.assertIn(expected, ran.stdout + ran.stderr, label)
        _typed, text, result, report = _generate(source, pilot=True, profile="debug")
        self.assertEqual("mir", result.pilot["inc"])
        self.assertIn("icmp sge i64", text)   # require n >= 0 lowered to a real comparison
        self.assertIn("icmp eq i64", text)    # ensure result == old(n) + 1 comparison
        req = next(c for c in report["checks"] if c["function"] == "inc" and c["kind"] == "require")
        self.assertEqual(("kept", "debug_profile"), (req["outcome"], req["reason"]))
        self.assertEqual(req["id"], req["obligation_id"])
        # The same contract clauses use stable obligation ids in the MIR Trap terminators.
        from cases import check
        from mir import lower_program
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["inc"],
                                contract_policy={"inc": {"requires": (0,), "ensures": (0,)}})
        fn = program.function("inc")
        traps = [b.terminator for b in fn.blocks if type(b.terminator).__name__ == "Trap"]
        self.assertEqual(2, len(traps))
        self.assertEqual(req["obligation_id"], traps[0].obligation_id)
        self.assertTrue(traps[1].obligation_id.startswith("inc|ensure|0|"))
        self.assertIsNotNone(traps[0].site)
        # Release default omits the require (policy) exactly like AST codegen.
        _t, rel_text, rel_result, _rep = _generate(source, pilot=True, profile="release")
        self.assertEqual("mir", rel_result.pilot["inc"])
        self.assertNotIn("'require n >= 0' does not hold", rel_text)

    def test_pilot_composites_struct_tuple_array_enum_match_ast(self):
        source = "\n".join([
            "struct P { x: int",
            "  y: int }",
            "struct Q { p: P",
            "  z: int }",
            "struct S { a: [int; 3]",
            "  k: int }",
            "enum E { A",
            "  B(int, int)",
            "  C }",
            "enum F { N",
            "  P(P, int) }",
            "fn sum(p: P) -> int { p.x + p.y }",
            "fn make(a: int) -> P { P { x: a, y: 2 } }",
            "fn bump(p: P) -> int { var q = p",
            "  q.x = q.x + 5",
            "  sum(q) }",
            "fn nest() -> int { var q = Q { p: P { x: 1, y: 2 }, z: 3 }",
            "  q.p.y = 9",
            "  q.p.x + q.p.y * 10 + q.z * 100 }",
            "fn tuple_test(a: int) -> int { let t = (a, 2, 3)",
            "  let (x, y, z) = t",
            "  x * 100 + y * 10 + z + t.0 }",
            "fn get(i: usize) -> int { var a: [int; 3] = [1, 2, 3]",
            "  a[0] = 9",
            "  a[2] = a[0] + a[1]",
            "  let x = a[i]",
            "  a.len as int * 1000 + a[1] * 100 + x * 10 + a[2] }",
            "fn mk(n: int) -> [int; 2] { [n, n + 1] }",
            "fn sum2(p: [int; 2]) -> int { p[0] * 10 + p[1] }",
            "fn array_nest(n: int) -> int { var s = S { a: [1, 2, 3], k: 4 }",
            "  s.a[1] = n",
            "  s.k = s.k + s.a[1]",
            "  s.a[0] * 100 + s.a[1] * 10 + s.k + sum2(mk(n)) }",
            "fn enum_test(x: int) -> int {",
            "  let e = if x > 0 { E.A } else { E.B(x, 2) }",
            "  let n = match e { E.A => 1, E.B(a, b) => a * 10 + b, E.C => 7 }",
            "  let g = F.P(P { x: 3, y: 4 }, 5)",
            "  let m = match g { F.N => 0, F.P(p, k) => p.x * 100 + p.y * 10 + k }",
            "  n + m }",
            "fn pass(e: E) -> int { match e { E.A => 5, E.B(a, b) => a + b, E.C => 9 } }",
            "fn mk_e(v: int) -> E { if v == 0 { E.A } else { E.C } }",
            "fn main() -> int {",
            "  sum(make(3)) + bump(make(1)) + nest() + tuple_test(1) + get(1)",
            "  + array_nest(5) + enum_test(3) + enum_test(-1) + pass(E.B(2, 3)) + pass(mk_e(1)) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        for name in ("sum", "make", "bump", "nest", "tuple_test", "get", "mk", "sum2",
                     "array_nest", "enum_test", "pass", "mk_e"):
            self.assertEqual("mir", result.pilot[name], name)
        for needle in ("insertvalue %struct.P", "extractvalue %struct.P",
                       "insertvalue { i64, i64, i64 }", "extractvalue { i64, i64, i64 }",
                       "llvm.memcpy", "getelementptr inbounds [3 x i64]",
                       "store %enum.E zeroinitializer", "extractvalue %enum.E"):
            self.assertIn(needle, text, needle)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"comp_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2500:] + done.stderr[-1500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
        # Vec parameters and Vec results use the same by-value `%vec` ABI as AST codegen.
        vec = "fn takes_vec(v: [int]) -> int { v[0] }\nfn make_vec() -> [int] { [1, 2] }\n"
        _t, _txt, vres, _rep = _generate(vec, pilot=True)
        self.assertEqual("mir", vres.pilot["takes_vec"])
        self.assertEqual("mir", vres.pilot["make_vec"])
        box = "fn f(s: str) -> int { s.len as int }\n"
        _t, _txt, bres, _rep = _generate(box, pilot=True)
        self.assertEqual("mir", bres.pilot["f"])
        self.assertTrue(bres.pilot["f"])

    def test_pilot_readonly_vec_params_match_ast(self):
        source = "\n".join([
            "fn v_len(v: [int]) -> int { v.len as int }",
            "fn v_index(v: [int], i: usize) -> int { v[i] }",
            "fn v_sum(v: [int]) -> int {",
            "  var s = 0",
            "  for x in v { s += x }",
            "  s",
            "}",
            "fn v_view(v: [int]) -> int {",
            "  let s = v[1..v.len - 1]",
            "  (s.first() ?? -1) + (s.last() ?? -2)",
            "}",
            "fn v_first(v: [int]) -> int { v.first() ?? -1 }",
            "fn v_caller(v: [int]) -> int { v_len(v) + v_index(v, 1) + v_sum(v) }",
            "fn main() -> int {",
            "  let a = [4, 5, 6]",
            "  print(v_caller(a), v_view(a), v_first(a))",
            "  0",
            "}",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True, profile="release")
        for name in ("v_len", "v_index", "v_sum", "v_view", "v_first", "v_caller"):
            self.assertEqual("mir", result.pilot[name], name)
        self.assertIn("%vec.i64 %arg_0", text)
        self.assertIn("extractvalue %vec.i64", text)
        _dt, dtext, _dres, _drep = _generate(source, pilot=True, profile="debug")
        self.assertIn('!DILocalVariable(name: "v", arg: 1', dtext)
        self.assertIn('!DICompositeType(tag: DW_TAG_structure_type, name: "Vec[i64]"', dtext)
        for profile, debug in (("debug", True), ("release", False)):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"vec_{profile}_{'p' if pilot else 'a'}", pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"read-only Vec {profile}")
            self.assertEqual((0, "23 10 4\n", ""), built[0], profile)

    def test_pilot_methods_generics_and_slice_views_match_ast(self):
        source = "\n".join([
            "struct P { x: int",
            "  y: int",
            "  fn sum() -> int { self.x + self.y }",
            "  fn scaled(k: int) -> int { self.x * k + self.y } }",
            "struct W { p: P",
            "  fn total() -> int { self.p.sum() + 1 } }",
            "struct BoxT[T] { v: T",
            "  fn get() -> T { self.v }",
            "  fn twice() -> T { self.v + self.v } }",
            "fn id[T](x: T) -> T { x }",
            "fn sum_slice(v: Slice[int]) -> int { var s = 0",
            "  for i in 0..v.len { s += v[i] }",
            "  s }",
            "fn methods(n: int) -> int { var p = P { x: n, y: 2 }",
            "  p.x = p.x + 1",
            "  let w = W { p: p }",
            "  p.sum() + p.scaled(3) + w.total() }",
            "fn generics(n: int) -> int { let b = BoxT { v: n }",
            "  id(b.get()) + b.twice() }",
            "fn views(n: int) -> int { var a: [int; 4] = [1, 2, 3, 4]",
            "  a[2] = n",
            "  let s = a.as_slice()",
            "  let t = s",
            "  sum_slice(s) + t[2] }",
            "fn main() -> int { methods(4) + generics(5) + views(9) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        for name in ("P__sum", "P__scaled", "W__total", "BoxT__i64__get",
                     "BoxT__i64__twice", "id__i64", "sum_slice", "methods",
                     "generics", "views"):
            self.assertEqual("mir", result.pilot[name], name)
        self.assertIn("call i64 @kaelo_P__sum", text)
        self.assertIn("call i64 @kaelo_id__i64", text)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"meth_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
        # Inout slice calls pass the (ptr, len) pair; slice views cannot be rebound by sema.
        inout = "\n".join([
            "fn fill(mut v: Slice[int], x: int) { for i in 0..v.len { v[i] = x } }",
            "fn h(n: int) -> int { var a: [int; 4] = [1, 2, 3, 4]",
            "  var v = a.as_mut_slice()",
            "  fill(mut v, n)",
            "  a[0] }",
            "fn main() -> int { h(5) }",
            "",
        ])
        _t, _txt, ires, _rep = _generate(inout, pilot=True)
        self.assertEqual("mir", ires.pilot["fill"])
        self.assertEqual("mir", ires.pilot["h"])

    def test_pilot_iteration_and_slice_first_last_match_ast(self):
        source = "\n".join([
            "fn sum(v: Slice[int]) -> int { var s = 0",
            "  for x in v { s += x }",
            "  s }",
            "fn firstlast(v: Slice[int]) -> int { let a = v.first() ?? -1",
            "  let b = v.last() ?? -2",
            "  a * 10 + b }",
            "fn arr() -> int { var a: [int; 3] = [1, 2, 3]",
            "  var s = 0",
            "  for x in a { s += x }",
            "  s + (a.first() ?? 0) * 100 }",
            "fn empty(v: Slice[int]) -> int { firstlast(v) + sum(v) }",
            "fn main() -> int { sum([4, 5]) + firstlast([7, 8, 9]) + arr() + empty([1, 2]) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        for name in ("sum", "firstlast", "arr", "empty"):
            self.assertEqual("mir", result.pilot[name], name)
        self.assertIn("call i64 @kaelo_sum", text)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"iter_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")

    def test_pilot_memory_aliases_and_copy_semantics_match_ast(self):
        source = "\n".join([
            "struct S5H { arr: [int; 3] }",
            "fn fld(x: int) -> int { var h = S5H { arr: [3, 1, 2] }",
            "  let s = h.arr.as_mut_slice()",
            "  s[0] = x",
            "  h.arr[0] }",
            "fn loc(x: int) -> int { var a: [int; 3] = [3, 1, 2]",
            "  var s = a.as_mut_slice()",
            "  s[1] = x",
            "  a[1] }",
            "fn cp(x: int) -> int { var a: [int; 3] = [3, 1, 2]",
            "  let b = a",
            "  var s = a.as_mut_slice()",
            "  s[0] = x",
            "  a[0] * 10 + b[0] }",
            "fn main() -> int { fld(9) * 100 + loc(7) * 10 + cp(5) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        for name in ("fld", "loc", "cp"):
            self.assertEqual("mir", result.pilot[name], name)
        self.assertIn("maddr", text)   # indirect storage slot for aliased memory values
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"alias_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
            self.assertEqual(1023, built[0][0])   # 9*100 + 7*10 + 53 = 1023

    def test_pilot_inout_scalar_struct_array_method_match_ast(self):
        source = "\n".join([
            "struct P { x: int",
            "  y: int",
            "  mut fn bump(k: int) { self.x = self.x + k } }",
            "fn bump(mut a: int, d: int) { a = a + d }",
            "fn bump_p(mut p: P, k: int) { p.x = p.x + k",
            "  p.y = p.y + 1 }",
            "fn put(mut a: [int; 3], i: usize, v: int) { a[i] = v }",
            "fn pair_sum(p: P) -> int { p.x * 10 + p.y }",
            "fn f(x: int) -> int { var y = x",
            "  bump(mut y, 3)",
            "  var p = P { x: y, y: 2 }",
            "  bump_p(mut p, 5)",
            "  p.bump(2)",
            "  var a: [int; 3] = [1, 2, 3]",
            "  put(mut a, 1, 9)",
            "  y * 1000 + pair_sum(p) * 10 + a[0] + a[1] * 100 }",
            "fn main() -> int { f(4) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        for name in ("bump", "bump_p", "put", "pair_sum", "f", "P__bump"):
            self.assertEqual("mir", result.pilot[name], name)
        # Inout parameters use the same pointer ABI as AST codegen.
        self.assertIn("ptr noalias %arg_", text)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"inout_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
        # Inout slice call now goes through the pilot with the shared (ptr, len) ABI.
        inout_slice = "\n".join([
            "fn fill(mut v: Slice[int], x: int) { for i in 0..v.len { v[i] = x } }",
            "fn h(n: int) -> int { var a: [int; 4] = [1, 2, 3, 4]",
            "  var v = a.as_mut_slice()",
            "  fill(mut v, n)",
            "  a[0] }",
            "fn main() -> int { h(5) }",
            "",
        ])
        _t, _txt, sres, _rep = _generate(inout_slice, pilot=True)
        self.assertEqual("mir", sres.pilot["fill"])
        self.assertEqual("mir", sres.pilot["h"])
        for debug in (False, True):
            outcomes = []
            for pilot in (False, True):
                done, exe = _build(inout_slice, f"insl_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                outcomes.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(outcomes[0], outcomes[1], f"inout slice debug={debug}")

    def test_pilot_slice_bulk_methods_match_ast(self):
        source = "\n".join([
            "fn f(x: int) -> int { var a: [int; 4] = [1, 2, 3, 4]",
            "  var v = a.as_mut_slice()",
            "  v.fill(x)",
            "  v.swap(0, 2)",
            "  var b: [int; 4] = [7, 8, 9, 10]",
            "  let w = b.as_slice()",
            "  v.copy_from_slice(w)",
            "  a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3] }",
            "fn g() -> int { var a: [int; 3] = [1, 2, 3]",
            "  var v = a.as_mut_slice()",
            "  v.fill(6)",
            "  v.swap(0, 1)",
            "  a[0] * 100 + a[1] * 10 + a[2] }",
            "fn main() -> int { f(5) + g() * 10000 }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["f"])
        self.assertEqual("mir", result.pilot["g"])
        self.assertIn("llvm.memmove", text)
        self.assertIn("%mloop", text)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"bulk_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
        # Out-of-range swap traps with the same message/location as AST codegen.
        trap = "\n".join([
            "fn f() -> int { var a: [int; 3] = [1, 2, 3]",
            "  var v = a.as_mut_slice()",
            "  v.swap(0, 9)",
            "  a[0] }",
            "fn main() -> int { f() }",
            "",
        ])
        for debug in (False, True):
            outcomes = []
            for pilot in (False, True):
                done, exe = _build(trap, f"bulk_trap_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                outcomes.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(outcomes[0], outcomes[1], f"trap debug={debug}")
            self.assertIn("index out of bounds", outcomes[0][2] + outcomes[0][1])

    def test_pilot_bounded_slice_views_match_ast(self):
        source = "\n".join([
            "fn f(n: int) -> int { var a: [int; 5] = [1, 2, 3, 4, 5]",
            "  let s = a[1..4]",
            "  let t = s[1..3]",
            "  var b: [int; 3] = [9, 8, 7]",
            "  let w = b.as_mut_slice()",
            "  let u = w[0..2]",
            "  return t[0] * 100 + t[1] * 10 + u[1] + n }",
            "fn main() -> int { f(4) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["f"])
        self.assertIn("icmp ule i64", text)   # bounds guard for lo <= hi <= len
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"bslice_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
        trap = "\n".join([
            "fn f() -> int { var a: [int; 4] = [1, 2, 3, 4]",
            "  let s = a[1..9]",
            "  s[0] }",
            "fn main() -> int { f() }",
            "",
        ])
        for debug in (False, True):
            outcomes = []
            for pilot in (False, True):
                done, exe = _build(trap, f"bslice_trap_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1000:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                outcomes.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(outcomes[0], outcomes[1], f"trap debug={debug}")
            self.assertIn("slice bounds out of range", outcomes[0][2] + outcomes[0][1])

    def test_pilot_array_sort_matches_ast(self):
        source = "\n".join([
            "fn f(x: int) -> int { var a: [int; 4] = [9, x, 2, 5]",
            "  a.sort()",
            "  a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3] }",
            "struct H { arr: [int; 3] }",
            "fn g(x: int) -> int { var h = H { arr: [3, x, 1] }",
            "  h.arr.sort()",
            "  h.arr[0] * 100 + h.arr[1] * 10 + h.arr[2] }",
            "fn main() -> int { f(4) * 10000 + g(2) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["f"])
        self.assertEqual("mir", result.pilot["g"])
        self.assertIn("call void @sort_numbers", text)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"sort_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
        # A1: only natural-order numeric types handled by runtime @sort_numbers go through the pilot.
        supported = {"i32", "u32", "int", "u64", "usize"}
        for ty in ("i8", "u8", "i16", "u16", "i32", "u32", "isize", "int", "u64", "usize"):
            src = "\n".join([
                f"fn f() -> int {{ var a: [{ty}; 4] = [9, 4, 2, 5]",
                "  a.sort()",
                "  a[0] as int * 100 + a[1] as int * 10 + a[2] as int }",
                "",
            ])
            _t, ir, res, _r = _generate(src, pilot=True, profile="release", target="win64")
            if ty in supported:
                self.assertEqual("mir", res.pilot["f"], ty)
                self.assertIn("call void @sort_numbers", ir, ty)
            else:
                self.assertTrue(res.pilot["f"].startswith("vec_sort element type"), (ty, res.pilot["f"]))
                self.assertNotIn("call void @sort_numbers", ir, ty)
        unsupported_native = "\n".join([
            "fn a8() -> int { var a: [i8; 5] = [9, 4, 2, 5, 1]",
            "  a.sort()",
            "  a[0] as int * 100 + a[1] as int * 10 + a[2] as int }",
            "fn au16() -> int { var a: [u16; 3] = [300, 20, 100]",
            "  a.sort()",
            "  a[0] as int + a[1] as int }",
            "fn main() -> int { a8() * 1000 + au16() }",
            "",
        ])
        _t, ir, res, _r = _generate(unsupported_native, pilot=True)
        self.assertNotEqual("mir", res.pilot["a8"])
        self.assertNotEqual("mir", res.pilot["au16"])
        for debug in (False, True):
            for pilot in (False, True):
                done, exe = _build(unsupported_native, f"sort_fb_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                self.assertEqual(124120, ran.returncode, (debug, pilot))  # 124*1000 + (100+300)

    def test_pilot_debug_parameter_indices_and_no_llvm_warnings(self):
        cases = [
            ("three", "fn area(width: int, height: int, depth: int) -> int { let n = width * height\n n + depth }\nfn main() -> int { area(2, 3, 4) }", 1, 2, 3),
            ("one", "fn area(width: int) -> int { width + 1 }\nfn main() -> int { area(2) }", 1, None, None),
            ("slice_first", "fn area(list: Slice[int], index: usize) -> int { list[index] }\nfn main() -> int { var a: [int; 3] = [1, 2, 3]\n area(a.as_slice(), 1) }", None, 2, None),
            ("mut", "fn area(mut value: int, add: int) -> int { value += add\n value }\nfn main() -> int { var a = 1\n area(mut a, 2) }", 1, 2, None),
        ]
        for name, source, a, b, c in cases:
            _t, ir, res, _r = _generate(source, pilot=True, profile="debug")
            self.assertEqual("mir", res.pilot["area"], name)
            found = {n: int(pos) for n, pos in re.findall(r'!DILocalVariable\(name: "([^"]+)", arg: (\d+)', ir)}
            expected = {k: v for k, v in
                        (("width", a), ("height", b), ("depth", c), ("list", a), ("index", b),
                         ("value", a), ("add", b)) if v is not None}
            for key, value in expected.items():
                if key in found:
                    self.assertEqual(value, found[key], (name, found))
            if name == "three":
                self.assertEqual({"width": 1, "height": 2, "depth": 3}, found)
            if name == "slice_first":
                self.assertEqual(2, found.get("index"), found)
            if name == "mut":
                self.assertEqual({"value": 1, "add": 2}, found)
            done, exe = _build(source, f"a2_{name}", pilot=True, debug=True)
            self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
            warnings = (done.stdout + done.stderr).lower()
            self.assertNotIn("conflicting debug info", warnings, name)
            self.assertNotIn("invalid debug info", warnings, name)
            self.assertNotIn("ignoring invalid debug", warnings, name)

    def test_pilot_function_pointer_calls_match_ast(self):
        source = "\n".join([
            "fn half(x: int) -> int { x / 2 }",
            "fn twice(x: int) -> int { x * 2 }",
            "fn apply(x: int) -> int { let f = half",
            "  f(x) }",
            "fn call_with(x: int, f: fn(int) -> int) -> int { f(x) }",
            "fn main() -> int { apply(9) + call_with(4, twice) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True)
        for name in ("half", "twice", "apply", "call_with"):
            self.assertEqual("mir", result.pilot[name], name)
        self.assertIn("icmp eq ptr", text)          # null function-pointer guard
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"fp_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
            self.assertEqual(12, built[0][0])       # 9 / 2 + 4 * 2
        # Simple non-escaping closure inlined by sema also runs through the pilot.
        closure = "\n".join([
            "fn f(x: int) -> int { let g = |y: int| y + x",
            "  g(1) }",
            "fn main() -> int { f(2) }",
            "",
        ])
        _t, _text, cres, _rep = _generate(closure, pilot=True)
        self.assertEqual("mir", cres.pilot["f"])

    def test_pilot_debug_metadata_and_contract_source_locations(self):
        source = "\n".join([
            "fn work(n: int) -> int require n > 0 { n + 1 }",
            "fn main() -> int { work(2) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True, profile="debug")
        self.assertEqual("mir", result.pilot["work"])
        head = text[text.index("; function work (MIR pilot)"):]
        self.assertIn("!dbg !", head)
        self.assertIn("!DISubprogram", text)
        self.assertIn("!DILocation", text)
        self.assertIn("!llvm.dbg.cu", text)
        # The debug location attached to the contract comparison points at the clause line (1).
        self.assertIn("line: 1, column:", text)
        # Lexical block scope, parameter/local variable metadata and dbg.declare intrinsics.
        self.assertIn("distinct !DILexicalBlock", text)
        self.assertIn('!DILocalVariable(name: "n", arg: 1', text)
        self.assertIn("@llvm.dbg.declare", text)
        block = re.search(r"^!(\d+) = distinct !DILexicalBlock\(", text, re.M)
        self.assertIsNotNone(block)
        self.assertRegex(text, rf"!DILocation\([^)]*scope: !{block.group(1)}\)")
        rich = "\n".join([
            "struct P { x: int",
            "  y: int }",
            "enum E { A",
            "  B(int) }",
            "fn work(n: int) -> int { var p = P { x: n, y: 2 }",
            "  var a: [int; 2] = [p.x, p.y]",
            "  let t = (p.x, p.y)",
            "  let e = E.B(n)",
            "  let m = a[0] + a[1] + t.0",
            "  p.x = m",
            "  p.x + n }",
            "fn main() -> int { work(2) }",
            "",
        ])
        _t, rtext, rresult, _r = _generate(rich, pilot=True, profile="debug")
        self.assertEqual("mir", rresult.pilot["work"])
        for name in ('"n", arg: 1', '"p"', '"a"', '"t"', '"e"', '"m"'):
            self.assertIn(f"!DILocalVariable(name: {name}", rtext)
        self.assertGreaterEqual(rtext.count("@llvm.dbg.declare"), 6)
        self.assertIn("!DICompositeType(tag: DW_TAG_structure_type", rtext)
        self.assertIn("!DICompositeType(tag: DW_TAG_array_type", rtext)
        self.assertIn('DW_TAG_member, name: "x"', rtext)
        self.assertIn('DW_TAG_member, name: "0"', rtext)
        self.assertIn('!DICompositeType(tag: DW_TAG_structure_type, name: "E"', rtext)
        self.assertIn("!DISubrange(count: 2)", rtext)
        for debug in (True,):
            built = []
            for pilot in (False, True):
                done, exe = _build(rich, f"dbgmeta_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], "debug build with variable metadata")

    def test_pilot_debug_copy_move_sites_follow_assignment_lines(self):
        source = "\n".join([
            "fn assign(a: int, b: int) -> int {",
            "  var x = a",
            "  x = b",
            "  x = x + 1",
            "  x",
            "}",
            "fn main() -> int { assign(2, 5) }",
            "",
        ])
        typed, text, result, _report = _generate(source, pilot=True, profile="debug")
        self.assertEqual("mir", result.pilot["assign"])
        from core.tree import walk
        line_of = {n.node_id: n.span.line for n in walk(typed.functions["assign"].ast)
                   if getattr(n, "span", None) is not None}
        from mir import lower_program
        fn = lower_program(typed, ["assign"]).function("assign")
        copy_lines = {line_of[ins.site] for b in fn.blocks for ins in b.instructions
                      if type(ins).__name__ in ("Copy", "Move") and ins.site in line_of}
        self.assertTrue({2, 3, 4, 5} <= copy_lines, copy_lines)
        locations = {int(m.group(1)): int(m.group(2)) for m in re.finditer(
            r"^!(\d+) = !DILocation\(line: (\d+), column: (\d+)", text, re.M)}
        start = text.index("; function assign (MIR pilot)")
        end = text.find("\n; function ", start + 1)
        fpart = text[start:end if end != -1 else len(text)]
        store_lines = set()
        for line in fpart.splitlines():
            if "store i64" not in line:
                continue
            found = re.search(r"!dbg !(\d+)", line)
            if found:
                store_lines.add(locations[int(found.group(1))])
        self.assertTrue({2, 3, 4, 5} <= store_lines, store_lines)
        # Owned stores lower to Move with the same statement site.
        owned_typed, errors = check("fn owned(n: int) -> int { let v = [n, 2]\n v[0] }\n")
        self.assertEqual([], [d.message for d in errors])
        owned_fn = lower_program(owned_typed, ["owned"]).function("owned")
        moves = [ins for b in owned_fn.blocks for ins in b.instructions if type(ins).__name__ == "Move"]
        self.assertTrue(moves)
        self.assertTrue(all(ins.site is not None for ins in moves))
        import shutil
        from core.clang import clang, ensure_llvm_path
        ensure_llvm_path()
        lldb = Path(clang()).with_name("lldb.exe" if os.name == "nt" else "lldb")
        if not lldb.is_file():
            found_lldb = shutil.which("lldb")
            if not found_lldb:
                self.skipTest("lldb is not installed")
            lldb = Path(found_lldb)
        done, exe = _build(source, "dbgcopy", pilot=True, debug=True)
        self.assertEqual(0, done.returncode, done.stdout + done.stderr)
        commands = ["--batch", "-o", "breakpoint set --file case.klo --line 2", "-o", "run",
                    "-o", "frame info", "-o", "thread step-over", "-o", "frame info",
                    "-o", "thread step-over", "-o", "frame info", "-o", "thread step-over",
                    "-o", "frame info", str(exe)]
        ran = subprocess.run([str(lldb), *commands], capture_output=True, text=True, encoding="utf-8", timeout=60)
        self.assertEqual(0, ran.returncode, ran.stdout + ran.stderr)
        lines = list(dict.fromkeys(int(n) for n in re.findall(r"frame #\d+: .*case\.klo:(\d+)", ran.stdout)))
        self.assertEqual([2, 3, 4, 5], lines, ran.stdout + ran.stderr)

    def test_pilot_debug_enum_payload_types_describe_variants(self):
        source = "\n".join([
            "enum E { Empty",
            "  One(int)",
            "  Pair(i32, int) }",
            "fn work(n: int) -> int {",
            "  let e = E.Pair(n as i32, n + 1)",
            "  match e {",
            "    E.Empty => 0,",
            "    E.One(x) => x,",
            "    E.Pair(a, b) => a as int + b as int",
            "  }",
            "}",
            "fn main() -> int { work(3) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True, profile="debug")
        self.assertEqual("mir", result.pilot["work"])
        self.assertIn('!DICompositeType(tag: DW_TAG_structure_type, name: "E"', text)
        self.assertIn('!DICompositeType(tag: DW_TAG_union_type, name: "E.payload"', text)
        self.assertIn('!DICompositeType(tag: DW_TAG_structure_type, name: "E.One"', text)
        self.assertIn('!DICompositeType(tag: DW_TAG_structure_type, name: "E.Pair"', text)
        self.assertIn('DW_TAG_member, name: "One"', text)
        self.assertIn('DW_TAG_member, name: "Pair"', text)
        for debug in (True,):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"enumdbg_{'p' if pilot else 'a'}", pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2000:] + done.stderr[-1200:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1])
            self.assertEqual(7, built[0][0])

    def test_pilot_nested_debug_scopes_return_site_and_debugger_steps(self):
        source = "\n".join([
            "fn work(n: int) -> int {",
            "  var total = 0",
            "  if n > 0 {",
            "    let a = n + 1",
            "    total = a",
            "  } else {",
            "    total = n - 1",
            "  }",
            "  for i in 0..3 {",
            "    total += i",
            "  }",
            "  total",
            "}",
            "fn main() -> int { work(3) }",
            "",
        ])
        _typed, text, result, _report = _generate(source, pilot=True, profile="debug")
        self.assertEqual("mir", result.pilot["work"])
        blocks = {int(nid): int(parent) for nid, parent in re.findall(
            r"^!(\d+) = distinct !DILexicalBlock\(scope: !(\d+),", text, re.M)}
        sp = int(re.search(r"^!(\d+) = distinct !DISubprogram\(name: \"work\"", text, re.M).group(1))
        root = [nid for nid, parent in blocks.items() if parent == sp]
        self.assertEqual(1, len(root), blocks)
        inner = {nid: parent for nid, parent in blocks.items() if parent == root[0]}
        self.assertGreaterEqual(len(inner), 3, blocks)
        scopes = {name: int(nid) for name, nid in re.findall(
            r'!DILocalVariable\(name: "([^"]+)"(?:, arg: \d+)?, scope: !(\d+)', text)}
        self.assertEqual(root[0], scopes["n"])
        self.assertEqual(root[0], scopes["total"])
        self.assertIn(scopes["a"], inner)
        self.assertIn(scopes["i"], inner)
        self.assertNotEqual(scopes["a"], scopes["i"])
        for scope in (scopes["a"], scopes["i"]):
            self.assertRegex(text, rf"!DILocation\([^)]*scope: !{scope}\)")
        ret = re.search(r"ret i64 [^,]+, !dbg !(\d+)", text).group(1)
        loc = re.search(rf"^!{ret} = !DILocation\(line: (\d+), column: (\d+), scope: !(\d+)\)", text, re.M)
        self.assertEqual(12, int(loc.group(1)), loc.group(0))
        self.assertEqual(root[0], int(loc.group(3)))

        slice_source = "\n".join([
            "fn total(v: Slice[int]) -> int {",
            "  let n = v.len as int",
            "  n",
            "}",
            "fn main() -> int { var a = [1, 2, 3]",
            "  total(a.as_slice()) }",
            "",
        ])
        _t, stext, sresult, _sr = _generate(slice_source, pilot=True, profile="debug")
        self.assertEqual("mir", sresult.pilot["total"])
        for name in ('"v", arg: 1', '"n"'):
            self.assertIn(f"!DILocalVariable(name: {name}", stext)
        self.assertIn("!DICompositeType(tag: DW_TAG_structure_type, name: \"Slice[i64]\"", stext)
        self.assertGreaterEqual(stext.count("@llvm.dbg.declare"), 2)

        simple = "\n".join([
            "fn work(n: int) -> int {",
            "  let a = n + 1",
            "  let b = a * 2",
            "  b",
            "}",
            "fn main() -> int { work(3) }",
            "",
        ])
        import shutil
        from core.clang import clang, ensure_llvm_path
        ensure_llvm_path()
        lldb = Path(clang()).with_name("lldb.exe" if os.name == "nt" else "lldb")
        if not lldb.is_file():
            found = shutil.which("lldb")
            if not found:
                self.skipTest("lldb is not installed")
            lldb = Path(found)
        done, exe = _build(simple, "dbgstep", pilot=True, debug=True)
        self.assertEqual(0, done.returncode, done.stdout + done.stderr)
        commands = ["--batch",
                    "-o", "breakpoint set --file case.klo --line 2",
                    "-o", "run",
                    "-o", "frame info",
                    "-o", "thread step-over",
                    "-o", "frame info",
                    "-o", "thread step-over",
                    "-o", "frame info",
                    "-o", "frame variable",
                    str(exe)]
        ran = subprocess.run([str(lldb), *commands], capture_output=True, text=True, encoding="utf-8", timeout=60)
        self.assertEqual(0, ran.returncode, ran.stdout + ran.stderr)
        lines = list(dict.fromkeys(int(n) for n in re.findall(r"frame #\d+: .*case\.klo:(\d+)", ran.stdout)))
        self.assertEqual([2, 3, 4], lines, ran.stdout + ran.stderr)
        self.assertRegex(ran.stdout, r"\(long long\) n = 3|\(int64_t\) n = 3|\(long\) n = 3")
        self.assertRegex(ran.stdout, r"\(long long\) a = 4|\(int64_t\) a = 4|\(long\) a = 4")
        self.assertRegex(ran.stdout, r"\(long long\) b = 8|\(int64_t\) b = 8|\(long\) b = 8")

    def test_pilot_internal_scalar_calls_match_ast(self):
        source = "\n".join([
            "fn add(a: int, b: int) -> int { a + b }",
            "fn calc(x: int) -> int { add(x, 2) * 2 }",
            "fn main() -> int { calc(5) }",
            "",
        ])
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["add"])
        self.assertEqual("mir", result.pilot["calc"])
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"call_{'dbg' if debug else 'rel'}_{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
            self.assertEqual(14, built[0][0])   # main returns calc(5) = (5 + 2) * 2
        # Non-slice inout calls use the pointer ABI; inout slice calls share the (ptr, len) ABI.
        inout = "\n".join([
            "fn bump(mut x: int) -> int { x += 1",
            "  x }",
            "fn use() -> int { var a = 1",
            "  bump(mut a) }",
            "fn main() -> int { use() }",
            "",
        ])
        _t, _text, res2, _rep = _generate(inout, pilot=True)
        self.assertEqual("mir", res2.pilot["bump"])
        self.assertEqual("mir", res2.pilot["use"])
        with_slice = "\n".join([
            "fn fill(mut v: Slice[int], x: int) { for i in 0..v.len { v[i] = x } }",
            "fn use() -> int { var a: [int; 2] = [1, 2]",
            "  var v = a.as_mut_slice()",
            "  fill(mut v, 7)",
            "  a[0] }",
            "fn main() -> int { use() }",
            "",
        ])
        _t, _text, res3, _rep = _generate(with_slice, pilot=True)
        self.assertEqual("mir", res3.pilot["fill"])
        self.assertEqual("mir", res3.pilot["use"])

    def test_pilot_native_values_memory_and_traps_match_ast(self):
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(SUCCESS_SOURCE, "ok_" + ("pilot" if pilot else "ast"), pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((done.returncode, ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], "pilot differs from AST codegen")
            self.assertEqual(0, built[0][1])

        trap_sources = {
            "bounds": "fn read(v: Slice[int], i: usize) -> int { v[i] }\n"
                      "fn main() -> int {\n  let a = [1, 2, 3]\n  let s = a.as_slice()\n  read(s, 5)\n}\n",
            "loop_bounds": "fn sumn(v: Slice[int], n: usize) -> int {\n  var s = 0\n"
                           "  for i in 0..n { s += v[i] }\n  s\n}\n"
                           "fn main() -> int {\n  let a = [4, 5, 6]\n  sumn(a.as_slice(), 5)\n}\n",
            "divide": "fn div(a: int, b: int) -> int { a / b }\n"
                      "fn main() -> int { div(5, 0) }\n",
            "overflow": "fn add(a: int, b: int) -> int { a + b }\n"
                        "fn main() -> int { add(9223372036854775807, 1) }\n",
            "shift": "fn sh(a: int, b: int) -> int { a << b }\n"
                     "fn main() -> int { sh(1, 64) }\n",
            "loop_overflow": "fn burst(v: Slice[int]) -> int {\n  var s = 0\n"
                             "  for i in 0..v.len { s += v[i] }\n  s\n}\n"
                             "fn main() -> int {\n  let a = [9223372036854775807, 1]\n"
                             "  burst(a.as_slice())\n}\n",
        }
        for case, source in trap_sources.items():
            for debug in (False, True):
                results = []
                for pilot in (False, True):
                    done, exe = _build(source, f"{case}_{'pilot' if pilot else 'ast'}", pilot=pilot, debug=debug)
                    self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1500:])
                    ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                    results.append((ran.returncode, ran.stdout, ran.stderr))
                self.assertEqual(results[0], results[1], f"{case} debug={debug}")
                self.assertNotEqual(0, results[0][0], f"{case} did not stop")

    def test_pilot_records_bounds_decisions_and_omits_only_proven_checks(self):
        source = (
            "fn read_at(v: Slice[int], i: usize) -> int { v[i] }\n"
            "fn sum_slice(v: Slice[int]) -> int { var s = 0\n"
            "  for i in 0..v.len { s += v[i] }\n  s }\n"
            "fn main() -> int { 0 }\n"
        )
        _typed, text, result, report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["read_at"])
        self.assertEqual("mir", result.pilot["sum_slice"])
        by_fn = {c["function"]: c for c in report["checks"] if c["kind"] == "bounds"}
        self.assertEqual(("kept", "kept_unproven"),
                         (by_fn["read_at"]["outcome"], by_fn["read_at"]["reason"]))
        self.assertEqual(("removed", "sema_bounds_proven"),
                         (by_fn["sum_slice"]["outcome"], by_fn["sum_slice"]["reason"]))
        self.assertEqual("loop_range_bounds", by_fn["sum_slice"]["evidence"]["sema_rule"])
        # Entry-level unproven index has a real check in the pilot IR; proven loop index does not.
        read_ir = text[text.index("; function read_at (MIR pilot)"):text.index("; function sum_slice")]
        sum_ir = text[text.index("; function sum_slice (MIR pilot)"):]
        self.assertIn("icmp uge i64", read_ir)
        self.assertNotIn("icmp uge i64", sum_ir)

        _typed, debug_text, _result, debug_report = _generate(source, pilot=True, profile="debug")
        debug_by_fn = {c["function"]: c for c in debug_report["checks"] if c["kind"] == "bounds"}
        self.assertEqual(("kept", "debug_profile"),
                         (debug_by_fn["sum_slice"]["outcome"], debug_by_fn["sum_slice"]["reason"]))
        debug_sum = debug_text[debug_text.index("; function sum_slice (MIR pilot)"):]
        self.assertIn("icmp uge i64", debug_sum)

    def test_pilot_decision_report_matches_ast_for_covered_checks(self):
        source = (
            "fn read_at(v: Slice[int], i: usize) -> int { v[i] }\n"
            "fn sum_slice(v: Slice[int]) -> int { var s = 0\n"
            "  for i in 0..v.len { s += v[i] }\n  s }\n"
            "fn main() -> int { 0 }\n"
        )
        for profile in ("release", "debug"):
            _t, _text, _r, ast_report = _generate(source, pilot=False, profile=profile)
            _t, _text, _r, pilot_report = _generate(source, pilot=True, profile=profile)
            ast_checks = [c for c in ast_report["checks"] if c["function"] in ("read_at", "sum_slice")]
            pilot_checks = [c for c in pilot_report["checks"] if c["function"] in ("read_at", "sum_slice")]
            keys = ("id", "kind", "function", "line", "text", "sema_proof", "outcome", "reason", "proof")
            self.assertEqual([{k: c[k] for k in keys} for c in ast_checks],
                             [{k: c[k] for k in keys} for c in pilot_checks], profile)
            # AST codegen is the legacy path (MIR certificate not applicable); the pilot reports
            # the independent certificate separately from the sema claim.
            self.assertTrue(all(c["mir_certificate"] == "not_applicable" for c in ast_checks), profile)
            self.assertEqual({"certified", "not_certified"},
                             {c["mir_certificate"] for c in pilot_checks}, profile)

    def test_pilot_float_scalars_casts_methods_and_collections_match_ast(self):
        source = """
fn fsum(a: float, b: float) -> float { (a + b) * 2.5 / 3.0 - a.abs() }
fn f32mix(x: f32) -> f32 {
  let y = x * 1.5 - 0.25
  if y > 0.0 { y } else { -y }
}
fn fcmp(a: float, b: float) -> bool { a < b or a != b and not (a == a) }
fn fcast(x: float) -> int { x as int }
fn fcast_i(x: int) -> float { x as float }
fn fcast_u(x: u64) -> float { x as float }
fn fcast_back(x: float) -> u64 { x as u64 }
fn fminmax(a: float, b: float) -> float { a.max(b) - a.min(b) }
fn fbits(x: i32) -> int { x.popcnt() + x.clz() + x.ctz() }
fn fvec(v: [float]) -> float {
  var s = 0.0
  for x in v { s += x.abs() }
  s
}
fn fopt(x: float) -> float? { if x > 1.0 { Some(x.sqrt()) } else { None } }
fn main() {
  print(fsum(1.5, 2.0), f32mix(2.0), fcmp(0.0 / 0.0, 1.0))
  print(fcast(-2.9), fcast_i(-7), fcast_u(18446744073709551615 as u64), fcast_back(42.0))
  print(fminmax(1.5, 4.0), fbits(12 as i32), fvec([1.5, -2.5, 3.0]))
  print(fopt(9.0), fopt(0.5))
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        for name in ("fsum", "f32mix", "fcmp", "fcast", "fcast_i", "fcast_u", "fcast_back",
                     "fminmax", "fbits", "fvec", "fopt"):
            self.assertEqual("mir", result.pilot[name], name)
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"float{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
            self.assertEqual(0, built[0][0])

    def test_pilot_float_cast_traps_match_ast(self):
        sources = (
            "fn f(x: float) -> int { x as int }\nfn main() { print(f(1.0e30)) }\n",
            "fn g(x: float) -> u64 { x as u64 }\nfn main() { print(g(0.0 / 0.0)) }\n",
        )
        for index, source in enumerate(sources):
            _typed, _text, result, _report = _generate(source, pilot=True)
            self.assertEqual("mir", result.pilot["f" if index == 0 else "g"])
            outcomes = []
            for pilot in (False, True):
                done, exe = _build(source, f"floatrap{index}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=False)
                self.assertEqual(0, done.returncode, done.stdout[-2500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                outcomes.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertNotEqual(0, outcomes[0][0], index)
            self.assertEqual(outcomes[0], outcomes[1], index)

    def test_pilot_owned_enum_match_releases_unkept_fields(self):
        source = """
struct Token { n: int
  mut fn drop() { print("drop", self.n) } }
enum Held { One(Token), Two(Token), Empty }
fn take(h: Held) -> int {
  match h {
    One(t) => t.n + 10,
    Two(_) => 20,
    Empty => 0
  }
}
fn main() {
  print(take(Held.One(Token { n: 1 })))
  print(take(Held.Two(Token { n: 2 })))
  print(take(Held.Empty))
}
"""
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["take"])
        for debug in (False, True):
            built = []
            for pilot in (False, True):
                done, exe = _build(source, f"held{'d' if debug else 'r'}{'p' if pilot else 'a'}",
                                   pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                built.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(built[0], built[1], f"debug={debug}")
            self.assertEqual(0, built[0][0])
            self.assertIn("drop 2", built[0][1])

    def _everywhere(self, source: str, *names: str) -> set:
        """What the program says in the interpreter and in the four native builds; `names` must take the MIR path."""
        from cases import kaelo
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual({n: "mir" for n in names}, {n: result.pilot[n] for n in names})
        with tempfile.TemporaryDirectory(prefix="kaelo-pilot-same-") as tmp:
            path = Path(tmp) / "case.klo"
            path.write_text(source, encoding="utf-8", newline="\n")
            said = {kaelo("run", "--interp", path).stdout}
        for debug in (False, True):
            for pilot in (False, True):
                done, exe = _build(source, f"same{'d' if debug else 'r'}{'p' if pilot else 'a'}", pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-2500:])
                said.add(subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60).stdout)
        return said

    def test_parts_of_a_matched_enum_end_last_first(self):
        """GUIDE: what was made last is closed first. It holds for parts with a name, for parts without one, and for a mix."""
        source = """
struct Token { n: int
  mut fn drop() { print("drop", self.n) } }
enum Held { Three(Token, Token, Token), Empty }
fn make(i: int) -> Held { Held.Three(Token { n: i }, Token { n: i + 1 }, Token { n: i + 2 }) }
fn none(i: int) -> int { match make(i) { Three(_, _, _) => 0, Empty => 1 } }
fn middle(i: int) -> int { match make(i) { Three(_, b, _) => b.n, Empty => 1 } }
fn every(i: int) -> int { match make(i) { Three(a, b, c) => a.n + b.n + c.n, Empty => 1 } }
fn main() {
  print(none(10))
  print(middle(20))
  print(every(30))
}
"""
        want = "drop 12\ndrop 11\ndrop 10\n0\ndrop 22\ndrop 20\ndrop 21\n21\ndrop 32\ndrop 31\ndrop 30\n93\n"
        self.assertEqual({want}, self._everywhere(source, "none", "middle", "every"))

    def test_a_stop_says_where_and_why(self):
        for body, want in (("let y = x.abs()\n  y", "the result of '-' does not fit in int at case.klo:3:11"),
                           ("if x < 0 { panic(\"no\") }\n  x", "no at case.klo:3:14")):
            source = f"fn f(x: int) -> int {{\n  let z = 1\n  {body}\n}}\nfn main() {{ print(f(-9223372036854775807 - 1)) }}\n"
            _typed, _text, result, _report = _generate(source, pilot=True)
            self.assertEqual("mir", result.pilot["f"])
            for debug in (False, True):
                for pilot in (False, True):
                    done, exe = _build(source, f"stop{'d' if debug else 'r'}{'p' if pilot else 'a'}", pilot=pilot, debug=debug)
                    self.assertEqual(0, done.returncode, done.stdout[-2500:])
                    ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                    self.assertEqual((101, f"stopped: {want}"), (ran.returncode, ran.stderr.strip()), (debug, pilot))

    def test_pilot_library_calls_match_ast_in_debug_and_release(self):
        source = '''fn sum_all(v: Slice[int]) -> int { v.sum() }
fn upper_len(s: str) -> int { s.upper().len as int }
fn parse_or(s: str, d: int) -> int { match s.to_int() { n => n, None => d } }
fn join_len(xs: Slice[str]) -> int { xs.join(",").len as int }
fn queue_ops() -> int {
  var q = [1, 2, 3]
  let a = q.pop_front() ?? 0
  q.push_front(a + 7)
  a * 100 + q[0] * 10 + q.len
}
struct Acc { owner: str, money: int }
fn key_sort() -> int {
  var ps = [Acc { owner: "z", money: 1 }, Acc { owner: "a", money: 3 }]
  ps.sort_by_key(|p| p.owner)
  ps[0].money * 10 + ps[0].owner.len as int
}
fn rev_join(v: [int]) -> int {
  let w = v.reversed()
  let s = w.join("-")
  s.len as int + w.len as int * 10
}
fn bool_checks(s: str) -> int {
  var n = 0
  for c in s { if c.is_alpha() { n += 1 } else if c.is_digit() { n += 2 } else if c.is_upper() { n += 4 } }
  n
}
fn text_rev(s: str) -> int { s.reversed().len as int }
fn main() {
  print(sum_all([1, 2, 3]))
  print(upper_len("ab"))
  print(parse_or("42", -1), parse_or("zz", -1))
  print(join_len(["a", "bb"]))
  print(queue_ops())
  print(key_sort())
  print(rev_join([1, 2]))
  print(bool_checks("a1B"))
  print(text_rev("abcd"))
}
'''
        _typed, _text, result, _report = _generate(source, pilot=True)
        for name in ("sum_all", "upper_len", "parse_or", "join_len", "queue_ops",
                     "key_sort", "rev_join", "bool_checks", "text_rev"):
            self.assertEqual("mir", result.pilot[name], name)
        for debug in (False, True):
            outcomes = []
            for pilot in (False, True):
                done, exe = _build(source, f"libcalls_{'p' if pilot else 'a'}", pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1500:])
                ran = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=60)
                outcomes.append((ran.returncode, ran.stdout, ran.stderr))
            self.assertEqual(outcomes[0], outcomes[1], f"debug={debug}")
            self.assertEqual(0, outcomes[0][0])
            self.assertTrue(outcomes[0][1].strip())

    def test_pilot_library_stops_report_caller_location(self):
        source = '''fn replace_bad(s: str) -> int {
  let t = s.replace("", "x")
  t.len as int
}
fn remove_bad(n: int) -> int {
  var v = [1, 2]
  return v.remove(n)
}
fn main() -> int {
  let a = env.args()
  if a.len > 0 { remove_bad(5) }
  replace_bad("abc")
}
'''
        _typed, _text, result, _report = _generate(source, pilot=True)
        self.assertEqual("mir", result.pilot["replace_bad"])
        self.assertEqual("mir", result.pilot["remove_bad"])
        expected = {
            (): "stopped: replace() of an empty text at case.klo:2:11",
            ("x",): "stopped: remove at 5, but the list has 2 elements at case.klo:7:10",
        }
        for debug in (False, True):
            outcomes = {}
            for pilot in (False, True):
                done, exe = _build(source, f"libstop_{'p' if pilot else 'a'}", pilot=pilot, debug=debug)
                self.assertEqual(0, done.returncode, done.stdout[-1500:] + done.stderr[-1500:])
                for args, want in expected.items():
                    ran = subprocess.run([str(exe), *args], capture_output=True, text=True,
                                         encoding="utf-8", timeout=60)
                    outcomes[(pilot, args)] = (ran.returncode, ran.stderr.strip())
                    self.assertEqual((101, want), outcomes[(pilot, args)], (debug, pilot, args))
            for args in expected:
                self.assertEqual(outcomes[(False, args)], outcomes[(True, args)], (debug, args))

    def test_pilot_library_owned_memory_matches_ast(self):
        from core.layout import host_target
        from tools.compile import compile_program
        from tools.front import Front

        source = '''fn churn(n: int) -> int {
  var total = 0
  for i in 0..n {
    let a = [i, i + 1, i + 2]
    let w = a.reversed()
    let s = w.join("-")
    total += s.len as int + w.sum()
    var q = ["x".to_string()]
    q.push_front("y".to_string())
    let p = q.pop_front() ?? "z".to_string()
    total += p.len as int + q.len as int
    let u = "abc".upper()
    total += u.len as int
  }
  total
}
@test fn library_memory() {
  assert_eq(churn(20), 863)
}
'''
        target = host_target() or ("win64" if os.name == "nt" else "linux64")
        outcomes = []
        for pilot in (False, True):
            folder = Path(tempfile.mkdtemp(prefix="kaelo-lib-mem-"))
            path = folder / "case.klo"
            path.write_text(source, encoding="utf-8", newline="\n")
            exe = folder / ("libmem" + EXE)
            checked = Front(str(path)).read(mode="test", target=target)
            made = compile_program(checked, exe, "exe", target=target, profile="release",
                                   test_runner=True, mir_pilot=pilot)
            self.assertEqual("mir" if pilot else "pilot disabled", made["mir_pilot"]["churn"])
            ran = subprocess.run([str(exe), "1337", "1", "library_memory"], capture_output=True,
                                 text=True, encoding="utf-8", timeout=60)
            self.assertEqual(0, ran.returncode, ran.stdout[-1500:] + ran.stderr[-1500:])
            line = next(line for line in ran.stdout.splitlines() if line.startswith("RESULT\t"))
            fields = line.split("\t")
            self.assertEqual(["RESULT", "library_memory"], fields[:2])
            outcomes.append((fields[2], fields[4], int(fields[3])))
        self.assertEqual(outcomes[0], outcomes[1])
        self.assertEqual(("0", "0"), outcomes[0][:2])
        self.assertGreater(outcomes[0][2], 0)

    def test_cli_json_reports_mir_pilot_paths_and_switch(self):
        with tempfile.TemporaryDirectory(prefix="kaelo-pilot-json-") as tmp:
            folder = Path(tmp)
            source_path = folder / "p.klo"
            source_path.write_text(SUCCESS_SOURCE, encoding="utf-8", newline="\n")
            out = folder / "p.ll"
            done = subprocess.run([*CLI, "build", str(source_path), "--json", "-o", str(out)],
                                  capture_output=True, text=True, encoding="utf-8", cwd=str(ROOT), timeout=180)
            self.assertEqual(0, done.returncode, done.stderr[-1500:])
            info = json.loads(done.stdout)
            # Production default: eligible functions use the pilot with no opt-in flag.
            self.assertEqual("mir", info["mir_pilot"]["sum_slice"])
            self.assertEqual("mir", info["mir_pilot"]["fill_slice"])
            self.assertIn("entry point", info["mir_pilot"]["main"])
            self.assertIn("MIR pilot", out.read_text(encoding="utf-8"))
            rejected = subprocess.run([*CLI, "build", str(source_path), "--mir-pilot", "-o", str(out)],
                                      capture_output=True, text=True, encoding="utf-8", cwd=str(ROOT), timeout=60)
            self.assertNotEqual(0, rejected.returncode)
            self.assertIn("unrecognized arguments", rejected.stderr + rejected.stdout)


if __name__ == "__main__":
    unittest.main()
