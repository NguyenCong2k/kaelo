"""Stage 3: check decisions are recorded from the actual build and compared conservatively."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from cases import check

ROOT = Path(__file__).resolve().parents[1]
CLI = [sys.executable, "-B", str(ROOT / "kaelo.py")]
NL = "\n"


def _source(*lines: str) -> str:
    return NL.join(lines) + NL


def _generate(source: str, *, profile: str = "release", keep_contracts: bool = False,
              fast: bool = False):
    from codegen import generate
    from core.config import BuildConfig, ContractPlan
    from tools.compile import plan_contracts

    typed, errors = check(source)
    assert not errors, [d.message for d in errors]
    target = "win64" if os.name == "nt" else "linux64"
    cfg = BuildConfig(target=target, profile=profile, keep_contracts=keep_contracts,
                      checked=(profile == "debug" or not fast), clang_flags=())
    if profile == "debug":
        plan = ContractPlan()
    else:
        plan, _doubts, _calls = plan_contracts(typed, "exe", fast, keep_contracts, cfg)
    text, wrong, result = generate(typed, cfg, contract_plan=plan)
    assert not wrong, wrong
    return typed, text, result, result.decision_log.report(cfg)


class Decisions(unittest.TestCase):
    SOURCE_A = _source(
        "fn positive(x: int) -> int require x > 0 { x }",
        "fn main() -> int { positive(7) }",
    )
    SOURCE_B = _source(
        "fn positive(x: int) -> int require x > 0 { x }",
        "fn unknown(x: int) -> int { positive(x) }",
        "fn main() -> int { positive(7) + unknown(3) }",
    )
    SOURCE_C = _source(
        "fn positive(x: int) -> int require x > 0 { x }",
        "fn apply(f: fn(int) -> int, x: int) -> int { f(x) }",
        "fn main() -> int { apply(positive, 3) }",
    )
    LOOP = _source(
        "fn f(v: [int]) -> int {",
        "  var s = 0",
        "  for i in 0..v.len { s += v[i] }",
        "  s",
        "}",
        "fn main() -> int { f([1, 2, 3]) }",
    )
    PARAM_INDEX = _source(
        "fn f(v: [int], i: usize) -> int { v[i] }",
        "fn main() -> int { f([1, 2, 3], 1) }",
    )
    MUTATED_LENGTH = _source(
        "fn f(mut v: [int], flag: bool) -> int {",
        "  var s = 0",
        "  for i in 0..v.len { s += v[i]",
        "    if flag { v.push(i as int) } }",
        "  s",
        "}",
        "fn main() -> int { var a = [1, 2, 3]",
        "  f(mut a, false) }",
    )
    FAST_LOOP = _source(
        "fn f(v: [int], n: int) -> int {",
        "  var s = 0",
        "  for i in 0..n { s += v[i] }",
        "  s",
        "}",
        "fn main() -> int { f([1, 2, 3], 3) }",
    )

    @staticmethod
    def _checks(report, kind):
        return [entry for entry in report["checks"] if entry["kind"] == kind]

    def test_require_decisions_distinguish_proof_from_configuration(self):
        from core.decisions import compare_reports

        _typed, _text, _result, release_a = _generate(self.SOURCE_A)
        _typed, _text, _result, debug_a = _generate(self.SOURCE_A, profile="debug")
        _typed, _text, _result, kept_a = _generate(self.SOURCE_A, keep_contracts=True)
        _typed, _text, _result, kept_b = _generate(self.SOURCE_B, keep_contracts=True)
        _typed, _text, _result, kept_c = _generate(self.SOURCE_C, keep_contracts=True)

        req = self._checks(release_a, "require")[0]
        self.assertEqual(("removed", "release_profile_default"), (req["outcome"], req["reason"]))
        self.assertIn("config:profile=release", req["dependencies"])
        self.assertEqual(("kept", "debug_profile"),
                         (self._checks(debug_a, "require")[0]["outcome"],
                          self._checks(debug_a, "require")[0]["reason"]))
        proven = self._checks(kept_a, "require")[0]
        self.assertEqual(("removed", "proven_at_all_callers"), (proven["outcome"], proven["reason"]))
        self.assertEqual(1, proven["evidence"]["plan_proven_call_sites"])
        new_call = self._checks(kept_b, "require")[0]
        self.assertEqual(("kept", "unproven_call_site"), (new_call["outcome"], new_call["reason"]))
        self.assertEqual(1, new_call["evidence"]["plan_unproven_call_sites"])
        indirect = self._checks(kept_c, "require")[0]
        self.assertEqual(("kept", "address_taken_indirect_call"),
                         (indirect["outcome"], indirect["reason"]))

        lost = compare_reports(kept_a, kept_b)
        self.assertEqual(["proof_lost"], [c["classification"] for c in lost["changes"]])
        self.assertEqual([], lost["unmatched_before"])
        self.assertEqual([], lost["unmatched_after"])
        indirect_lost = compare_reports(kept_a, kept_c)
        self.assertEqual(["proof_lost"], [c["classification"] for c in indirect_lost["changes"]])
        configured = compare_reports(debug_a, release_a)
        self.assertEqual(["disabled_by_configuration"], [c["classification"] for c in configured["changes"]])
        self.assertEqual("release_profile_default", configured["changes"][0]["after"]["reason"])

    def test_bounds_decisions_have_evidence_and_restore_on_length_change(self):
        from core.decisions import compare_reports

        typed, _text, _result, loop = _generate(self.LOOP)
        _typed, _text, _result, loop_debug = _generate(self.LOOP, profile="debug")
        _typed, _text, _result, param = _generate(self.PARAM_INDEX)
        _typed, text_mut, _result, mutated = _generate(self.MUTATED_LENGTH)

        tf = typed.functions["f"]
        self.assertEqual(1, len(tf.bounds_proven))
        idx_node = next(iter(tf.bounds_proven))
        evidence = dict(tf.bounds_evidence[idx_node])
        self.assertEqual(("loop_range_bounds", "i", "v"),
                         (evidence["rule"], evidence["loop_var"], evidence["sequence"]))
        self.assertEqual("same_sequence", evidence["length_relation"])

        loop_entry = self._checks(loop, "bounds")[0]
        self.assertEqual(("removed", "sema_bounds_proven"),
                         (loop_entry["outcome"], loop_entry["reason"]))
        self.assertEqual("loop_range_bounds", loop_entry["evidence"]["sema_rule"])
        self.assertIn("sema:rule=loop_range_bounds", loop_entry["dependencies"])
        debug_entry = self._checks(loop_debug, "bounds")[0]
        self.assertEqual(("kept", "debug_profile"), (debug_entry["outcome"], debug_entry["reason"]))
        self.assertEqual("loop_range_bounds", debug_entry["evidence"]["sema_rule"])

        param_entry = self._checks(param, "bounds")[0]
        self.assertEqual(("kept", "kept_unproven"), (param_entry["outcome"], param_entry["reason"]))
        self.assertNotIn("sema_rule", param_entry["evidence"])

        # Adding a length-changing path inside the loop invalidates the proof while the MIR
        # builder's check record drops the stale evidence.
        _typed_mut, _text, _result, _rep = _generate(self.MUTATED_LENGTH)
        from mir import lower_program
        _typed, errors = check(self.MUTATED_LENGTH)
        self.assertEqual([], [d.message for d in errors])
        mutated_tf = _typed.functions["f"]
        self.assertEqual(frozenset(), mutated_tf.bounds_proven)
        self.assertEqual({}, dict(mutated_tf.bounds_evidence))
        program = lower_program(_typed, ["f"])
        getitems = [ins for block in program.function("f").blocks for ins in block.instructions
                    if getattr(ins, "kind", None) == "__getitem"]
        self.assertTrue(getitems)
        self.assertTrue(all(dict(ins.meta).get("check_site") in dict(program.function("f").check_evidence)
                            for ins in getitems))
        statuses = {dict(program.function("f").check_evidence)[dict(ins.meta)["check_site"]]
                    for ins in getitems}
        self.assertTrue(any(dict(pairs).get("status") == "unproven" for pairs in statuses))

        mutated_entry = self._checks(mutated, "bounds")[0]
        self.assertEqual(("kept", "kept_unproven"), (mutated_entry["outcome"], mutated_entry["reason"]))
        lost = compare_reports(loop, mutated)
        self.assertEqual(["proof_lost"], [c["classification"] for c in lost["changes"]])
        self.assertIn("icmp ult i64", text_mut)
        # debug keeps the proven check; release removes it by proof rather than by configuration
        hidden = compare_reports(loop_debug, loop)
        self.assertEqual(["proof_gained"], [c["classification"] for c in hidden["changes"]])

    def test_bounds_fast_path_is_conditional_not_claimed_proven(self):
        _typed, text, _result, report = _generate(self.FAST_LOOP)
        entry = self._checks(report, "bounds")[0]
        self.assertEqual(("conditional_fast_path", "hoisted_with_fallback"),
                         (entry["outcome"], entry["reason"]))
        self.assertEqual("loop_hoist_precheck", entry["evidence"]["fast_path_reason"])
        self.assertEqual("kept_unproven", entry["evidence"]["fallback_reason"])
        self.assertIn("icmp ult i64", text)  # a real run-time fallback check exists
        # The record never says the check was fully proven.
        self.assertNotEqual("removed", entry["outcome"])

    def test_mir_check_site_is_verified_against_per_function_evidence(self):
        from mir import Block, Builtin, Const, Local, MirFunction, MirProgram, MirVerifyError, Return, verify_program
        fn = MirFunction("g", (), "i64",
                         (Local(0, "v", "Vec[i64]"), Local(1, "i", "usize"), Local(2, "w", "i64")),
                         (Block("entry", (
                             Builtin(0, "vec_new", (), "Vec[i64]", False, (), ()),
                             Const(1, 0, "usize"),
                             Builtin(2, "__getitem", (0, 1), "i64", True, (), (("check_site", 42),)),
                         ), Return(2)),),
                         "entry")
        with self.assertRaises(MirVerifyError) as raised:
            verify_program(MirProgram((fn,)))
        self.assertIn("check_site 42 has no per-function evidence", str(raised.exception))
        good = MirFunction(fn.name, fn.params, fn.return_type, fn.locals, fn.blocks, fn.entry,
                           check_evidence=((42, (("rule", "loop_range_bounds"), ("status", "proven_sema"))),))
        verify_program(MirProgram((good,)))

    def test_cli_build_records_decisions_and_decisions_command_compares(self):
        with tempfile.TemporaryDirectory(prefix="kaelo-decisions-") as tmp:
            folder = Path(tmp)
            first = folder / "positive.klo"
            second = folder / "changed.klo"
            first.write_text(self.SOURCE_A, encoding="utf-8", newline="\n")
            second.write_text(self.SOURCE_B, encoding="utf-8", newline="\n")
            a_json, b_json = folder / "a.json", folder / "b.json"
            for source, target in ((first, a_json), (second, b_json)):
                done = subprocess.run([*CLI, "build", str(source), "--keep-contracts",
                                       "--json", "-o", str(folder / (source.stem + ".ll"))],
                                      capture_output=True, text=True, encoding="utf-8",
                                      cwd=str(ROOT), timeout=120)
                self.assertEqual(0, done.returncode, done.stderr[-2000:])
                report = json.loads(done.stdout)
                self.assertIn("check_decisions", report)
                self.assertTrue(any(c["kind"] == "require" for c in report["check_decisions"]["checks"]))
                target.write_text(done.stdout, encoding="utf-8", newline="\n")
            done = subprocess.run([*CLI, "decisions", str(a_json), str(b_json), "--json"],
                                  capture_output=True, text=True, encoding="utf-8",
                                  cwd=str(ROOT), timeout=60)
            self.assertEqual(0, done.returncode, done.stderr[-2000:])
            compared = json.loads(done.stdout)
            self.assertEqual(["proof_lost"], [c["classification"] for c in compared["changes"]])
            human = subprocess.run([*CLI, "decisions", str(a_json), str(b_json)],
                                   capture_output=True, text=True, encoding="utf-8",
                                   cwd=str(ROOT), timeout=60)
            self.assertEqual(0, human.returncode, human.stderr[-2000:])
            self.assertIn("proof_lost", human.stdout)
            self.assertIn("1 changed", human.stdout)

    def test_unmatched_checks_are_reported_not_guessed(self):
        from core.decisions import compare_reports
        _typed, _text, _result, before = _generate(self.SOURCE_A, keep_contracts=True)
        _typed, _text, _result, after = _generate(self.SOURCE_B, keep_contracts=True)
        # Rename the function identity of the after report: no id matches.
        for entry in after["checks"]:
            if entry["kind"] == "require":
                entry["id"] = entry["id"].replace("positive", "renamed")
                entry["function"] = "renamed"
        compared = compare_reports(before, after)
        self.assertEqual([], compared["changes"])
        self.assertEqual(1, len(compared["unmatched_before"]))
        self.assertEqual(1, len(compared["unmatched_after"]))
        self.assertIn("unmatched", compared["unmatched_before"][0]["note"])

    def test_cert_note_contains_build_decisions(self):
        with tempfile.TemporaryDirectory(prefix="kaelo-decisions-cert-") as tmp:
            folder = Path(tmp)
            source = folder / "p.klo"
            source.write_text(self.SOURCE_A, encoding="utf-8", newline="\n")
            out = folder / ("p" + (".dll" if os.name == "nt" else ".so"))
            done = subprocess.run([*CLI, "build", str(source), "--keep-contracts", "--cert",
                                   "--json", "-o", str(out)],
                                  capture_output=True, text=True, encoding="utf-8",
                                  cwd=str(ROOT), timeout=180)
            self.assertEqual(0, done.returncode, done.stderr[-2000:])
            made = json.loads(done.stdout)
            note = json.loads(Path(made["cert"]).read_text(encoding="utf-8"))
            self.assertIn("check_decisions", note)
            self.assertEqual(made["check_decisions"], note["check_decisions"])
            verified = subprocess.run([*CLI, "cert", str(out), "--json"],
                                      capture_output=True, text=True, encoding="utf-8",
                                      cwd=str(ROOT), timeout=180)
            self.assertEqual(0, verified.returncode, verified.stdout[-2000:] + verified.stderr[-2000:])
            self.assertTrue(json.loads(verified.stdout)["ok"])


if __name__ == "__main__":
    unittest.main()
