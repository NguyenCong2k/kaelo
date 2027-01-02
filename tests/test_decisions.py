"""Stage 3: check decisions are recorded from the actual build and compared conservatively."""
from __future__ import annotations

import dataclasses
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
              keep_ensure: bool = False, fast: bool = False, mir_pilot: bool = True):
    from codegen import generate
    from core.config import BuildConfig, ContractPlan
    from tools.compile import plan_contracts

    typed, errors = check(source)
    assert not errors, [d.message for d in errors]
    target = "win64" if os.name == "nt" else "linux64"
    cfg = BuildConfig(target=target, profile=profile, keep_contracts=keep_contracts,
                      checked=(profile == "debug" or not fast), clang_flags=(),
                      mir_pilot=mir_pilot)
    if profile == "debug":
        plan = ContractPlan()
    else:
        plan, _doubts, _calls = plan_contracts(typed, "exe", fast, keep_ensure or keep_contracts, cfg)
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
        # Same source and evidence, only the build policy changes: debug keeps all checks without
        # evaluating caller proofs, while release --keep-contracts evaluates them.
        policy_on = compare_reports(kept_a, debug_a)
        self.assertEqual(["configuration_changed"], [c["classification"] for c in policy_on["changes"]])
        self.assertEqual(("proven", "not_evaluated"),
                         (policy_on["changes"][0]["before"]["proof"],
                          policy_on["changes"][0]["after"]["proof"]))
        policy_off = compare_reports(debug_a, kept_a)
        self.assertEqual(["configuration_changed"], [c["classification"] for c in policy_off["changes"]])
        self.assertNotIn("proof_lost", [c["classification"] for c in policy_on["changes"]])
        self.assertNotIn("proof_gained", [c["classification"] for c in policy_off["changes"]])

    def test_ensure_proof_loss_is_reported_through_all_build_policies(self):
        from core.decisions import compare_reports

        proven = _source(
            "fn f(x: int) -> int",
            "  ensure result == x",
            "{ x }",
            "fn main() -> int { f(2) }",
        )
        changed = _source(
            "fn f(x: int) -> int",
            "  ensure result == x",
            "{ x + 1 }",
            "fn main() -> int { f(2) }",
        )
        configs = (
            ("release", {}, {"removed", "removed"}),
            ("keep_ensure", {"keep_ensure": True}, {"removed", "kept"}),
            ("keep_contracts", {"keep_contracts": True}, {"removed", "kept"}),
        )
        reports = {}
        for label, kwargs, outcomes in configs:
            _t, _text, _r, before = _generate(proven, **kwargs)
            _t, _text, _r, after = _generate(changed, **kwargs)
            reports[label] = (before, after)
            a = self._checks(before, "ensure")[0]
            b = self._checks(after, "ensure")[0]
            self.assertEqual("proven", a["proof"], label)
            self.assertEqual("proven", a["proof_reason"], label)
            self.assertEqual("proven", a["sema_proof"], label)
            self.assertIs(True, a["evidence"]["plan_proven"], label)
            self.assertEqual("unproven", b["proof"], label)
            self.assertEqual("not_proven", b["proof_reason"], label)
            self.assertEqual("unproven", b["sema_proof"], label)
            self.assertIs(False, b["evidence"]["plan_proven"], label)
            self.assertEqual(outcomes, {a["outcome"], b["outcome"]}, label)
            if label == "release":
                self.assertEqual(("removed", "release_profile_default"),
                                 (a["outcome"], a["reason"]), label)
                self.assertEqual(("removed", "release_profile_default"),
                                 (b["outcome"], b["reason"]), label)
            else:
                self.assertEqual(("removed", "proven_postcondition"),
                                 (a["outcome"], a["reason"]), label)
                self.assertEqual(("kept", "kept_ensure"),
                                 (b["outcome"], b["reason"]), label)
            lost = compare_reports(before, after)
            self.assertEqual(["proof_lost"], [c["classification"] for c in lost["changes"]], label)
            self.assertEqual(0, lost["unchanged"], label)
            self.assertIn("evidence", lost["changes"][0]["causes"], label)
            self.assertEqual(("proven", "unproven"),
                             (lost["changes"][0]["before"]["proof"],
                              lost["changes"][0]["after"]["proof"]), label)
            self.assertEqual(("proven", "not_proven"),
                             (lost["changes"][0]["before"]["proof_reason"],
                              lost["changes"][0]["after"]["proof_reason"]), label)
            reverse = compare_reports(after, before)
            self.assertEqual(["proof_gained"], [c["classification"] for c in reverse["changes"]], label)
            self.assertEqual(0, reverse["unchanged"], label)
        # Same source and different flags: only the build policy changes, never a proof.
        policy_classes = {("proven", "forward"): "configuration_changed",
                          ("proven", "reverse"): "configuration_changed",
                          ("changed", "forward"): "enabled_by_configuration",
                          ("changed", "reverse"): "disabled_by_configuration"}
        for target in ("keep_ensure", "keep_contracts"):
            for before, after, label in ((reports["release"][0], reports[target][0], "proven"),
                                         (reports["release"][1], reports[target][1], "changed")):
                compared = compare_reports(before, after)
                self.assertEqual(0, compared["unchanged"], (label, target))
                self.assertEqual([policy_classes[(label, "forward")]],
                                 [c["classification"] for c in compared["changes"]], (label, target))
                reverse = compare_reports(after, before)
                self.assertEqual([policy_classes[(label, "reverse")]],
                                 [c["classification"] for c in reverse["changes"]], (label, target))
        # Changing both flag and source must still expose the proof loss/gain.
        mixed_lost = compare_reports(reports["release"][0], reports["keep_ensure"][1])
        self.assertEqual(["proof_lost"], [c["classification"] for c in mixed_lost["changes"]])
        self.assertIn("policy", mixed_lost["changes"][0]["causes"])
        self.assertIn("evidence", mixed_lost["changes"][0]["causes"])
        mixed_gain = compare_reports(reports["keep_ensure"][1], reports["release"][0])
        self.assertEqual(["proof_gained"], [c["classification"] for c in mixed_gain["changes"]])

    def test_ensure_proof_reasons_survive_build_reports_and_comparison(self):
        import copy
        from unittest import mock
        from core.decisions import compare_reports

        def with_ensure(body: str, *, require: str = "", called: bool = True) -> str:
            call = "f(2)" if called else "0"
            return _source(
                f"fn f(x: int) -> int{f' require {require}' if require else ''}",
                "  ensure result == x",
                f"{{ {body} }}",
                f"fn main() -> int {{ {call} }}",
            )

        proven = with_ensure("x")
        panic = with_ensure('panic("oops")')
        vacuous = with_ensure("x", require="x > 0 and x < 0")
        no_caller_vacuous = _source(
            "fn f(x: int) -> int",
            "  require x > 0",
            "  require x < 0",
            "  ensure result == x",
            "{ x }",
            "fn main() -> int { 0 }",
        )
        unsupported = with_ensure("defer { let _ = x }\n  x")
        no_caller = with_ensure("x", called=False)
        for source, proof, proof_reason, reason, outcome in (
                (proven, "proven", "proven", "proven_postcondition", "removed"),
                (panic, "vacuous", "unreachable_return", "proven_postcondition", "removed"),
                (vacuous, "vacuous", "vacuous_require", "proven_postcondition", "removed"),
                (no_caller_vacuous, "vacuous", "vacuous_require", "proven_postcondition", "removed"),
                (unsupported, "unproven", "unsupported", "kept_ensure", "kept"),
                (no_caller, "proven", "proven", "proven_postcondition", "removed")):
            _t, _text, _r, report = _generate(source, keep_contracts=True)
            entry = self._checks(report, "ensure")[0]
            self.assertEqual((proof, proof_reason, outcome, reason),
                             (entry["proof"], entry["proof_reason"], entry["outcome"], entry["reason"]),
                             source.splitlines()[2:4])
            self.assertNotEqual("proven_at_all_callers", entry["reason"],
                                "an ensure is checked at the function body, not at callers")
            self.assertEqual(proof_reason, entry["evidence"]["plan_proof_reason"])
        _t, _text, _r, base_keep = _generate(proven, keep_contracts=True)
        _t, _text, _r, panic_keep = _generate(panic, keep_contracts=True)
        lost = compare_reports(base_keep, panic_keep)
        self.assertEqual(["proof_lost"], [c["classification"] for c in lost["changes"]])
        self.assertEqual(0, lost["unchanged"])
        self.assertEqual("unreachable_return", lost["changes"][0]["after"]["proof_reason"])
        self.assertIn("unreachable_return", lost["changes"][0]["detail"])
        self.assertEqual(["proof_gained"],
                         [c["classification"] for c in compare_reports(panic_keep, base_keep)["changes"]])
        _t, _text, _r, vacuous_keep = _generate(vacuous, keep_contracts=True)
        lost2 = compare_reports(base_keep, vacuous_keep)
        self.assertEqual(["proof_lost"], [c["classification"] for c in lost2["changes"]])
        self.assertEqual("vacuous_require", lost2["changes"][0]["after"]["proof_reason"])
        self.assertIn("vacuous_require", lost2["changes"][0]["detail"])
        self.assertEqual(["proof_gained"],
                         [c["classification"] for c in compare_reports(vacuous_keep, base_keep)["changes"]])
        # Both proofs are empty but with different causes: still not unchanged.
        empties = compare_reports(panic_keep, vacuous_keep)
        self.assertEqual(0, empties["unchanged"])
        self.assertEqual(["proof_source_changed"], [c["changes"][0]["classification"] for c in [empties]])
        self.assertIn("unreachable_return", empties["changes"][0]["detail"])
        self.assertIn("vacuous_require", empties["changes"][0]["detail"])
        reverse_empties = compare_reports(vacuous_keep, panic_keep)
        self.assertEqual(0, reverse_empties["unchanged"])
        self.assertEqual(["proof_source_changed"],
                         [c["changes"][0]["classification"] for c in [reverse_empties]])
        # Unsupported construct keeps its prover reason in the build report.
        _t, _text, _r, unsupported_keep = _generate(unsupported, keep_contracts=True)
        lost3 = compare_reports(base_keep, unsupported_keep)
        self.assertEqual(["proof_lost"], [c["classification"] for c in lost3["changes"]])
        self.assertEqual("unsupported", lost3["changes"][0]["after"]["proof_reason"])
        self.assertEqual(["proof_gained"],
                         [c["classification"] for c in compare_reports(unsupported_keep, base_keep)["changes"]])
        # Fuel exhausted reason, with a tiny proof budget.
        with mock.patch("tools.proof.engine.STEPS", 5):
            _t, _text, _r, fuel = _generate(_source(
                "fn f(x: int) -> int",
                "  ensure result == x + 1",
                "{ x + 1 }",
                "fn main() -> int { f(2) }",
            ), keep_contracts=True)
        fuel_entry = self._checks(fuel, "ensure")[0]
        self.assertEqual(("unproven", "fuel_exhausted"),
                         (fuel_entry["proof"], fuel_entry["proof_reason"]))
        self.assertEqual(("kept", "kept_ensure"), (fuel_entry["outcome"], fuel_entry["reason"]))
        # Old reports lack proof_reason: say the data is missing instead of inventing a proof.
        legacy = copy.deepcopy(base_keep)
        for entry in legacy["checks"]:
            if entry["kind"] == "ensure":
                entry.pop("proof_reason", None)
                entry["evidence"].pop("plan_proof_reason", None)
        missing = compare_reports(legacy, base_keep)
        self.assertEqual(0, missing["unchanged"])
        self.assertEqual(["proof_data_missing"], [c["classification"] for c in missing["changes"]])
        self.assertIn("proof_reason", missing["changes"][0]["detail"])
        self.assertIsNone(missing["changes"][0]["before"]["proof_reason"])
        self.assertEqual("proven", missing["changes"][0]["after"]["proof_reason"])
        # Even two old reports cannot claim the proof data is complete or unchanged.
        both_legacy = compare_reports(legacy, copy.deepcopy(legacy))
        self.assertEqual(0, both_legacy["unchanged"])
        self.assertEqual(["proof_data_missing"],
                         [c["classification"] for c in both_legacy["changes"]])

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
        # The same source and evidence under different policies is a configuration change, not
        # losing or gaining a proof: both reports carry the same sema rule.
        for before, after, label in ((loop, loop_debug, "release->debug"),
                                     (loop_debug, loop, "debug->release")):
            changed = compare_reports(before, after)
            self.assertEqual(["configuration_changed"],
                             [c["classification"] for c in changed["changes"]], label)
            self.assertEqual(("proven", "proven"),
                             (changed["changes"][0]["before"]["proof"],
                              changed["changes"][0]["after"]["proof"]), label)
            self.assertNotIn("proof_lost", [c["classification"] for c in changed["changes"]], label)
            self.assertNotIn("proof_gained", [c["classification"] for c in changed["changes"]], label)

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
        import dataclasses
        from mir import Block, Builtin, Const, Local, MirFunction, MirProgram, MirVerifyError, Return, verify_program
        from mir.bounds_proof import certified_site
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
                           check_evidence=((42, (("rule", "none"), ("reason", "no_sema_bounds_rule"),
                                                 ("status", "unproven"))),))
        verify_program(MirProgram((good,)))
        # A bare proven_sema flag is not a certificate.
        faked = dataclasses.replace(good, check_evidence=((42, (("status", "proven_sema"),)),))
        with self.assertRaises(MirVerifyError) as raised:
            verify_program(MirProgram((faked,)))
        self.assertIn("not a complete certificate", str(raised.exception))

    def test_forged_bounds_evidence_is_rejected_even_with_full_certificate_fields(self):
        import dataclasses
        from mir import MirProgram, MirVerifyError, lower_program, verify_program
        from mir.bounds_proof import certified_site

        read_src = "fn read(v: Slice[int], i: usize) -> int { v[i] }\n"
        typed, errors = check(read_src)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["read"])
        verify_program(program)  # the honest lowering stays valid (unproven, check kept)
        fn = program.function("read")
        site = fn.check_evidence[0][0]
        self.assertEqual("unproven", dict(fn.check_evidence[0][1])["status"])
        full_fake = (
            ("index_expr", "i"), ("index_relation", "direct"),
            ("length_relation", "same_sequence"), ("loop_range", "0..<len"),
            ("loop_var", "i"), ("rule", "loop_range_bounds"), ("rule_version", 1),
            ("sequence", "v"), ("status", "proven_sema"),
        )
        for label, facts in (("status only", (("status", "proven_sema"),)),
                             ("full fake fields", full_fake),
                             ("wrong rule version", tuple((k, 2 if k == "rule_version" else v)
                                                          for k, v in full_fake))):
            bad = dataclasses.replace(fn, check_evidence=((site, facts),))
            with self.assertRaises(MirVerifyError) as raised:
                verify_program(MirProgram((bad,), program.structs, program.enums, program.owning))
            self.assertIn("check_evidence", str(raised.exception), label)
            self.assertFalse(certified_site(bad, site, dict(facts)), label)

        # The same fake attributes on a real loop are still not trusted unless the CFG proves them.
        loop_src = ("fn sum(v: Slice[int]) -> int {\n  var s = 0\n"
                    "  for i in 0..v.len { s += v[i] }\n  s\n}\n")
        ltyped, errors = check(loop_src)
        self.assertEqual([], [d.message for d in errors])
        lprogram = lower_program(ltyped, ["sum"])
        lfn = lprogram.function("sum")
        lsite = lfn.check_evidence[0][0]
        lfacts = dict(lfn.check_evidence[0][1])
        self.assertEqual("proven_sema", lfacts["status"])
        self.assertTrue(certified_site(lfn, lsite, lfacts))
        # Removing the loop compare from the CFG invalidates the certificate even with intact fields.
        blocks = tuple(
            dataclasses.replace(b, instructions=tuple(
                dataclasses.replace(ins, op="==") if getattr(ins, "op", None) == "<" else ins
                for ins in b.instructions))
            if b.label == "for_cond" else b for b in lfn.blocks)
        weakened = dataclasses.replace(lfn, blocks=blocks)
        self.assertFalse(certified_site(weakened, lsite, lfacts))
        # A certificate copied from the loop onto another function's non-loop index is rejected.
        cross = dataclasses.replace(fn, check_evidence=((site, tuple(sorted(lfacts.items()))),))
        with self.assertRaises(MirVerifyError):
            verify_program(MirProgram((cross,), program.structs, program.enums, program.owning))
        # The lowering safety net downgrades an uncertified claim instead of keeping it.
        from mir.bounds_proof import filter_proven_evidence
        filtered = dict(filter_proven_evidence(cross)[0][1])
        self.assertEqual(("unproven", "none", "sema_proof_not_certified_in_mir"),
                         (filtered["status"], filtered["rule"], filtered["reason"]))
        # The pilot consults the same independent checker, never the bare status field.
        from types import SimpleNamespace
        from codegen.mir_pilot import _MirPilot
        pilot = _MirPilot.__new__(_MirPilot)
        pilot.fn = cross
        pilot.evidence = {site: dict(full_fake)}
        pilot._certified = {}
        pilot.em = SimpleNamespace(profile="release")
        self.assertEqual((True, "kept_unproven", "not_certified"), pilot._bounds(site))

    def test_debug_to_debug_losing_proof_is_not_reported_unchanged(self):
        from core.decisions import compare_reports
        loop = _source(
            "fn f(v: Slice[int]) -> int {",
            "  var s = 0",
            "  for i in 0..v.len { s += v[i] }",
            "  s",
            "}",
            "fn main() -> int { f([1, 2, 3]) }",
        )
        changed_bound = _source(
            "fn f(v: Slice[int], n: usize) -> int {",
            "  var s = 0",
            "  for i in 0..n { s += v[i] }",
            "  s",
            "}",
            "fn main() -> int { f([1, 2, 3], 3) }",
        )
        _t, _text, _r, before = _generate(loop, profile="debug")
        _t, _text, _r, after = _generate(changed_bound, profile="debug")
        a, b = self._checks(before, "bounds")[0], self._checks(after, "bounds")[0]
        self.assertEqual(("kept", "debug_profile"), (a["outcome"], a["reason"]))
        self.assertEqual(("kept", "debug_profile"), (b["outcome"], b["reason"]))
        self.assertEqual(("proven", "certified", "proven"),
                         (a["sema_proof"], a["mir_certificate"], a["proof"]))
        self.assertEqual(("unproven", "not_certified", "unproven"),
                         (b["sema_proof"], b["mir_certificate"], b["proof"]))
        compared = compare_reports(before, after)
        self.assertEqual(0, compared["unchanged"])
        self.assertEqual(["proof_lost"], [c["classification"] for c in compared["changes"]])
        self.assertEqual(("proven", "unproven"),
                         (compared["changes"][0]["before"]["proof"],
                          compared["changes"][0]["after"]["proof"]))

    def test_report_separates_sema_proof_mir_certificate_and_decision(self):
        # Transitive a.len == b.len and b.len == c.len: sema records the chain, the independent
        # MIR checker does not certify it, so the pilot keeps the runtime bounds check and the
        # report must say so instead of claiming a plain proven check.
        source = _source(
            "fn f(a: Slice[int], b: Slice[int], c: Slice[int]) -> int {",
            "  var s = 0",
            "  if a.len == b.len {",
            "    if b.len == c.len {",
            "      for i in 0..a.len { s += c[i] }",
            "    }",
            "  }",
            "  s",
            "}",
            "fn main() -> int { f([1, 2], [3, 4], [5, 6]) }",
        )
        _typed, text, result, report = _generate(source, profile="release")
        self.assertEqual("mir", result.pilot["f"])
        entry = self._checks(report, "bounds")[0]
        self.assertEqual("proven", entry["sema_proof"])
        self.assertEqual("not_certified", entry["mir_certificate"])
        self.assertEqual("sema_only", entry["proof"])
        self.assertEqual(("kept", "kept_unproven"), (entry["outcome"], entry["reason"]))
        self.assertIn("mir:certificate=not_certified", entry["dependencies"])
        self.assertIn("icmp uge i64", text)  # the runtime check is really present
        _t, _text, _res, debug_report = _generate(source, profile="debug")
        debug_entry = self._checks(debug_report, "bounds")[0]
        self.assertEqual(("proven", "not_certified", "sema_only"),
                         (debug_entry["sema_proof"], debug_entry["mir_certificate"],
                          debug_entry["proof"]))
        self.assertEqual(("kept", "debug_profile"),
                         (debug_entry["outcome"], debug_entry["reason"]))

    def test_cfg_analysis_and_certificates_are_shared_for_unchanged_mir(self):
        from mir import MirProgram, lower_program, verify_program
        from mir import bounds_proof
        source = _source(
            "fn f(v: Slice[int]) -> int {",
            "  var s = 0",
            "  for i in 0..v.len { s += v[i] }",
            "  s",
            "}",
        )
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        bounds_proof.clear_analysis_cache()
        before = bounds_proof.analysis_cache_info()
        program = lower_program(typed, ["f"])  # lowering filter + verifier share one analysis
        after_lower_info = bounds_proof.analysis_cache_info()
        after_lower = after_lower_info["builds"]
        self.assertEqual(1, after_lower - before["builds"])
        self.assertGreaterEqual(after_lower_info["analysis_hits"] - before["analysis_hits"], 1)
        self.assertGreaterEqual(after_lower_info["certificate_hits"] - before["certificate_hits"], 1)
        fn = program.function("f")
        site = fn.check_evidence[0][0]
        facts = dict(fn.check_evidence[0][1])
        before_repeat = bounds_proof.analysis_cache_info()
        for _ in range(5):
            self.assertTrue(bounds_proof.certified_site(fn, site, facts))
        after_repeat = bounds_proof.analysis_cache_info()
        self.assertGreaterEqual(after_repeat["analysis_hits"] - before_repeat["analysis_hits"], 5)
        self.assertGreaterEqual(after_repeat["certificate_hits"] - before_repeat["certificate_hits"], 5)
        verify_program(MirProgram(program.functions, program.structs, program.enums, program.owning))
        self.assertEqual(after_lower, bounds_proof.analysis_cache_info()["builds"])
        # Changing the CFG produces a new analysis; changing only evidence metadata reuses it.
        different = dataclasses.replace(fn, check_evidence=((site, tuple(sorted(facts.items()))),))
        self.assertTrue(bounds_proof.certified_site(different, site, facts))
        self.assertEqual(after_lower, bounds_proof.analysis_cache_info()["builds"])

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

    def test_compare_reports_backend_switch_is_not_certificate_loss(self):
        """Switching MIR codegen <-> AST fallback must not claim MIR certification loss/gain."""
        import copy
        from core.decisions import compare_reports

        slice_loop = _source(
            "fn f(v: Slice[int]) -> int {",
            "  var s = 0",
            "  for i in 0..v.len { s += v[i] }",
            "  s",
            "}",
        )
        for source in (slice_loop, _source(
                "fn f(a: Slice[int], b: Slice[int], c: Slice[int]) -> int {",
                "  var s = 0",
                "  if a.len == b.len {",
                "    if b.len == c.len {",
                "      for i in 0..a.len { s += c[i] }",
                "    }",
                "  }",
                "  s",
                "}",)):
            _t, _text, mir_result, mir_report = _generate(source, mir_pilot=True)
            _t, _text, ast_result, ast_report = _generate(source, mir_pilot=False)
            mir_entry = self._checks(mir_report, "bounds")[0]
            ast_entry = self._checks(ast_report, "bounds")[0]
            self.assertEqual("not_applicable", ast_entry["mir_certificate"])
            self.assertNotEqual("not_applicable", mir_entry["mir_certificate"])
            for before, after, label in ((ast_report, mir_report, "ast->mir"),
                                         (mir_report, ast_report, "mir->ast")):
                compared = compare_reports(before, after)
                self.assertEqual(["backend_changed"],
                                 [c["classification"] for c in compared["changes"]], label)
                self.assertEqual(0, compared["unchanged"], label)
                self.assertNotIn("mir_certification_lost",
                                 [c["classification"] for c in compared["changes"]], label)
                self.assertNotIn("mir_certification_gained",
                                 [c["classification"] for c in compared["changes"]], label)
                change = compared["changes"][0]
                self.assertIn("backend", change["causes"], label)
                self.assertNotIn("evidence", change["causes"], label)
                self.assertIn("not_applicable", change["detail"], label)

        # With BOTH sides on the MIR path, certified -> not_certified is a real certificate loss.
        _t, _text, _r, mir_report = _generate(slice_loop, mir_pilot=True)
        certified = copy.deepcopy(self._checks(mir_report, "bounds")[0])
        self.assertEqual(("certified", "proven"), (certified["mir_certificate"], certified["proof"]))
        lost_entry = dict(certified, mir_certificate="not_certified", proof="sema_only",
                          outcome="kept", reason="kept_unproven")
        report_before = {"checks": [certified]}
        report_after = {"checks": [lost_entry]}
        lost = compare_reports(report_before, report_after)
        self.assertEqual(["mir_certification_lost"],
                         [c["classification"] for c in lost["changes"]])
        self.assertNotIn("evidence", lost["changes"][0]["causes"])
        self.assertNotIn("backend", lost["changes"][0]["causes"])
        gained = compare_reports(report_after, report_before)
        self.assertEqual(["mir_certification_gained"],
                         [c["classification"] for c in gained["changes"]])
        # Both sides AST (not_applicable): dropping the sema proof is proof_lost, never a MIR loss.
        _t, _text, _r, ast_loop = _generate(slice_loop, mir_pilot=False)
        _t, _text, _r, ast_mutated_source = _generate(self.MUTATED_LENGTH, mir_pilot=False)
        ast_kept = self._checks(ast_loop, "bounds")[0]
        ast_lost = self._checks(ast_mutated_source, "bounds")[0]
        self.assertEqual(("not_applicable", "not_applicable"),
                         (ast_kept["mir_certificate"], ast_lost["mir_certificate"]))
        both_ast = compare_reports({"checks": [ast_kept]}, {"checks": [ast_lost]})
        self.assertEqual(["proof_lost"],
                         [c["classification"] for c in both_ast["changes"]])
        self.assertIn("evidence", both_ast["changes"][0]["causes"])

    def test_validate_evidence_skips_cfg_analysis_without_certificates(self):
        """validate_evidence must build CFG analysis only when a proven certificate needs it."""
        import dataclasses
        from mir import MirProgram, lower_program, verify_program
        from mir import bounds_proof

        read_src = "fn read(v: Slice[int], i: usize) -> int { v[i] }\n"
        typed, errors = check(read_src)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["read"])
        fn = program.function("read")
        evidence = {site: dict(pairs) for site, pairs in fn.check_evidence}
        self.assertTrue(evidence)
        self.assertTrue(all(f["status"] == "unproven" for f in evidence.values()))
        bounds_proof.clear_analysis_cache()
        before = bounds_proof.analysis_cache_info()["builds"]
        bounds_proof.validate_evidence(fn, evidence)
        bounds_proof.validate_evidence(fn, {})
        verify_program(MirProgram(program.functions, program.structs, program.enums, program.owning))
        self.assertEqual(before, bounds_proof.analysis_cache_info()["builds"],
                         "unproven evidence must not construct CFG analysis")

        loop_src = _source(
            "fn f(v: Slice[int]) -> int {",
            "  var s = 0",
            "  for i in 0..v.len { s += v[i] }",
            "  s",
            "}",
        )
        ltyped, errors = check(loop_src)
        self.assertEqual([], [d.message for d in errors])
        bounds_proof.clear_analysis_cache()
        lprogram = lower_program(ltyped, ["f"])
        lfn = lprogram.function("f")
        lfacts = dict(lfn.check_evidence[0][1])
        self.assertEqual("proven_sema", lfacts["status"])
        levidence = {site: dict(pairs) for site, pairs in lfn.check_evidence}
        # Lowering already cached the analysis for this exact shape; validating the same MIR reuses it.
        builds = bounds_proof.analysis_cache_info()["builds"]
        bounds_proof.validate_evidence(lfn, levidence)
        self.assertEqual(builds, bounds_proof.analysis_cache_info()["builds"])
        # A brand new shape builds exactly one analysis when a proven certificate needs checking.
        lprogram2 = lower_program(ltyped, ["f"])
        lfn2 = lprogram2.function("f")
        fresh = dataclasses.replace(lfn2, blocks=tuple(lfn2.blocks))
        frevidence = {site: dict(pairs) for site, pairs in fresh.check_evidence}
        bounds_proof.clear_analysis_cache()
        before = bounds_proof.analysis_cache_info()["builds"]
        bounds_proof.validate_evidence(fresh, frevidence)
        self.assertEqual(before + 1, bounds_proof.analysis_cache_info()["builds"])
        bounds_proof.validate_evidence(fresh, frevidence)
        self.assertEqual(before + 1, bounds_proof.analysis_cache_info()["builds"])
        # Changing CFG changes the cache key: old analysis not reused, proof no longer valid.
        changed_blocks = tuple(
            dataclasses.replace(b, instructions=tuple(
                dataclasses.replace(ins, op="==") if getattr(ins, "op", None) == "<" else ins
                for ins in b.instructions))
            if b.label == "for_cond" else b for b in fresh.blocks)
        weakened = dataclasses.replace(fresh, blocks=changed_blocks)
        with self.assertRaises(ValueError):
            bounds_proof.validate_evidence(weakened, frevidence)
        self.assertEqual(before + 2, bounds_proof.analysis_cache_info()["builds"])

    def test_decision_report_fields_and_rule_registry(self):
        """Phase 6: rule/version, assumptions, dependencies, source_span and scope are recorded."""
        from mir import bounds_proof

        self.assertIn("loop_range_bounds", bounds_proof.supported_rules())
        self.assertIn(1, bounds_proof.supported_rules()["loop_range_bounds"])
        _t, _text, _r, mir_report = _generate(self.LOOP)
        require_entry = self._checks(mir_report, "require") if self._checks(mir_report, "require") else None
        # LOOP has no require; generate SOURCE_A with --keep-contracts for require fields.
        _t, _text, _r, req_report = _generate(self.SOURCE_A, keep_contracts=True)
        req = self._checks(req_report, "require")[0]
        self.assertEqual("require_plan", req["rule"])
        self.assertEqual(1, req["rule_version"])
        self.assertEqual("function", req["scope"])
        self.assertIn("rule:require-plan-v1", req["dependencies"])
        self.assertEqual({"function": "positive", "line": req["line"], "text": req["text"]},
                         req["source_span"])
        self.assertTrue(req["assumptions"])
        # Bounds evidence record on an eligible slice loop has loop scope and certificate rule fields.
        slice_loop = _source(
            "fn f(v: Slice[int]) -> int {",
            "  var s = 0",
            "  for i in 0..v.len { s += v[i] }",
            "  s",
            "}",
        )
        _t, _text, _r, loop_report = _generate(slice_loop)
        entry = self._checks(loop_report, "bounds")[0]
        self.assertEqual(("loop_range_bounds", 1, "loop"),
                         (entry["rule"], entry["rule_version"], entry["scope"]))
        self.assertIn("sema_loop_range=0..<len", entry["assumptions"])
        self.assertIn("sema:rule=loop_range_bounds", entry["dependencies"])
        self.assertEqual(entry["id"], entry["obligation_id"])
        self.assertIn("|v1", entry["obligation_id"])
        self.assertTrue(entry["source_span"]["function"])
        # Unknown rule / version / deleted rule are rejected by the verifier.
        from mir import MirProgram, lower_program, verify_program
        styped, errors = check(slice_loop)
        self.assertEqual([], [d.message for d in errors])
        prog = lower_program(styped, ["f"])
        fn = prog.function("f")
        site, pairs = fn.check_evidence[0]
        facts = dict(pairs)
        for label, mutated in (
                ("unknown rule", dict(facts, rule="magic_rule")),
                ("future version", dict(facts, rule_version=2)),
                ("deleted loop_var", {k: v for k, v in facts.items() if k != "loop_var"}),
                ("bool version", dict(facts, rule_version=True))):
            bad = dataclasses.replace(fn, check_evidence=((site, tuple(sorted(mutated.items()))),))
            with self.assertRaises(Exception):
                verify_program(MirProgram((bad,), prog.structs, prog.enums, prog.owning))
        # Writing an alias local twice invalidates length stability.
        body = next(b for b in fn.blocks if b.label == "for_body")
        alias_idx = next(i for i, ins in enumerate(body.instructions)
                         if type(ins).__name__ == "Alias")
        alias_ins = body.instructions[alias_idx]
        blocks = tuple(dataclasses.replace(
            b, instructions=b.instructions[:alias_idx + 1] + (alias_ins,) + b.instructions[alias_idx + 1:])
            if b.label == "for_body" else b for b in fn.blocks)
        alias_bad = dataclasses.replace(fn, blocks=blocks)
        bad_prog = MirProgram((alias_bad,), prog.structs, prog.enums, prog.owning)
        with self.assertRaises(Exception):
            verify_program(bad_prog)

    def test_mir_facts_match_contract_obligation_ids_and_ensure_decisions(self):
        from mir import lower_program
        from mir.facts import contract_obligations, function_facts

        source = _source(
            "fn inc(n: int) -> int",
            "  require n >= 0",
            "  ensure result == old(n) + 1",
            "{ n + 1 }",
            "fn main() -> int { inc(4) }",
        )
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["inc"])
        fn = program.function("inc")
        obligations = contract_obligations(fn)
        self.assertEqual(["require", "ensure"], [o.kind for o in obligations])
        self.assertTrue(obligations[1].obligation_id.startswith("inc|ensure|0|"))
        facts = function_facts(fn)
        self.assertEqual(obligations, facts.contracts)
        self.assertEqual("inc", facts.name)
        self.assertGreaterEqual(facts.blocks, 4)
        from tools.prove import Prover
        prover = Prover(typed)
        self.assertEqual(facts, prover.mir_contract_facts("inc"))
        own, _calls = prover.promises("inc")
        self.assertEqual(obligations[1].obligation_id, own[0].obligation_id)
        self.assertEqual(own[0].obligation_id, prover.promises("inc")[0][0].obligation_id)
        # Call obligations embed the callee's versioned require_id and match MIR call-site facts.
        from core.decisions import require_id, structural_slots
        inc_tf = typed.functions["inc"]
        inc_slot = structural_slots(inc_tf).get(inc_tf.ast.requires[0].node_id)
        callee_req = require_id("inc", 0, inc_tf.requires[0], inc_slot)
        main_prover = Prover(typed)
        main_calls = main_prover.promises("main")[1]
        call_inc = next(p for p in main_calls if p.call_site and p.call_site.callee == "inc")
        self.assertIn(callee_req, call_inc.obligation_id)
        self.assertIs(True, main_prover.mir_call_matches("main", call_inc.call_site))
        main_facts = main_prover.mir_contract_facts("main")
        self.assertIn(("inc", call_inc.call_site.node_id), main_facts.call_sites)
        self.assertEqual(("inc",), main_facts.calls)
        for profile, pilot in (("debug", True), ("debug", False),
                               ("release", True), ("release", False)):
            _t, _text, _result, report = _generate(source, profile=profile, mir_pilot=pilot)
            req = next(c for c in report["checks"]
                       if c["function"] == "inc" and c["kind"] == "require")
            ensure = next(c for c in report["checks"]
                          if c["function"] == "inc" and c["kind"] == "ensure")
            self.assertEqual(obligations[0].obligation_id, req["obligation_id"])
            self.assertEqual(obligations[1].obligation_id, ensure["obligation_id"])
            self.assertEqual("ensure_plan", ensure["rule"])
            self.assertEqual(1, ensure["rule_version"])
            if profile != "debug":
                self.assertIs(True, ensure["evidence"]["plan_proven"])
                self.assertEqual("release", ensure["evidence"]["plan_profile"])
            if profile == "debug":
                self.assertEqual(("kept", "debug_profile"),
                                 (ensure["outcome"], ensure["reason"]))
            else:
                self.assertEqual(("removed", "release_profile_default"),
                                 (ensure["outcome"], ensure["reason"]))
            if pilot:
                self.assertEqual("mir", _result.pilot["inc"])
            else:
                self.assertEqual("pilot disabled", _result.pilot["inc"])
        from core.config import BuildConfig
        from tools.compile import plan_contracts
        cfg = BuildConfig(target="win64" if os.name == "nt" else "linux64",
                          profile="release", keep_contracts=True, checked=True,
                          clang_flags=(), mir_pilot=True)
        plan, _doubts, _calls = plan_contracts(typed, "exe", False, True, cfg)
        reason, evidence = plan.ensure_decision(typed.functions["inc"], 0)
        self.assertEqual("proven_postcondition", reason)
        self.assertIs(True, evidence["proven"])
        self.assertEqual("proven", evidence["proof_reason"])
        self.assertEqual((0, "proven_postcondition"),
                         next((i, r) for i, r, _e in plan.ensure_reasons["inc"]))

    def test_mir_call_site_mismatch_is_not_trusted_for_call_obligation_ids(self):
        import dataclasses
        from tools.prove import Prover
        source = _source(
            "fn inc(n: int) -> int",
            "  require n >= 0",
            "{ n + 1 }",
            "fn main() -> int { inc(4) }",
        )
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        clean = Prover(typed)
        clean_call = next(p for p in clean.promises("main")[1]
                          if p.call_site and p.call_site.callee == "inc")
        self.assertIs(True, clean.mir_call_matches("main", clean_call.call_site))
        tampered = Prover(typed)
        facts = tampered.mir_contract_facts("main")
        tampered._mir_facts["main"] = dataclasses.replace(facts, call_sites=())
        tampered._mir_call_results.clear()
        call = next(p for p in tampered.promises("main")[1]
                    if p.call_site and p.call_site.callee == "inc")
        self.assertIs(False, tampered.mir_call_matches("main", call.call_site))
        self.assertEqual(clean_call.obligation_id, call.obligation_id)

    def test_array_of_metadata_and_evidence_registry_stay_consistent(self):
        import dataclasses
        from core.evidence import EVIDENCE_KINDS, EVIDENCE_RULE_KINDS, RULE_VERSIONS, rule_version_for
        from mir import lower_program, verify_function
        from mir import bounds_proof
        from mir.builtins import validate_builtin
        from mir.bounds_proof import certified_site
        from mir.ir import Builtin
        self.assertEqual(set(EVIDENCE_RULE_KINDS), set(bounds_proof.supported_rules()))
        for rule, kinds in EVIDENCE_RULE_KINDS.items():
            self.assertTrue(set(kinds) <= EVIDENCE_KINDS, rule)
            self.assertIn(RULE_VERSIONS[rule], bounds_proof.supported_rules()[rule], rule)
            self.assertEqual(RULE_VERSIONS[rule], rule_version_for(rule))
        typed, errors = check("fn f() -> int { let a: [int; 2] = [1, 2]\n a[1] }\n")
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["f"])
        fn = program.function("f")
        site, pairs = fn.check_evidence[0]
        facts = dict(pairs)
        self.assertEqual(("const_slice_guard", 1, 2), (facts["rule"], facts["index"], facts["length"]))
        self.assertTrue(certified_site(fn, site, facts))
        self.assertIsNone(validate_builtin("array_of", program.type_table(), False, ("i64", "i64"),
                                           "Array[i64,2]", {"elem": "i64", "len": 2}))
        self.assertIn("metadata length", validate_builtin("array_of", program.type_table(), False, ("i64", "i64"),
                                                          "Array[i64,2]", {"elem": "i64", "len": 3}))
        block = fn.blocks[0]
        arr = next(ins for ins in block.instructions if isinstance(ins, Builtin) and ins.kind == "array_of")
        bad_meta = tuple((k, 3 if k == "len" else v) for k, v in arr.meta)
        instructions = tuple(dataclasses.replace(ins, meta=bad_meta) if ins is arr else ins
                             for ins in block.instructions)
        tampered = dataclasses.replace(fn, blocks=(dataclasses.replace(block, instructions=instructions),))
        self.assertFalse(certified_site(tampered, site, facts))
        self.assertFalse(certified_site(tampered, site, {**facts, "length": 3}))
        with self.assertRaises(Exception) as raised:
            verify_function(tampered, {tampered.name: tampered}, program.type_table())
        self.assertIn("metadata length", str(raised.exception))

    def test_vec_literal_guard_certificate_is_independent_and_rejects_tampering(self):
        from mir import MirProgram, lower_program, verify_program
        from mir import bounds_proof
        from mir.ir import Builtin
        from mir.bounds_proof import certified_site
        source = _source(
            "fn literal() -> int { let v = [1, 2, 3]\n v[1] }",
            "fn pushed() -> int { var v = [1, 2]\n v.push(3)\n v[1] }",
            "fn branched(n: int) -> int { let v = [1, 2, 3]\n if n > 0 { v[1] } else { 0 } }",
        )
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        program = lower_program(typed, ["literal", "pushed", "branched"])
        verify_program(program)
        literal = program.function("literal")
        site, pairs = literal.check_evidence[0]
        facts = dict(pairs)
        self.assertEqual({"status": "proven_sema", "rule": "vec_literal_guard", "rule_version": 1,
                          "index": 1, "length": 3}, facts)
        self.assertTrue(certified_site(literal, site, facts))
        pushed = program.function("pushed")
        psite, ppairs = pushed.check_evidence[0]
        self.assertEqual("vec_literal_guard", dict(ppairs).get("rule"))
        self.assertEqual(3, dict(ppairs).get("length"))
        self.assertTrue(certified_site(pushed, psite, dict(ppairs)))
        branched = program.function("branched")
        bsite, bpairs = branched.check_evidence[0]
        self.assertEqual("unproven", dict(bpairs).get("status"))
        self.assertFalse(certified_site(branched, bsite, {"status": "proven_sema", "rule": "vec_literal_guard",
                                                          "rule_version": 1, "index": 1, "length": 3}))
        # Tampered facts and a changed CFG (one more push before the index) must be rejected.
        for changed in (dict(facts, length=4), dict(facts, index=2), dict(facts, rule_version=2),
                        dict(facts, rule="const_slice_guard")):
            self.assertFalse(certified_site(literal, site, changed), changed)
            with self.assertRaises(ValueError):
                bounds_proof.validate_evidence(literal, {site: changed})
        block = literal.blocks[0]
        site_ins = next(ins for ins in block.instructions if isinstance(ins, Builtin)
                        and ins.kind == "__getitem")
        site_pos = next(i for i, ins in enumerate(block.instructions) if ins is site_ins)
        const_value = next(ins.dest for ins in block.instructions
                           if type(ins).__name__ == "Const" and type(ins.value) is int)
        extra_push = Builtin(None, "vec_push", (site_ins.args[0], const_value), None, True, (), ())
        changed_ins = block.instructions[:site_pos] + (extra_push,) + block.instructions[site_pos:]
        changed_block = dataclasses.replace(block, instructions=changed_ins)
        changed_fn = dataclasses.replace(literal, blocks=(changed_block,))
        self.assertFalse(certified_site(changed_fn, site, facts))

    def test_decision_status_covers_kept_removed_hoisted_conditional_and_disabled(self):
        from core.decisions import DECISION_STATUSES, decision_status
        self.assertEqual({"kept", "removed", "hoisted", "conditional_fast_path", "disabled_by_configuration"},
                         set(DECISION_STATUSES))
        # require: debug keeps; release default omits by configuration; keep-contracts records proof.
        for profile, keep, source, expected in (
                ("debug", False, self.SOURCE_A, {"kept"}),
                ("release", False, self.SOURCE_A, {"disabled_by_configuration"}),
                ("release", True, self.SOURCE_A, {"removed"}),
                ("release", True, self.SOURCE_B, {"kept"})):
            _t, _text, _r, report = _generate(source, profile=profile, keep_contracts=keep)
            reqs = self._checks(report, "require")
            self.assertTrue(reqs, (profile, keep))
            self.assertEqual(expected, {c["status"] for c in reqs}, (profile, keep, source))
        # ensure: debug kept; release default disabled by configuration; proven with contracts removed.
        ensure_src = _source("fn inc(n: int) -> int", "  ensure result > n", "{ n + 1 }",
                             "fn main() -> int { inc(4) }")
        for profile, keep, expected in (("debug", False, "kept"), ("release", False, "disabled_by_configuration"),
                                        ("release", True, "removed")):
            _t, _text, _r, report = _generate(ensure_src, profile=profile, keep_contracts=keep)
            entry = self._checks(report, "ensure")[0]
            self.assertEqual(expected, entry["status"], (profile, keep, entry))
        # bounds: debug kept, proven loop removed, fast-path conditional, builtin guard kept.
        _t, _text, _r, report = _generate(self.LOOP)
        self.assertEqual("removed", self._checks(report, "bounds")[0]["status"])
        _t, _text, _r, report = _generate(self.LOOP, profile="debug")
        self.assertEqual("kept", self._checks(report, "bounds")[0]["status"])
        _t, _text, _r, report = _generate(self.FAST_LOOP)
        self.assertEqual("conditional_fast_path", self._checks(report, "bounds")[0]["status"])
        self.assertEqual("hoisted", decision_status({"outcome": "removed", "reason": "loop_hoist_precheck"}))
        self.assertEqual("removed", decision_status({"outcome": "removed", "reason": "sema_bounds_proven"}))
        self.assertEqual("kept", decision_status({"outcome": "kept", "reason": "kept_builtin_guard"}))

    def test_builtin_bounds_guards_are_recorded_in_both_backends(self):
        source = _source(
            "fn views(v: Slice[int]) -> int {",
            "  let s = v[1..v.len]",
            "  let t = v[0..1]",
            "  s[0] + t[0]",
            "}",
            "fn mutate(v: Slice[int]) -> int {",
            "  var a: [int; 4] = [1, 2, 3, 4]",
            "  var w = a.as_mut_slice()",
            "  w.swap(0, 3)",
            "  let x = v[0..v.len]",
            "  w.copy_from_slice(x)",
            "  a[0]",
            "}",
            "fn vecswap() -> int {",
            "  var v = [3, 1, 2]",
            "  v.swap(0, 1)",
            "  v[0]",
            "}",
            "fn main() -> int { views([5, 6, 7]) + mutate([1, 2, 3, 4]) + vecswap() }",
        )
        expected = {"slice_view", "slice_swap", "slice_copy_from_slice", "vec_swap"}
        for profile in ("release", "debug"):
            _ta, _ta_text, _ra, ast_report = _generate(source, profile=profile, mir_pilot=False)
            _tp, _tp_text, pilot_result, pilot_report = _generate(source, profile=profile, mir_pilot=True)
            reason = "debug_profile" if profile == "debug" else "kept_builtin_guard"
            def guard_key(check):
                return (check["id"], check["function"], check["kind"], check["line"], check["text"],
                        check["sema_proof"], check["outcome"], check["reason"], check["proof"],
                        check["evidence"].get("guard_kind"), check["evidence"].get("profile"))
            ast_guards = [c for c in ast_report["checks"] if c["kind"] == "bounds"
                          and c["evidence"].get("guard_kind")]
            pilot_guards = [c for c in pilot_report["checks"] if c["kind"] == "bounds"
                            and c["evidence"].get("guard_kind")]
            self.assertTrue(expected <= {c["evidence"]["guard_kind"] for c in ast_guards}, profile)
            self.assertEqual({guard_key(c) for c in ast_guards}, {guard_key(c) for c in pilot_guards}, profile)
            for check in pilot_guards:
                self.assertEqual(("kept", reason), (check["outcome"], check["reason"]), (profile, check))
                self.assertEqual(("unproven", "unproven"), (check["sema_proof"], check["proof"]), (profile, check))
                if check["function"] in ("views", "mutate"):
                    self.assertEqual("not_certified", check["mir_certificate"], (profile, check))
                    self.assertIn("mir:certificate=not_certified", check["dependencies"])
                else:
                    self.assertEqual("not_applicable", check["mir_certificate"], (profile, check))
            for check in ast_guards:
                self.assertEqual("not_applicable", check["mir_certificate"], (profile, check))
            self.assertEqual("mir", pilot_result.pilot["views"], profile)
            self.assertEqual("mir", pilot_result.pilot["mutate"], profile)
            self.assertEqual("mir", pilot_result.pilot["vecswap"], profile)

    def test_versioned_rules_for_arith_null_and_slice_guards(self):
        import dataclasses
        from mir import MirProgram, MirVerifyError, lower_program, verify_program
        from mir import bounds_proof
        from mir.bounds_proof import certified_site

        from core.evidence import EVIDENCE_KINDS, EVIDENCE_RULE_KINDS, Evidence
        self.assertTrue({"require", "ensure", "bounds", "overflow", "shift", "div",
                         "null_guard", "slice_guard"} <= EVIDENCE_KINDS)
        self.assertTrue(set(EVIDENCE_RULE_KINDS) <= set(bounds_proof.supported_rules()))
        record = Evidence(kind="overflow", status="proven_sema", rule="const_arith_safe",
                          rule_version=1, assumptions=("op=+",), scope="loop")
        report = record.to_report()
        self.assertEqual(("proven_sema", "const_arith_safe", 1, "loop"),
                         (report["status"], report["rule"], report["rule_version"], report["scope"]))
        self.assertTrue({"loop_range_bounds", "const_arith_safe", "fnref_nonnull",
                         "const_slice_guard"} <= set(bounds_proof.supported_rules()))

        def lowered(src, entries):
            typed, errors = check(src)
            self.assertEqual([], [d.message for d in errors])
            program = lower_program(typed, entries)
            return program, program.function(entries[0])

        def rule_facts(fn, rule):
            return next((site, dict(pairs)) for site, pairs in fn.check_evidence
                        if dict(pairs).get("rule") == rule)

        # Arithmetic guards: overflow, div, shift from constant operands.
        prog, fn = lowered("fn f() -> i8 { 100 + 20 }\n", ["f"])
        site, facts = rule_facts(fn, "const_arith_safe")
        self.assertEqual(("overflow", "+", "i8"),
                         (facts["guard"], facts["op"], facts["typ"]))
        self.assertTrue(certified_site(fn, site, facts))
        # Tampered guard/op/typ/version metadata is rejected.
        for mut in ({"guard": "div"}, {"op": "-"}, {"typ": "i16"}, {"rule_version": 2}):
            self.assertFalse(certified_site(fn, site, {**facts, **mut}), mut)
        # CFG tamper: 100 + 40 overflows i8 even though both literals fit.
        blocks = tuple(dataclasses.replace(
            b, instructions=tuple(dataclasses.replace(ins, value=40)
                                  if type(ins).__name__ == "Const" and ins.value == 20 else ins
                                  for ins in b.instructions))
            for b in fn.blocks)
        bad = dataclasses.replace(fn, blocks=blocks)
        self.assertFalse(certified_site(bad, site, facts))
        with self.assertRaises(MirVerifyError):
            verify_program(MirProgram((bad,), prog.structs, prog.enums, prog.owning))

        prog, fn = lowered("fn f(x: int) -> int { x / 2 }\n", ["f"])
        site, facts = rule_facts(fn, "const_arith_safe")
        self.assertEqual(("div", "/"), (facts["guard"], facts["op"]))
        self.assertTrue(certified_site(fn, site, facts))
        prog, fn = lowered("fn f(x: usize) -> usize { x << 3 }\n", ["f"])
        site, facts = rule_facts(fn, "const_arith_safe")
        self.assertEqual(("shift", "<<"), (facts["guard"], facts["op"]))
        self.assertTrue(certified_site(fn, site, facts))

        # Null guard: indirect call through a local known to be a non-null FnRef.
        fp_src = ("fn half(x: int) -> int { x }\n"
                  "fn f(x: int) -> int { let g = half\n  g(x) }\n")
        prog, fn = lowered(fp_src, ["f"])
        site, facts = rule_facts(fn, "fnref_nonnull")
        self.assertEqual("half", facts["callee"])
        self.assertTrue(certified_site(fn, site, facts))
        self.assertFalse(certified_site(fn, site, {**facts, "callee": "f"}))
        self.assertFalse(certified_site(fn, site, {**facts, "rule_version": 2}))
        # Changing the FnRef callee in the CFG invalidates the certificate.
        blocks = tuple(dataclasses.replace(
            b, instructions=tuple(dataclasses.replace(ins, callee="f")
                                  if type(ins).__name__ == "FnRef" else ins
                                  for ins in b.instructions))
            for b in fn.blocks)
        bad = dataclasses.replace(fn, blocks=blocks)
        self.assertFalse(certified_site(bad, site, facts))

        # Slice guard: constant array index proven inside a constant-length array.
        sl_src = "fn f() -> int { let a: [int; 3] = [1, 2, 3]\n  a[0] }\n"
        prog, fn = lowered(sl_src, ["f"])
        site, facts = rule_facts(fn, "const_slice_guard")
        self.assertEqual((0, 3), (facts["index"], facts["length"]))
        self.assertTrue(certified_site(fn, site, facts))
        self.assertFalse(certified_site(fn, site, {**facts, "index": 1}))
        self.assertFalse(certified_site(fn, site, {**facts, "length": 4}))
        blocks = tuple(dataclasses.replace(
            b, instructions=tuple(dataclasses.replace(ins, value=5)
                                  if type(ins).__name__ == "Const" and ins.typ == "usize"
                                  and ins.value == 0 else ins
                                  for ins in b.instructions))
            for b in fn.blocks)
        bad = dataclasses.replace(fn, blocks=blocks)
        self.assertFalse(certified_site(bad, site, facts))
        with self.assertRaises(MirVerifyError):
            verify_program(MirProgram((bad,), prog.structs, prog.enums, prog.owning))

    def test_bounds_proof_respects_parameter_values_and_definition_order(self):
        from mir import MirProgram, MirVerifyError, lower_program, verify_program
        from mir.bounds_proof import certified_site, validate_evidence
        from mir.ir import Binary, Builtin
        source = _source(
            "fn reassigned(mut i: usize) -> int {",
            "  let a: [int; 2] = [8, 9]",
            "  let r = a[i]",
            "  i = 0",
            "  r",
            "}",
            "fn conditional(mut i: usize, c: bool) -> int {",
            "  let a: [int; 2] = [8, 9]",
            "  if c { i = 0 }",
            "  a[i]",
            "}",
            "fn later_sequence(mut a: [int; 2]) -> int {",
            "  let r = a[0]",
            "  a = [1, 2]",
            "  r",
            "}",
            "fn arith(mut x: i32) -> i32 {",
            "  let y = x + 1",
            "  x = 0",
            "  y",
            "}",
            "fn divi(mut x: i32) -> i32 {",
            "  let y = 100 / x",
            "  x = 2",
            "  y",
            "}",
            "fn good(mut i: usize) -> int {",
            "  i = 0",
            "  let a: [int; 2] = [8, 9]",
            "  a[i]",
            "}",
            "fn div_good(mut x: i32) -> i32 {",
            "  x = 2",
            "  100 / x",
            "}",
        )
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        names = ["reassigned", "conditional", "later_sequence", "arith", "divi", "good", "div_good"]
        program = lower_program(typed, names)
        bad_arith = {
            "arith": {"guard": "overflow", "op": "+", "typ": "i32"},
            "divi": {"guard": "div", "op": "/", "typ": "i32"},
        }
        for name in ("reassigned", "conditional", "later_sequence", "arith", "divi"):
            fn = program.function(name)
            self.assertFalse(any(dict(pairs).get("status") == "proven_sema" for _site, pairs in fn.check_evidence), name)
            if name in bad_arith:
                instruction = next(ins for block in fn.blocks for ins in block.instructions
                                   if isinstance(ins, Binary) and ins.site is not None)
                site = instruction.site
                facts = {"status": "proven_sema", "rule": "const_arith_safe", "rule_version": 1, **bad_arith[name]}
            else:
                instruction = next(ins for block in fn.blocks for ins in block.instructions
                                   if isinstance(ins, Builtin) and dict(ins.meta).get("check_site") is not None)
                site = dict(instruction.meta)["check_site"]
                facts = {"status": "proven_sema", "rule": "const_slice_guard", "rule_version": 1, "index": 0, "length": 2}
            self.assertFalse(certified_site(fn, site, facts), name)
            with self.assertRaises(ValueError):
                validate_evidence(fn, {site: facts})
            tampered = dataclasses.replace(fn, check_evidence=((site, tuple(sorted(facts.items()))),))
            with self.assertRaises(MirVerifyError):
                verify_program(MirProgram((tampered,), program.structs, program.enums, program.owning))
        for name, rule in (("good", "const_slice_guard"), ("div_good", "const_arith_safe")):
            fn = program.function(name)
            site, pairs = fn.check_evidence[0]
            facts = dict(pairs)
            self.assertEqual((facts["status"], facts["rule"]), ("proven_sema", rule), name)
            self.assertTrue(certified_site(fn, site, facts), name)
        verify_program(program)

    def test_contract_facts_share_one_mir_lowering_session(self):
        from mir import lower as lower_mod
        from tools.prove import Prover
        count = 7
        source = _source("fn f0() -> int { 1 }", *(f"fn f{i}() -> int {{ f{i - 1}() + 1 }}" for i in range(1, count)))
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        built = []
        original = lower_mod._Builder.__init__

        def counting(builder, *args, **kwargs):
            built.append(args[1] if len(args) > 1 else kwargs.get("name"))
            original(builder, *args, **kwargs)

        lower_mod._Builder.__init__ = counting
        try:
            prover = Prover(typed)
            for i in range(count):
                self.assertIsNotNone(prover.mir_contract_facts(f"f{i}"), i)
        finally:
            lower_mod._Builder.__init__ = original
        self.assertEqual(sorted(built), sorted(f"f{i}" for i in range(count)))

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
