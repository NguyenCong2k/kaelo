"""Đợt 2 diagnostics: error-stop analysis stays separate from ensure proofs."""
from __future__ import annotations

import json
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


def _typed(source: str):
    typed, errors = check(source)
    assert not errors, [d.message for d in errors]
    return typed


def _analysis(source: str, *names: str) -> dict[str, dict]:
    from tools.safety import analyze_program
    typed = _typed(source)
    return {entry["function"]: entry for entry in analyze_program(typed, list(names))}


def _error(entry: dict, kind: str) -> dict:
    found = [error for error in entry["errors"] if error["kind"] == kind]
    assert found, entry
    return found[0]


class ErrorStops(unittest.TestCase):
    def test_panic_at_zero_is_a_counterexample_independent_of_ensure(self):
        from tools.prove import Prover
        source = _source(
            "fn f(x: int) -> int",
            "  ensure result == x",
            "{",
            '  if x == 0 { panic("zero") } else { x }',
            "}",
        )
        typed = _typed(source)
        proves = Prover(typed).promises("f")[0]
        self.assertTrue(proves and proves[0].proven, "the ensure still holds on normal returns")
        entry = _analysis(source, "f")["f"]
        self.assertEqual("counterexample", entry["status"])
        self.assertEqual([], entry["unknown"])
        error = _error(entry, "panic")
        self.assertEqual({"x": 0}, error["witness"])
        self.assertIn("x=0", error["args_text"])
        self.assertIn("panic", error["runtime"])

    def test_overflow_at_the_largest_int_is_a_counterexample(self):
        from tools.prove import Prover
        source = _source(
            "fn inc(x: int) -> int",
            "  ensure result > x",
            "{ x + 1 }",
        )
        typed = _typed(source)
        proves = Prover(typed).promises("inc")[0]
        self.assertTrue(proves and proves[0].proven, "the ensure is proven for normal returns")
        entry = _analysis(source, "inc")["inc"]
        self.assertEqual("counterexample", entry["status"])
        error = _error(entry, "overflow")
        self.assertEqual({"x": (1 << 63) - 1}, error["witness"])
        self.assertEqual("x=9223372036854775807", error["args_text"])
        self.assertIn("does not fit", error["runtime"])

    def test_strong_requires_rule_out_error_stops(self):
        source = _source(
            "fn inc(x: int) -> int",
            "  require x < 9223372036854775807",
            "{ x + 1 }",
            "fn quiet(x: int) -> int",
            "  require x > 0",
            '{ if x == 0 { panic("zero") } else { x } }',
            "fn div(a: int, b: int) -> int",
            "  require b != 0",
            "  require not (a == -9223372036854775807 - 1 and b == -1)",
            "{ a / b }",
            "fn sh(n: int) -> int",
            "  require n >= 0",
            "  require n < 64",
            "{ 1 << n }",
            "fn take(x: usize) -> int { x as int }",
            "fn cast(n: int) -> int",
            "  require n >= 0",
            "{",
            "  let x: usize = n",
            "  x as int",
            "}",
            "fn at(v: [int], i: int) -> int",
            "  require i >= 0",
            "  require i < v.len",
            "{ v[i] }",
        )
        results = _analysis(source, "inc", "quiet", "div", "sh", "take", "cast", "at")
        for name, entry in results.items():
            self.assertEqual("safe", entry["status"], (name, entry))
            self.assertEqual([], entry["errors"], name)
            self.assertEqual([], entry["unknown"], name)

    def test_each_error_kind_finds_a_concrete_counterexample(self):
        source = _source(
            "fn div(x: int) -> int { 10 / x }",
            "fn sh(n: int) -> int { 1 << n }",
            "fn cast(n: int) -> int {",
            "  let x: usize = n",
            "  x as int",
            "}",
            "fn at(v: [int], i: int) -> int { v[i] }",
            "fn wr(mut v: [int], i: int) -> int {",
            "  v[i] = 5",
            "  v[i]",
            "}",
        )
        results = _analysis(source, "div", "sh", "cast", "at", "wr")
        self.assertEqual("counterexample", results["div"]["status"])
        self.assertEqual({"x": 0}, _error(results["div"], "division_by_zero")["witness"])
        self.assertEqual("counterexample", results["sh"]["status"])
        _error(results["sh"], "shift")
        self.assertEqual("counterexample", results["cast"]["status"])
        self.assertEqual({"n": -1}, _error(results["cast"], "cast")["witness"])
        self.assertEqual("counterexample", results["at"]["status"])
        _error(results["at"], "bounds")
        self.assertEqual("counterexample", results["wr"]["status"])
        _error(results["wr"], "bounds")

    def test_unknown_cases_stay_unknown_instead_of_safe(self):
        source = _source(
            "fn deferred(x: int) -> int {",
            "  defer { let _ = x }",
            "  x",
            "}",
            "fn printed(x: int) -> int {",
            "  print(x)",
            "  x",
            "}",
            "@gpu fn on_gpu(x: int) -> int { x + 1 }",
            'extern "C" { fn abs(x: int) -> int }',
            "fn foreign(x: int) -> int uses ffi { abs(x) }",
        )
        results = _analysis(source, "deferred", "printed", "on_gpu", "foreign")
        self.assertEqual("unknown", results["deferred"]["status"])
        self.assertIn("DeferStmt", results["deferred"]["unknown"][0]["detail"])
        self.assertEqual("unknown", results["printed"]["status"])
        self.assertTrue(any("builtin" in item["kind"] for item in results["printed"]["unknown"]))
        self.assertEqual("unknown", results["on_gpu"]["status"])
        self.assertTrue(any("GPU" in item["detail"] for item in results["on_gpu"]["unknown"]))
        self.assertEqual("unknown", results["foreign"]["status"])
        self.assertTrue(any("extern" in item["detail"] for item in results["foreign"]["unknown"]))

    def test_cli_safety_json_and_human_output(self):
        source = _source(
            "fn inc(x: int) -> int",
            "  ensure result > x",
            "{ x + 1 }",
            "fn quiet(x: int) -> int",
            "  require x < 9223372036854775807",
            "{ x + 1 }",
        )
        with tempfile.TemporaryDirectory(prefix="kaelo-safety-") as tmp:
            path = Path(tmp) / "stops.klo"
            path.write_text(source, encoding="utf-8", newline="\n")
            done = subprocess.run([*CLI, "safety", str(path), "--json"],
                                  capture_output=True, text=True, encoding="utf-8", cwd=str(ROOT), timeout=120)
            self.assertEqual(0, done.returncode, done.stderr[-2000:])
            data = json.loads(done.stdout)
            self.assertEqual("error_stops_v1", data["analysis"])
            self.assertTrue(data["ok"])
            by_name = {entry["function"]: entry for entry in data["functions"]}
            self.assertEqual("counterexample", by_name["inc"]["status"])
            self.assertEqual("safe", by_name["quiet"]["status"])
            human = subprocess.run([*CLI, "safety", str(path)],
                                   capture_output=True, text=True, encoding="utf-8", cwd=str(ROOT), timeout=120)
            self.assertEqual(0, human.returncode, human.stderr[-2000:])
            self.assertIn("may stop (overflow)", human.stdout)
            self.assertIn("no error stops found", human.stdout)


if __name__ == "__main__":
    unittest.main()
