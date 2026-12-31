"""Proof obligations have stable identities; replace-fn validates the same scope as check (STAGE 0 regressions)."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLI = [sys.executable, "-B", str(ROOT / "kaelo.py")]


def run(args, text=""):
    done = subprocess.run([*CLI, *map(str, args)], input=text, capture_output=True, text=True, encoding="utf-8", errors="replace",
                          cwd=str(ROOT), timeout=60)
    return done.returncode, done.stdout, done.stderr


def json_run(args, text=""):
    rc, out, err = run(args, text)
    return rc, json.loads(out) if out.strip().startswith("{") else {"_raw": out, "_err": err}


def mcp_replace(path, name, code, strict=False):
    packet = {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
              "params": {"name": "replace_fn", "arguments": {"file": str(path), "name": name, "code": code, "strict": strict}}}
    rc, out, err = run(["mcp"], json.dumps(packet) + "\n")
    response = json.loads(out.strip().splitlines()[-1])
    assert rc == 0 and "result" in response, (rc, out, err)
    return not response["result"].get("isError", False)


class Obligations(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name)

    def write(self, name, text):
        path = self.dir / name
        path.write_text(text, encoding="utf-8", newline="\n")
        return path

    def check(self, path):
        rc, data = json_run(["check", str(path), "--json"])
        return rc, data

    def replace(self, path, name, code, *flags):
        cand = self.write("candidate.txt", code)
        return json_run(["replace-fn", str(path), name, "--json", *flags, "--with", str(cand)])

    def test_clause_slots_are_memoized_once_per_function_analysis(self):
        import dataclasses
        from cases import check as check_source
        from core.tree import replace
        from tools import obligations
        from tools.prove import Prover
        count = 160
        source = ("fn need(n: int) -> int require n > 0 { n }\n"
                  "fn work() -> int {\n" + "need(1)\n" * count + "1\n}\n")
        typed, errors = check_source(source)
        self.assertEqual([], [d.message for d in errors])
        original = obligations.clause_slots
        scans = 0

        def counting(tf):
            nonlocal scans
            scans += 1
            return original(tf)

        obligations.clause_slots = counting
        try:
            first = Prover(typed).promises("work")[1]
            second = Prover(typed).promises("work")[1]
        finally:
            obligations.clause_slots = original
        self.assertEqual(2, scans, "one AST slot scan per fresh analysis, not per call site")
        self.assertEqual(count, len(first))
        self.assertEqual([p.obligation_id for p in first], [p.obligation_id for p in second])
        self.assertEqual(count, len({p.obligation_id for p in first}))
        cache = obligations.ClauseSlots()
        tf = typed.functions["work"]
        first_map = cache.slots(tf)
        replaced = dataclasses.replace(tf, ast=replace(tf.ast, body=()))
        fresh = cache.slots(replaced)
        self.assertIsNot(first_map, fresh)
        self.assertEqual(obligations.clause_slots(replaced), fresh)
        self.assertEqual(original(tf), first_map)

    def test_obligation_ids_distinguish_sites_and_ignore_whitespace(self):
        src = ("fn need(n: int) -> int\n  require n > 0\n{ n }\n"
               "fn work(n: int) -> int {\n  let a = need(1)\n  let b = need(2)\n  a + b + need(n)\n}\n")
        path = self.write("work.klo", src)
        rc, data = self.check(path)
        self.assertEqual(rc, 0)
        work = next(f for f in data["functions"] if f["name"] == "work")
        calls = work["calls"]
        self.assertEqual(len(calls), 3)
        ids = [c["obligation_id"] for c in calls]
        self.assertEqual(len(set(ids)), 3)
        self.assertEqual(len({c["obligation_group"] for c in calls}), 1)
        self.assertTrue(all(c["obligation_slot"] for c in calls))
        # Same program with extra blank lines, comments and different formatting: same identities.
        moved = src.replace("  let a = need(1)", "\n  // shifted line\n  let a = need(1)").replace("need(2)", "need( 2 )")
        path2 = self.write("moved.klo", moved)
        rc, data2 = self.check(path2)
        work2 = next(f for f in data2["functions"] if f["name"] == "work")
        self.assertEqual(sorted(c["obligation_id"] for c in calls), sorted(c["obligation_id"] for c in work2["calls"]))
        # Ensure obligations also have stable ids.
        self.assertTrue(work.get("ensure") is not None)

    def test_replace_fn_refuses_imported_require_by_default_and_strict(self):
        self.write("inner.klo", "pub fn need(n: int) -> int\n  require n > 0\n{ n }\n")
        app = self.write("app.klo", 'import "inner.klo"\nfn main() { print(inner.need(1)) }\n')
        before = app.read_bytes()
        bad = "fn main() { print(inner.need(0)) }\n"
        for flags in ((), ("--strict",)):
            rc, data = self.replace(app, "main", bad, *flags)
            self.assertEqual(rc, 1, data)
            self.assertFalse(data.get("ok", True), data)
            self.assertIn("need", json.dumps(data))
            self.assertIn("require n > 0", json.dumps(data))
            self.assertEqual(app.read_bytes(), before)
        self.assertFalse(mcp_replace(app, "main", bad))
        self.assertEqual(app.read_bytes(), before)
        # The original still checks cleanly.
        self.assertEqual(self.check(app)[0], 0)

    def test_replace_fn_refuses_import_through_helper_and_method(self):
        self.write("lib.klo", "pub struct Box2 { v: int\n  pub fn need(x: int) -> int require x > 0 { x } }\n"
                              "pub fn helper(n: int) -> int { need(n) }\nfn need(n: int) -> int require n > 0 { n }\n")
        app = self.write("app.klo", 'import "lib.klo" as lib\nfn main() { print(lib.helper(1), lib.Box2.need(2)) }\n')
        before = app.read_bytes()
        rc, data = self.replace(app, "main", "fn main() { print(lib.helper(0), lib.Box2.need(2)) }\n")
        self.assertEqual(rc, 1, data)
        self.assertEqual(app.read_bytes(), before)

    def test_replace_fn_strict_duplicate_swap_move_and_valid(self):
        base = ("fn need(n: int) -> int\n  require n > 0\n{ n }\n\n"
                "fn work(n: int) -> int {\n  let x = need(1)\n  x + need(2)\n}\n")
        path = self.write("work.klo", base)
        before = path.read_bytes()
        # Losing a proof at the second call site (identical contract text): must refuse.
        rc, data = self.replace(path, "work", "fn work(n: int) -> int {\n  let x = need(1)\n  x + need(n)\n}\n", "--strict")
        self.assertEqual(rc, 1, data)
        self.assertIn("lost proof", json.dumps(data))
        self.assertEqual(path.read_bytes(), before)
        # Swapping which call site is proven and which is not: total count is unchanged, still a lost proof.
        swap = "fn work(n: int) -> int {\n  let x = need(n)\n  x + need(2)\n}\n"
        rc, data = self.replace(path, "work", swap, "--strict")
        self.assertEqual(rc, 1, data)
        self.assertIn("lost proof", json.dumps(data))
        self.assertEqual(path.read_bytes(), before)
        # A legitimate change of an argument that stays proven must be accepted, even with whitespace/line moves.
        good = "fn work(n: int) -> int {\n\n  let x = need( 1 )\n  // comment\n  x + need(3)\n}\n"
        rc, data = self.replace(path, "work", good, "--strict")
        self.assertEqual(rc, 0, data)
        self.assertIn("need(3)", path.read_text(encoding="utf-8"))
        # Reformatting only must not report a lost proof.
        same_again = "fn work(n: int) -> int {\n  let x = need(1)\n  x + need(3)\n}\n"
        rc, data = self.replace(path, "work", same_again, "--strict")
        self.assertEqual(rc, 0, data)

    def test_replace_fn_strict_on_broken_old_file_still_tries_candidate(self):
        path = self.write("broken.klo", 'fn f() -> int { "bad" }\nfn main() { print(f()) }\n')
        rc, data = self.replace(path, "f", "fn f() -> int { 1 }\n", "--strict")
        self.assertEqual(rc, 0, data)
        self.assertTrue(data.get("ok"), data)
        self.assertIn("fn f() -> int { 1 }", path.read_text(encoding="utf-8"))
        rc, checked = self.check(path)
        self.assertEqual(rc, 0, checked)

    def test_replace_fn_strict_holes_policy(self):
        path = self.write("pure.klo", "fn pure(n: int) -> int { n }\n")
        before = path.read_bytes()
        draft = "fn pure(n: int) -> int { ??? }\n"
        rc, data = self.replace(path, "pure", draft, "--strict")
        self.assertEqual(rc, 1, data)
        self.assertIn("holes", json.dumps(data))
        self.assertEqual(path.read_bytes(), before)
        # Draft workflow without --strict remains available.
        rc, data = self.replace(path, "pure", draft)
        self.assertEqual(rc, 0, data)
        rc, report = self.check(path)
        self.assertEqual((rc, report["ok"], report["broken"], len(report["holes"])), (1, False, False, 1))

    def test_strict_prepending_ensure_does_not_change_old_ensure_identity(self):
        path = self.write("ens.klo", "fn f() -> int\n  ensure result == 1\n{ 1 }\n")
        candidate = "fn f() -> int\n  ensure result >= 0\n  ensure result == 1\n{ 1 }\n"
        rc, data = self.replace(path, "f", candidate, "--strict", "--allow-contract-change")
        self.assertEqual(rc, 0, data)
        self.assertTrue(data.get("ok"), data)
        rc, checked = self.check(path)
        self.assertEqual(rc, 0, checked)

    def test_replace_fn_strict_accepts_deleting_a_call_but_not_moving_proof_to_unproven_slot(self):
        base = ("fn need(n: int) -> int\n  require n > 0\n{ n }\n\n"
                "fn work(n: int) -> int {\n  let x = need(1)\n  x + 2\n}\n")
        path = self.write("work.klo", base)
        rc, data = self.replace(path, "work", "fn work(n: int) -> int {\n  let x = 1\n  x + 2\n}\n", "--strict")
        self.assertEqual(rc, 0, data)
        path.write_text(base, encoding="utf-8", newline="\n")
        # Move the proven call into a new unproven call site (another `need` with a different argument): the old
        # proof is gone and the only unmatched new obligation is unproven -> conservative refusal.
        moved = "fn work(n: int) -> int {\n  let x = 1\n  x + need(n)\n}\n"
        rc, data = self.replace(path, "work", moved, "--strict")
        self.assertEqual(rc, 1, data)
        # Adding a new unproven call elsewhere while the old proof remains is not a lost proof.
        added = "fn work(n: int) -> int {\n  let x = need(1)\n  x + 2 + need(n)\n}\n"
        rc, data = self.replace(path, "work", added, "--strict")
        # old proof at its slot is still proven; the new unproven call site is new, not a regression.
        self.assertEqual(rc, 0, data)


if __name__ == "__main__":
    unittest.main()
