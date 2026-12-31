"""Parity tests for the 33 library operations sema exposes (F-006).

Every operation in sema.names.library.APIS is reached from source, checked for its operation kind, and the
controlled runtime program exercises all non-exit operations in both the interpreter and a native release build.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from cases import check
from sema.names.library import APIS

ROOT = Path(__file__).resolve().parents[1]
ALL_OPS = {entry[3] for entry in APIS.values()}

# Source-visible calls that reach each APIS operation (including std/ helper wrappers).
PROBES = {
    "env_args": 'fn t() -> int { env.args().len as int }',
    "env_var": 'fn t() -> bool { env.var("NO").is_none() }',
    "println_str": 'fn t() -> int { println("x")\n 0 }',
    "print_str": 'fn t() -> int { write("x")\n 0 }',
    "eprintln": 'fn t() -> int { eprintln("x")\n 0 }',
    "read_line": 'fn t() -> bool { io.read_line().is_none() }',
    "fs_read": 'fn t() -> bool {\n let r: str or str = fs.read_file("x")\n r.is_err()\n}',
    "fs_write": 'fn t() -> bool {\n let r: i32 or str = fs.write_file("x","y")\n r.is_err()\n}',
    "fs_append": 'fn t() -> bool {\n let r: i32 or str = fs.append_file("x","y")\n r.is_err()\n}',
    "fs_list": 'fn t() -> bool {\n let r: [str] or str = fs.list("x")\n r.is_err()\n}',
    "fs_make_folder": 'fn t() -> bool {\n let r: i32 or str = fs.make_folder("x")\n r.is_err()\n}',
    "fs_remove": 'fn t() -> bool {\n let r: i32 or str = fs.remove("x")\n r.is_err()\n}',
    "fs_move": 'fn t() -> bool {\n let r: i32 or str = fs.move("x","y")\n r.is_err()\n}',
    "fs_copy": 'fn t() -> bool {\n let r: i32 or str = fs.copy("x","y")\n r.is_err()\n}',
    "fs_size": 'fn t() -> bool {\n let r: int or str = fs.size("x")\n r.is_err()\n}',
    "fs_modified": 'fn t() -> bool {\n let r: DateTime or str = fs.modified("x")\n r.is_err()\n}',
    "fs_is_link": 'fn t() -> int { let r = fs.walk("x")\n 0 }',
    "fs_temp_folder": 'fn t() -> bool {\n let r: str or str = fs.temp_folder("x")\n r.is_err()\n}',
    "fs_is_folder": 'fn t() -> int { fs.is_folder("x") as int }',
    "read_bytes": 'fn t() -> bool {\n let r: [u8] or str = fs.read_bytes("x")\n r.is_err()\n}',
    "write_bytes": 'fn t() -> bool {\n let r: i32 or str = fs.write_bytes("x", [65 as u8])\n r.is_err()\n}',
    "fs_exists": 'fn t() -> int { fs.exists("x") as int }',
    "clock_ns": 'fn t() -> bool { clock.monotonic_ns() > 0 as u64 }',
    "clock_unix": 'fn t() -> bool { clock.unix() > 0 }',
    "clock_local": 'fn t() -> bool { clock.date_time().date.year > 2000 }',
    "now": 'fn t() -> bool { now() > 0.0 }',
    "sleep": 'fn t() -> int { sleep(0.0)\n 0 }',
    "proc_run": 'fn t() -> bool { proc.run("x", []).is_err() }',
    "exit": 'fn t() -> int { exit(0)\n 0 }',
    "random_unit": 'fn t() -> bool { let x = random()\n x >= 0.0 and x <= 1.0 }',
    "random_between": 'fn t() -> int { random(1..=3) }',
    "secret_differ": 'fn t() -> bool { same_secret("a", "b") }',
    "secret_wipe": 'fn t() -> int { var s = "abc"\n wipe(mut s)\n 0 }',
}

RUNTIME_PROGRAM = r'''
fn main() {
  let base = fs.temp_folder("parity") ?? panic("no temp")
  let p = fs.join(base, "a.txt")
  fs.write_file(p, "hi")
  fs.append_file(p, "!")
  let sub = fs.join(base, "sub")
  fs.make_folder(sub)
  let content = fs.read_file(p)
  let exists = fs.exists(p)
  let folder = fs.is_folder(base)
  let isfile = fs.is_folder(p)
  let size = fs.size(p)
  let m = fs.modified(p)
  let raw = fs.read_bytes(p)
  let w = fs.write_bytes(fs.join(base, "b.bin"), [1 as u8, 2 as u8])
  let c = fs.copy(p, fs.join(base, "c.txt"))
  let mv = fs.move(fs.join(base, "c.txt"), fs.join(base, "d.txt"))
  let listed = fs.list(base)
  let walked = fs.walk(base)
  write("W")
  println("P")
  eprintln("E")
  print(content == "hi!", exists, folder, isfile, size, m.date.year >= 2000, raw, w, c, mv, listed.len, walked.len)
  print(clock.unix() > 0, clock.monotonic_ns() > 0 as u64, clock.date_time().date.year > 2000)
  print(now() > 0.0)
  sleep(0.0)
  let r = random()
  let d = random(1..=6)
  print(r >= 0.0 and r <= 1.0, d >= 1 and d <= 6)
  var s = "abc"
  wipe(mut s)
  print(same_secret("a", "a"), same_secret("a", "b"))
  let v = env.var("KAELO_PARITY_VAR") ?? "missing"
  print(v, env.args().len >= 0, io.read_line().is_none())
  let py = env.var("KAELO_PARITY_PY") ?? "python"
  let done = proc.run(py, ["-c", "print(42)"]) ?? panic("no python")
  print(done.code, done.text.trim(), done.errors.trim())
  fs.remove(fs.join(base, "a.txt"))
  fs.remove(fs.join(base, "b.bin"))
  fs.remove(fs.join(base, "d.txt"))
  fs.remove(sub)
  fs.remove(base)
}
'''

EXPECTED_NORMAL = (
    "WP\n"
    "true true true false 3 true [104, 105, 33] 0 0 0 4 3\n"
    "true true true\n"
    "true\n"
    "true true\n"
    "true false\n"
    "hello true true\n"
    "0 42 \n"
)


def run_both(source: str, *, env_extra=None, stdin=subprocess.DEVNULL):
    """Run source in interpreter and native release build in a fresh temp folder; return both CompletedProcess."""
    kaelo = [sys.executable, "-B", str(ROOT / "kaelo.py")]
    env = {**os.environ, "KAELO_PARITY_VAR": "hello", "KAELO_PARITY_PY": sys.executable, **(env_extra or {})}
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as td:
        folder = Path(td)
        source_path = folder / "parity.klo"
        source_path.write_text(source, encoding="utf-8", newline="\n")
        interp = subprocess.run([*kaelo, "run", str(source_path), "--interp"], cwd=td, env=env,
                                capture_output=True, text=True, encoding="utf-8", stdin=stdin, timeout=120)
        exe = folder / ("parity.exe" if os.name == "nt" else "parity.out")
        built = subprocess.run([*kaelo, "build", str(source_path), "-o", str(exe)], cwd=td, env=env,
                               capture_output=True, text=True, encoding="utf-8", timeout=180)
        if built.returncode:
            raise AssertionError(f"native build failed: {built.stdout}{built.stderr}")
        native = subprocess.run([str(exe)], cwd=td, env=env, capture_output=True, text=True, encoding="utf-8",
                                stdin=stdin, timeout=120)
        return interp, native


class StdlibParity(unittest.TestCase):
    def test_registry_tables_match_apis_exactly(self):
        """Interpreter and codegen dispatch tables are keyed by APIS operation kinds; import fails on drift."""
        from codegen.library import CODEGEN_OPS
        from interp.library import INTERP_OPS
        self.assertEqual(ALL_OPS, set(INTERP_OPS))
        self.assertEqual(ALL_OPS, set(CODEGEN_OPS))

    def test_every_api_operation_is_reachable_and_typed(self):
        self.assertEqual(33, len(ALL_OPS))
        self.assertEqual(ALL_OPS, set(PROBES))
        reached = set()
        for op, source in PROBES.items():
            with self.subTest(op=op):
                typed, wrong = check(source + "\nfn main() {}", f"probe_{op}.klo")
                self.assertEqual([], [d.message for d in wrong])
                kinds = {v.get("kind", "")[4:] for tf in typed.functions.values() for v in tf.builtin_calls.values()
                         if v.get("kind", "").startswith("lib_")}
                self.assertIn(op, kinds)
                reached |= kinds
        self.assertEqual(set(), ALL_OPS - reached)

    def test_runtime_parity_all_operations(self):
        interp, native = run_both(RUNTIME_PROGRAM)
        self.assertEqual(interp.returncode, native.returncode, (interp.stderr, native.stderr))
        self.assertEqual(EXPECTED_NORMAL, interp.stdout)
        self.assertEqual(EXPECTED_NORMAL, native.stdout)
        self.assertEqual("E\n", interp.stderr)
        self.assertEqual("E\n", native.stderr)

    def test_exit_operation_parity(self):
        interp, native = run_both('fn main() { print("bye")\n exit(7) }\n')
        self.assertEqual((7, "bye\n", ""), (interp.returncode, interp.stdout, interp.stderr))
        self.assertEqual((7, "bye\n", ""), (native.returncode, native.stdout, native.stderr))

    def test_arity_and_type_errors(self):
        cases = [
            ('fn main() { env.var() }', "E204"),
            ('fn main() { fs.write_file("x") }', "E210"),
            ('fn main() { sleep("x") }', "E204"),
            ('fn main() { proc.run("x", "y") }', "E204"),
            ('fn main() { random(1) }', "E210"),
            ('fn main() { fs.write_bytes("x", 1) }', "E204"),
        ]
        for source, code in cases:
            with self.subTest(source):
                typed, wrong = check(source, "bad_arity.klo")
                self.assertIsNone(typed)
                self.assertTrue(any(d.code.startswith(code) for d in wrong), [d.code for d in wrong])

    def test_apis_cover_all_operations_in_runtime_source(self):
        typed, wrong = check(RUNTIME_PROGRAM, "parity.klo")
        self.assertEqual([], [d.message for d in wrong])
        kinds = {v.get("kind", "")[4:] for tf in typed.functions.values() for v in tf.builtin_calls.values()
                 if v.get("kind", "").startswith("lib_")}
        self.assertEqual({"exit"}, ALL_OPS - kinds)


if __name__ == "__main__":
    unittest.main()
