"""What the command line makes: libraries, programs, bindings, objects for other systems, GPU code, protected code, reports."""
from __future__ import annotations

import array
import ctypes
import importlib.util
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import zipfile
from pathlib import Path

from cases import CALL, kaelo, unload

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"


MEETING = """#include <windows.h>
#include "meet.h"
static DWORD WINAPI add(void *p) { for (int i = 0; i < 1000; i++) *(long long *)p += i & 1; return 0; }
void add_twice(long long *p, int wait) {
    static long long elsewhere;
    for (int i = 0; i < 600; i++) {  // more threads than it has clocks, but not at once
        HANDLE one = CreateThread(0, 0, add, &elsewhere, 0, 0);
        WaitForSingleObject(one, INFINITE);
        CloseHandle(one);
    }
    HANDLE other = CreateThread(0, 0, add, p, 0, 0);
    if (wait) WaitForSingleObject(other, INFINITE);
    add(p);
    WaitForSingleObject(other, INFINITE);
    CloseHandle(other);
}
"""


class ToolTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(folder.cleanup)
        self.tmp = Path(folder.name)

    def write(self, name: str, text: str) -> Path:
        path = self.tmp / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
        return path

    def json(self, *args, ok=True) -> dict:
        done = kaelo(*args, "--json")
        self.assertEqual(done.returncode == 0, ok, done.stdout + done.stderr)
        return json.loads(done.stdout)

    def build(self, source, name: str, *flags) -> tuple[Path, dict]:
        out = self.tmp / name
        return out, self.json("build", source, "-o", out, *flags)

    def load(self, path: Path):
        lib = ctypes.CDLL(str(path))
        self.addCleanup(unload, lib)
        return lib

    def function(self, lib, name: str, returns, *takes):
        f = getattr(lib, name)
        f.restype, f.argtypes = returns, takes
        return f

    def in_csharp(self, bindings: Path, statements: str) -> list[str]:
        """What a C# program prints with these bindings; the compiler is the one of Visual Studio."""
        compilers = sorted(p for root in ("C:/Program Files", "C:/Program Files (x86)")
                           for p in Path(root).glob("Microsoft Visual Studio/*/*/MSBuild/Current/Bin/Roslyn/csc.exe"))
        shared = shutil.which("dotnet") and Path(shutil.which("dotnet")).parent / "shared" / "Microsoft.NETCore.App"
        versions = sorted(shared.glob("[0-9]*"), key=lambda p: int(p.name.split(".")[0])) if shared else ()
        if not compilers or not versions:
            self.skipTest("no C# compiler here")
        source, program = bindings.with_name("use.cs"), bindings.with_name("use.dll")
        source.write_text("using System; using Kaelo.Generated;\nstatic class Use { static void Main() {\n" + statements + "\n} }\n", encoding="utf-8")
        refer = [f"-r:{versions[-1] / name}.dll" for name in ("System.Private.CoreLib", "System.Runtime", "System.Console",
                                                              "System.Runtime.InteropServices", "System.Memory")]
        made = subprocess.run([str(compilers[-1]), "-nologo", "-nostdlib", "-noconfig", "-langversion:latest", "-warnaserror", f"-out:{program}",
                               *refer, str(bindings), str(source)], capture_output=True, text=True)
        self.assertEqual(made.returncode, 0, made.stdout)
        needs = {"runtimeOptions": {"framework": {"name": "Microsoft.NETCore.App", "version": versions[-1].name}}}
        program.with_name("use.runtimeconfig.json").write_text(json.dumps(needs))
        done = subprocess.run(["dotnet", str(program)], capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        return done.stdout.split()

    def binding(self, path: Path):
        spec = importlib.util.spec_from_file_location(path.stem, path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        self.addCleanup(unload, module._lib)
        return module


class Writing(ToolTest):
    """What helps while a program is written: parts that are not there yet, one layout, one new function, two versions."""
    HOLES = """fn total(v: [int]) -> int { v.sum() }
fn half(v: [int], n: int) -> int
  require n > 0
  ensure result >= 0
{
  let kept = v
  let rest: [str] = ???
  var best = ???
  best += n
  if n > 3 { best } else { ??? }
}
fn later[T](x: T) -> T { ??? }
fn main() {
  print(total([1, 2]))
  print(half([1], 2))
}
"""

    def test_holes(self):
        source = self.write("a.klo", self.HOLES)
        found = self.json("check", source, ok=False)["holes"]
        self.assertEqual([(h["line"], h["wants"], h["fits"]) for h in found],
                         [(7, "[str]", []), (8, "int", ["n", "total(v)"]), (10, "int", ["best", "n", "total(v)"]), (12, None, [])])
        self.assertEqual([(n["name"], n["type"], n["mut"]) for n in found[2]["names"]],
                         [("best", "int", True), ("rest", "[str]", False), ("kept", "[int]", False), ("n", "int", False)])
        self.assertEqual((found[2]["require"], found[2]["ensure"]), (["n > 0"], ["result >= 0"]))
        for how in ([], ["--interp"]):
            done = kaelo("run", source, *how)
            self.assertEqual(done.stdout.split("\n")[0], "3")
            self.assertIn("this part is not written yet", done.stderr + done.stdout)
        self.assertIn("E236", kaelo("build", source, "-o", self.tmp / "a.exe").stdout)

    def test_one_layout(self):
        """What comes out is laid out already; the whole project is."""
        source = self.write("a.klo", """fn f( a:int,b : [ int ] )->int{ let x=-a+ -1   # one
 var yy = {"k":1}  # two


 for i in 0 .. 3 { if i>1 and
 a < 2 { print( i , -x )
 } }
 let z = b.map( | v | v*2 )
 .filter(|v| { let w = v
 w > 0 })
 b [0] - x }
struct S { n : int
 mut fn up( ) { self.n+=1 }
}
""")
        self.assertEqual(kaelo("fmt", "--check", source).returncode, 1)
        self.assertEqual(kaelo("fmt", source).returncode, 0)
        self.assertEqual(source.read_text(encoding="utf-8"), """fn f(a: int, b: [int]) -> int {
  let x = -a + -1    # one
  var yy = {"k": 1}  # two

  for i in 0..3 {
    if i > 1 and
      a < 2 {
      print(i, -x)
    }
  }
  let z = b.map(|v| v * 2)
    .filter(|v| {
      let w = v
      w > 0
    })
  b[0] - x
}
struct S {
  n: int
  mut fn up() { self.n += 1 }
}
""")
        for folder in ("std", "examples", "docs", "tests", "bench"):
            done = kaelo("fmt", "--check", ROOT / folder)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)

    def test_replace_a_function(self):
        text = "struct P {\n  x: int\n  fn f() -> int { self.x }\n}\npub fn f(a: int) -> int { a }\nfn main() { print(P { x: 2 }.f(), f(1)) }\n"
        source = self.write("a.klo", text)
        new = self.write("new.txt", "fn f() -> int { self.x*10 }")
        self.json("replace-fn", source, "P.f", "--with", new)
        self.assertEqual(source.read_text(encoding="utf-8"), text.replace("{ self.x }", "{ self.x * 10 }"))
        before = source.read_bytes()
        for name, bad in (("P.f", "fn f() -> int { self.y }"), ("f", "pub fn f(a: int) -> str { a }"), ("f", "fn g() {}"), ("g", "fn g() {}"),
                          ("f", "fn f(a: int) -> int { a } fn h() {}")):
            self.json("replace-fn", source, name, "--with", self.write("new.txt", bad), ok=False)
            self.assertEqual(source.read_bytes(), before)

    def test_replace_a_function_with_attributes(self):
        source = self.write("a.klo", "# one\n@test\n@test(stops = \"no\")\nfn f() { panic(\"no\") }\n@export_c\npub fn g(a: int) -> int { a }\n".replace("@test\n", "", 1))
        self.json("replace-fn", source, "f", "--with", self.write("new.txt", 'fn f() { panic("no!") }'))
        self.assertIn('# one\n@test(stops = "no")\nfn f() { panic("no!") }\n@export_c', source.read_text())
        changed = self.write("new.txt", '@test\nfn f() { print(1) }')
        before = source.read_bytes()
        refused = kaelo("replace-fn", source, "f", "--with", changed)
        self.assertNotEqual(refused.returncode, 0, refused.stdout + refused.stderr)
        self.assertIn("contract of 'f' changed", refused.stdout + refused.stderr)
        self.assertEqual(before, source.read_bytes())
        self.json("replace-fn", source, "f", "--with", changed, "--allow-contract-change")
        self.assertIn('# one\n@test\nfn f() { print(1) }\n@export_c\npub fn g', source.read_text())
        self.assertEqual([p.name for p in self.tmp.iterdir() if p.name[0] == "."], [])

    def test_replace_fn_contract_guard_covers_methods_generics_and_broken_old_file(self):
        source = self.write("m.klo", ("struct P { x: int\n"
                                      "  fn f() -> int require self.x >= 0 { self.x } }\n"
                                      "fn id[T](x: T) -> int ensure result == 1 { 1 }\n"
                                      "fn use() -> int { P { x: 2 }.f() + id(3) }\n"))
        before = source.read_bytes()
        for name, bad in (("P.f", "fn f() -> int { self.x }"),
                          ("id", "fn id[T](x: T) -> int { 1 }")):
            candidate = self.write("candidate.txt", bad + "\n")
            done = kaelo("replace-fn", source, name, "--with", candidate)
            self.assertNotEqual(done.returncode, 0, (name, done.stdout + done.stderr))
            self.assertIn(f"contract of '{name}' changed", done.stdout + done.stderr)
            self.assertEqual(before, source.read_bytes(), name)
        # The same contracts for a method still replace cleanly.
        self.json("replace-fn", source, "P.f", "--with",
                  self.write("candidate.txt", "fn f() -> int require self.x >= 0 { self.x + 0 }\n"))
        self.assertIn("self.x + 0", source.read_text(encoding="utf-8"))
        # A broken old file cannot skip the guard: removing its require still needs the flag.
        broken = self.write("broken.klo", 'fn f(n: int) -> int require n > 0 { "wrong" }\n')
        removed = self.write("removed.txt", "fn f(n: int) -> int { n }\n")
        refused = kaelo("replace-fn", broken, "f", "--with", removed)
        self.assertNotEqual(refused.returncode, 0, refused.stdout + refused.stderr)
        self.assertIn("contract of 'f' changed", refused.stdout + refused.stderr)
        self.assertIn('"wrong"', broken.read_text(encoding="utf-8"))
        allowed = kaelo("replace-fn", broken, "f", "--with", removed, "--allow-contract-change")
        self.assertEqual(0, allowed.returncode, allowed.stdout + allowed.stderr)
        self.assertEqual("fn f(n: int) -> int { n }\n", broken.read_text(encoding="utf-8"))

    def test_a_change_far_below(self):
        """What a method, a function in a variable, or an end does is part of whoever uses it."""
        old, new = self.write("old.klo", '''struct P { x: int
  fn val() -> int { self.x + 1 } }
struct D { x: int
  mut fn drop() { print("end", self.x) } }
fn f(p: P) -> int { p.val() }
fn g(n: int) -> int { let d = D { x: n }
  d.x }
fn h(n: int) -> int { apply(up, n) }
fn up(n: int) -> int { n + 1 }
fn apply(f: fn(int) -> int, n: int) -> int { f(n) }
fn main() { print(f(P { x: 1 }), g(2), h(1)) }
'''), self.write("new.klo", '''struct P { x: int
  fn val() -> int { self.x + 2 } }
struct D { x: int
  mut fn drop() { print("END", self.x) } }
fn f(p: P) -> int { p.val() }
fn g(n: int) -> int { let d = D { x: n }
  d.x }
fn h(n: int) -> int { apply(up, n) }
fn up(n: int) -> int { n + 3 }
fn apply(f: fn(int) -> int, n: int) -> int { f(n) }
fn main() { print(f(P { x: 1 }), g(2), h(1)) }
''')
        found = {f["name"] for f in self.json("diff", old, new, ok=False)["functions"] if f["breaks"]}
        self.assertLessEqual({"f", "g", "h"}, found)

    def test_two_versions(self):
        old = """const RATE = 3
enum Kind { A, B(int) }
struct C { n: int
  mut fn up() { self.n += 1 } }
fn cut(n: int, percent: int) -> int
  require percent >= 0 and percent <= 100
{ n - n * percent / 100 }
fn rate(n: int) -> int { n * RATE }
fn twice(n: int) -> int { rate(n) }
fn hello(name: str) { print("hi", name) }
fn gone() {}
fn k(x: Kind) -> int or str { match x { A => 0, B(n) => n } }
fn clamp(x: int) -> int { if x > 100 { 100 } else { x } }
fn as_it_was(x: int) -> int { x + 1 }
fn save(p: str) uses fs { fs.write_file(p, "x") }
"""
        new = old
        for a, b in (("RATE = 3", "RATE = 4"), ("{ n - n * percent / 100 }", "{ n * (100 - percent) / 100 }"), ('"hi"', '"hello"'), ("fn gone() {}\n", ""),
                     ("A => 0", 'A => fail "none"'), ("x > 100", "x >= 100"), ("n += 1", "n += 2"), ('p, "x"', 'p, "y"')):
            self.assertIn(a, new)
            new = new.replace(a, b)
        a, b = self.write("a.klo", old), self.write("b.klo", new)
        found = {f["name"]: f for f in self.json("diff", a, b, ok=False)["functions"]}
        self.assertEqual({n for n, f in found.items() if f["breaks"]}, {"cut", "rate", "twice", "hello", "gone", "k", "C.up"})
        self.assertEqual(found["rate"]["differences"][0]["text"], "rate(1): the old one gives 3; the new one gives 4")
        self.assertEqual(found["k"]["differences"][0]["text"], 'k(A): the old one gives 0; the new one fails with "none"')
        self.assertEqual(found["C.up"]["differences"][0]["text"], "C { n: 0 }.up(): the old one self is C { n: 1 } afterwards; the new one self is C { n: 2 } afterwards")
        self.assertGreater(found["clamp"]["inputs"], 100)
        self.assertEqual((found["as_it_was"]["inputs"], found["as_it_was"]["differences"]), (0, []))
        self.assertEqual(found["save"]["differences"][0]["kind"], "not compared")
        self.assertTrue(self.json("diff", a, a)["ok"])
        quiet, loud = (self.write(f"{n}.klo", f"fn f(n: int) -> int {{ {x} }}\n") for n, x in (("quiet", "n"), ("loud", 'if n > 1 { fs.remove("x") }\n n')))
        self.assertIn({"kind": "effect", "text": "it uses fs now"}, self.json("diff", quiet, loud)["functions"][0]["differences"])


class Commands(ToolTest):
    def test_a_stop_is_the_end(self):
        """A program that stops itself runs no `defer` and no `drop` any more, however it is run."""
        source = self.write("s.klo", """struct D { n: int
  mut fn drop() { print("end", self.n) } }
fn f(v: [int]) -> int {
  defer { print("d") }
  let a = D { n: 1 }
  { let b = D { n: 4 }
    print(b.n) }
  v[5]
}
fn main() {
  let b = D { n: 2 }
  defer { print("outer") }
  for x in [D { n: 3 }] { print(f([1]) + x.n) }
}
""")
        program, _ = self.build(source, "s.exe")
        for how in ([program], [sys.executable, "-B", ROOT / "kaelo.py", "run", "--interp", source], [sys.executable, "-B", ROOT / "kaelo.py", "run", source]):
            done = subprocess.run(how, capture_output=True, text=True, timeout=100)
            self.assertNotEqual(done.returncode, 0)
            self.assertEqual(done.stdout.split("\n")[:2], ["4", "end 4"], how)
            self.assertIn("out of bounds", done.stdout + done.stderr, how)
            self.assertFalse({"d", "end 1", "end 2", "end 3", "outer"} & set(done.stdout.splitlines()), how)

    def test_a_promise_that_stops_the_program(self):
        source = self.write("p.klo", "fn f(x: int) -> int ensure 10 / x == 10 / x { 0 }\nfn need(n: int) require n > 0 { print(n) }\nfn g(n: int) { need(n) }\n")
        done = kaelo("check", source)
        self.assertEqual(done.returncode, 1, done.stdout)
        self.assertIn("p.klo:1: wrong for f(0): 'ensure 10 / x == 10 / x' stops the program itself: division by zero", done.stdout)
        self.assertRegex(done.stdout, r"p.klo:3: not proven for this call: need: require n > 0; g\(-?\d+\) calls 'need'")
        self.write("p.klo", "fn need(n: int) require n > 0 { print(n) }\nfn g(n: int) { need(n) }\n")
        self.assertIn("no mistakes", kaelo("check", source).stdout)  # who calls `g` may keep to it

    def test_broken_require_in_main_and_keep_contracts(self):
        """A parameterless entrypoint whose call breaks a `require` fails `check`, and `--keep-contracts` checks `require` in release."""
        source = self.write("shelf.klo", """fn shelf_width(width: int, side: int = 18) -> int
  require side > 0 and width > 2 * side
  ensure result > 0
{ width - 2 * side }
fn main() { print(shelf_width(30)) }
""")
        done = kaelo("check", source)
        self.assertEqual(done.returncode, 1, done.stdout + done.stderr)
        self.assertIn("wrong for main(): calls 'shelf_width' against its 'require side > 0 and width > 2 * side'", done.stdout)
        self.assertIn("a promise does not hold", done.stdout)
        data = self.json("check", source, ok=False)
        self.assertEqual((data["ok"], data["broken"]), (False, True))
        main_calls = next(f["calls"] for f in data["functions"] if f["name"] == "main")
        self.assertTrue(main_calls[0]["wrong_for"]["certain"])
        exe = self.tmp / ("shelf.exe" if os.name == "nt" else "shelf.out")
        built = kaelo("build", source, "--keep-contracts", "-o", exe)
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        ran = subprocess.run([exe], capture_output=True, text=True)
        self.assertNotEqual(ran.returncode, 0)
        self.assertIn("'require side > 0 and width > 2 * side' does not hold", ran.stdout + ran.stderr)

    def test_require_reached_from_main(self):
        text = """fn width(w: int, side: int = 18) -> int
  require w > 2 * side
  ensure result > 0
{ w - 2 * side }
fn shelf(w: int) -> int { width(w) }
fn main() { print(shelf(30)) }
"""
        source = self.write("width.klo", text)
        report = self.json("check", source, ok=False)
        self.assertTrue(report["broken"])
        calls = next(f["calls"] for f in report["functions"] if f["name"] == "shelf")
        self.assertEqual((calls[0]["line"], calls[0]["wrong_for"]["call"]), (5, "main()"))
        self.assertTrue(calls[0]["wrong_for"]["certain"])
        built = self.json("build", source, "-o", self.tmp / "ordinary.exe")
        self.assertEqual([(p["line"], p["checked"]) for p in built["unproven_calls"]], [(5, False)])
        exe, kept = self.build(source, "safe.exe", "--keep-contracts")
        self.assertTrue(kept["unproven_calls"][0]["checked"])
        ran = subprocess.run([exe], capture_output=True, text=True, timeout=20)
        self.assertNotEqual(ran.returncode, 0)
        self.assertIn("'require w > 2 * side' does not hold", ran.stdout + ran.stderr)
        # An input generated for shelf alone is not a failing run of main.
        safe = self.write("width.klo", text.replace("shelf(30)", "shelf(1200)"))
        self.assertFalse(self.json("check", safe)["broken"])

    def test_same_line_calls_have_separate_evidence(self):
        source = self.write("two.klo", """fn need(n: int) -> int require n > 0 { n }
fn pair(n: int) -> int { need(n) + need(n - 1) }
fn main() { print(pair(1)) }
""")
        report = self.json("check", source, ok=False)
        calls = next(f["calls"] for f in report["functions"] if f["name"] == "pair")
        self.assertEqual([c["wrong_for"]["certain"] for c in calls], [False, True])
        self.assertEqual(calls[1]["wrong_for"]["call"], "main()")

    def test_unreached_helper_is_not_an_entry_point(self):
        source = self.write("dead.klo", """fn need(n: int) require n > 0 {}
fn unused() { need(0) }
fn main() { need(1) }
""")
        data = self.json("check", source)
        self.assertFalse(data["broken"])
        helper = next(f for f in data["functions"] if f["name"] == "unused")
        self.assertFalse(helper["calls"][0]["wrong_for"]["certain"])

    def test_contract_checks_follow_the_live_call_and_clause(self):
        source = self.write("bounds.klo", """fn need(n: int) -> int
  require n > 0
  require n < 10
{ n }
fn main() { print(need(12)) }
""")
        for flags in ([], ["--fast"]):
            ll, report = self.build(source, "bounds.ll", "--keep-contracts", *flags)
            body = ll.read_text(encoding="utf-8").split("; function need", 1)[1].split("; function main", 1)[0]
            self.assertEqual("icmp sgt i64" in body, bool(flags))
            self.assertIn("icmp slt i64", body)
            self.assertTrue(all(p["checked"] for p in report["unproven_calls"]))

    def test_contract_checks_survive_function_references(self):
        source = self.write("indirect.klo", """fn need(n: int) -> int require n > 0 { n }
fn apply(f: fn(int) -> int) -> int { f(0) }
fn main() { print(need(1), apply(need)) }
""")
        exe, _ = self.build(source, "indirect.exe", "--keep-contracts")
        ran = subprocess.run([exe], capture_output=True, text=True, timeout=20)
        self.assertNotEqual(ran.returncode, 0)
        self.assertIn("'require n > 0' does not hold", ran.stdout + ran.stderr)

    def test_entry_replay_stops_before_io(self):
        mark = self.tmp / "mark.txt"
        source = self.write("io.klo", """fn need(n: int) require n > 0 {}
fn wrap(n: int) { need(n) }
fn main() {
  let _ = fs.write_file(PATH, "x")
  wrap(0)
}
""".replace("PATH", json.dumps(str(mark))))
        self.assertFalse(self.json("check", source)["broken"])
        self.assertFalse(mark.exists())

    def test_text_byte_len_and_char_count(self):
        """`.byte_len` and `.char_count()` distinguish UTF-8 bytes from Unicode scalar values without allocating."""
        source = self.write("txt.klo", """fn main() {
  let vn = "Tủ áo"
  let zh = "衣柜"
  var buf = ""
  buf.push_str(vn)
  print(vn.byte_len, vn.char_count(), zh.byte_len, zh.char_count(), buf.byte_len, buf.char_count(), "".byte_len, "".char_count())
}
""")
        for how in ([], ["--interp"]):
            ran = kaelo("run", source, *how)
            self.assertEqual(ran.returncode, 0, ran.stdout + ran.stderr)
            self.assertEqual(ran.stdout.strip(), "8 5 6 2 8 5 0 0", how)

    def test_vacuous_and_structured_proof_reasons_in_check(self):
        """`kaelo check` flags vacuous proofs distinctly and reports structured `reason` in JSON."""
        source = self.write("reasons.klo", """fn vac(x: int) -> int
  require x > 0 and x < 0
  ensure result == 999
{ 0 }
fn stops(x: int) -> int
  ensure result == 999
{ panic("boom") }
fn unfollowed(x: int) -> int
  ensure result == x
{
  defer { let _ = x }
  x
}
fn bad(x: int) -> int
  ensure result > 0
{ x }
""")
        done = kaelo("check", source)
        self.assertEqual(done.returncode, 1, done.stdout)
        self.assertIn("vacuously proven (contradictory require", done.stdout)
        self.assertIn("vacuously proven (function never returns normally)", done.stdout)
        self.assertIn("not proven (body uses unfollowed construct)", done.stdout)
        data = self.json("check", source, ok=False)
        by_fn = {f["name"]: f["ensure"][0]["reason"] for f in data["functions"]}
        self.assertEqual(by_fn, {"vac": "vacuous_require", "stops": "unreachable_return", "unfollowed": "unsupported", "bad": "counterexample"})

    def test_diagnose_cli_and_replace_fn_contract_flags(self):
        """`kaelo diagnose` replays a counterexample in one shot, and `replace-fn` guards contracts from the CLI too."""
        bad = self.write("diag.klo", "fn bad(n: int) -> int\n  ensure result > n\n{ n }\n")
        diag = self.json("diagnose", bad, ok=False)
        self.assertEqual(diag["status"], "counterexample")
        self.assertEqual(diag["findings"][0]["function"], "bad")
        self.assertTrue(diag["findings"][0]["confirmed"])
        self.assertTrue(diag["findings"][0]["trace"]["steps"])
        good = self.write("good.klo", "fn good(n: int) -> int\n  ensure result == n\n{ n }\n")
        self.assertEqual(self.json("diagnose", good)["status"], "proven")
        # replace-fn: silent contract edits and breaking bodies are refused; explicit allow_contract_change permits the edit
        source = self.write("same.klo", "fn same(n: int) -> int\n  ensure result == n\n{ n }\n")
        removed = self.write("removed.txt", "fn same(n: int) -> int { 0 }\n")
        done = kaelo("replace-fn", source, "same", "--with", removed)
        self.assertEqual(done.returncode, 1, done.stdout + done.stderr)
        self.assertIn("contract of 'same' changed", done.stdout + done.stderr)
        self.assertEqual(source.read_text(encoding="utf-8"), "fn same(n: int) -> int\n  ensure result == n\n{ n }\n")
        # --allow-contract-change is the explicit way past the guard
        changed = kaelo("replace-fn", source, "same", "--with", removed, "--allow-contract-change")
        self.assertEqual(changed.returncode, 0, changed.stdout + changed.stderr)
        self.assertIn("{ 0 }", source.read_text(encoding="utf-8"))
        guarded = self.write("guarded.klo", "fn same(n: int) -> int\n  ensure result == n\n{ n }\n")
        new = self.write("new.txt", "fn same(n: int) -> int\n  require n >= 0\n  ensure result == n\n{ n + 0 }\n")
        self.assertEqual(kaelo("replace-fn", guarded, "same", "--with", new, "--allow-contract-change", "--strict").returncode, 0)
        self.assertIn("require n >= 0", guarded.read_text(encoding="utf-8"))
        lost = self.write("lost.txt", "fn same(n: int) -> int\n  require n >= 0\n  ensure result == n\n{\n  defer { let _ = n }\n  n\n}\n")
        strict = kaelo("replace-fn", guarded, "same", "--with", lost, "--strict")
        self.assertEqual(strict.returncode, 1, strict.stdout + strict.stderr)
        self.assertIn("lost proof", strict.stdout + strict.stderr)

    def test_gradual_verification_elides_proven_requires(self):
        """With `--keep-contracts`, proven internal `require` checks are omitted in release IR while unproven ones are kept."""
        source = self.write("grad.klo", """fn proven_helper(x: int) -> int
  require x > 0
{ x + 1 }
fn open_helper(x: int) -> int
  require x > 10
{ x * 2 }
fn main() {
  let a = proven_helper(5)
  let b = open_helper(a)
  print(b)
}
""")
        ll_path = self.tmp / "grad.ll"
        built = kaelo("build", source, "--keep-contracts", "--emit=ll", "-o", ll_path)
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        ir = ll_path.read_text(encoding="utf-8")
        proven_ir = ir.split("; function proven_helper", 1)[1].split("; function open_helper", 1)[0]
        open_ir = ir.split("; function open_helper", 1)[1].split("; function main", 1)[0]
        self.assertNotIn("icmp sgt", proven_ir)
        self.assertIn("icmp sgt i64", open_ir)
        exe = self.tmp / ("grad.exe" if os.name == "nt" else "grad.out")
        self.assertEqual(kaelo("build", source, "--keep-contracts", "-o", exe).returncode, 0)
        ran = subprocess.run([exe], capture_output=True, text=True)
        self.assertNotEqual(ran.returncode, 0)
        self.assertIn("'require x > 10' does not hold", ran.stdout + ran.stderr)

    def test_slice_constants_are_local_to_their_function(self):
        # The two module parsers give the reads of P the same node id.
        self.write("a.klo", "const P: Slice[int] = [1, 2]\npub fn read() -> int { P.sum() }\n")
        self.write("b.klo", "const P: Slice[int] = [8, 9]\npub fn read() -> int { P.sum() }\n")
        for first, second, expected, repeated in (("a", "b", 317, 303), ("b", "a", 1703, 1717)):
            with self.subTest(first=first):
                body = f"{{ {first}.read() * 100 + {second}.read() }}"
                source = 'import "a.klo"\nimport "b.klo"\nfn f() -> int ensure result == '
                good = self.write("good.klo", f"{source}{expected} {body}\n")
                self.assertFalse(self.json("check", good)["broken"])
                bad = self.write("bad.klo", f"{source}{repeated} {body}\n")
                report = self.json("check", bad, ok=False)
                self.assertTrue(report["broken"])
                self.assertEqual(report["functions"][0]["ensure"][0]["wrong_for"]["actual"], expected)

    def test_main_require_cross_module_indirect_and_vacuous_cert(self):
        """Regression tests for main() require, imported violations, indirect fn-ptr obligations, and vacuous cert reasons."""
        exe_ext = ".exe" if os.name == "nt" else ".out"
        # 1. P0: main() require false fails check AND traps under --keep-contracts before printing 777
        entry = self.write("entry.klo", "fn main() require false { print(777) }\n")
        done = kaelo("check", entry)
        self.assertEqual(done.returncode, 1, done.stdout)
        self.assertEqual((self.json("check", entry, ok=False)["broken"],), (True,))
        exe = self.tmp / ("entry" + exe_ext)
        self.assertEqual(kaelo("build", entry, "--keep-contracts", "-o", exe).returncode, 0)
        ran = subprocess.run([exe], capture_output=True, text=True)
        self.assertNotEqual(ran.returncode, 0)
        self.assertNotIn("777", ran.stdout)
        # Valid main() require true passes check and runs
        ok_entry = self.write("ok_entry.klo", "fn main() require true { print(777) }\n")
        self.assertEqual(kaelo("check", ok_entry).returncode, 0)
        self.assertEqual(kaelo("run", ok_entry).stdout.strip(), "777")

        # 2. P1: cross-module require violation reachable from main() fails check
        self.write("inner.klo", "fn need(n: int) -> int require n > 0 { n }\npub fn wrap(x: int) -> int { need(x) }\n")
        cross = self.write("cross.klo", 'import "inner.klo"\nfn main() { print(inner.wrap(0)) }\n')
        cross_data = self.json("check", cross, ok=False)
        self.assertTrue(cross_data["broken"])
        self.assertEqual(len(cross_data.get("imported_broken", ())), 1)
        self.assertIn("inner.klo", kaelo("check", cross).stdout)

        # 3. P1: indirect calls through fn pointers fail check on bad call and appear in build unproven_calls
        ptr = self.write("ptr.klo", "fn need(n: int) require n > 0 { print(n) }\nfn apply(f: fn(int), x: int) { f(x) }\nfn main() { apply(need, 0) }\n")
        self.assertTrue(self.json("check", ptr, ok=False)["broken"])
        ptr_build = self.json("build", ptr, "-o", self.tmp / ("ptr" + exe_ext))
        self.assertTrue(any(c.get("indirect") and not c["checked"] for c in ptr_build["unproven_calls"]), ptr_build["unproven_calls"])
        ptr_keep = self.json("build", ptr, "--keep-contracts", "-o", self.tmp / ("ptr_k" + exe_ext))
        self.assertTrue(any(c.get("indirect") and c["checked"] for c in ptr_keep["unproven_calls"]), ptr_keep["unproven_calls"])
        self.assertNotEqual(subprocess.run([self.tmp / ("ptr_k" + exe_ext)], capture_output=True, text=True).returncode, 0)

        caller = self.write("caller.klo", "fn need(n: int) require n > 0 { print(n) }\nfn main() {\n  let f: fn(int) = need\n  f(0)\n}\n")
        self.assertTrue(self.json("check", caller, ok=False)["broken"])
        caller_build = self.json("build", caller, "-o", self.tmp / ("caller" + exe_ext))
        self.assertTrue(any(c.get("indirect") for c in caller_build["unproven_calls"]), caller_build["unproven_calls"])

        # 4. P2: cert preserves vacuous proof reason in JSON and human output
        vac = self.write("vac.klo", "pub fn vac(x: int) -> int require false ensure result == 10 { 99 }\nfn main() {}\n")
        vac_exe = self.tmp / ("vac" + exe_ext)
        built_vac = self.json("build", vac, "--cert", "-o", vac_exe)
        cert_json = json.loads(Path(built_vac["cert"]).read_text(encoding="utf-8"))
        vac_fn = next(f for f in cert_json["functions"] if f["name"] == "vac")
        self.assertEqual(vac_fn["ensure"][0]["reason"], "vacuous_require")
        self.assertIn("vacuously proven (contradictory require)", kaelo("cert", vac_exe).stdout)

    def test_what_is_not_proven_is_said_and_can_be_kept(self):
        source = self.write("k.klo", """fn half(x: int) -> int ensure result == x / 2 { x / 2 }
fn add[T](mut v: [int], x: T) -> int
  ensure v.len == old(v).len + 1
  ensure v.sum() == old(v.sum()) + 2
{ v.push(2)
  if v.len == 3 { v[0] = 100 }
  3 }
fn main() { var v = [1]
  print(half(5), add(mut v, 2))
  print(add(mut v, "a")) }
""")
        said = kaelo("build", source, "-o", self.tmp / "k.exe").stdout
        self.assertIn("k.klo:4: warning: not proven, and nothing checks it in this build: ensure v.sum() == old(v.sum()) + 2", said)
        self.assertEqual(said.count("warning"), 1, said)
        self.assertEqual(subprocess.run([self.tmp / "k.exe"], capture_output=True, text=True).stdout, "2 3\n3\n")
        for how in ("--keep-ensure",), ("--keep-ensure", "--fast"), ("--debug",):
            said = kaelo("build", source, "-o", self.tmp / "k.exe", *how)
            self.assertNotIn("warning", said.stdout + said.stderr)
            done = subprocess.run([self.tmp / "k.exe"], capture_output=True, text=True)
            self.assertNotEqual(done.returncode, 0, how)
            self.assertIn("2 3\n", done.stdout)
            self.assertIn("'ensure v.sum() == old(v.sum()) + 2' does not hold", done.stdout + done.stderr)
        self.assertEqual([(p["line"], p["checked"]) for p in self.json("build", source, "-o", self.tmp / "k.exe")["not_proven"]][:1], [(4, False)])
        inc = self.write("inc.klo", "@export_c pub fn inc(x: int) -> int ensure result > x { x + 1 }\n")
        fast_built = self.json("build", inc, "--fast", "--cert", "-o", self.tmp / "inc.dll")
        self.assertEqual([(p["ensure"], p["checked"]) for p in fast_built["not_proven"]], [("result > x", False)])
        cert_data = json.loads(Path(fast_built["cert"]).read_text(encoding="utf-8"))
        self.assertEqual(cert_data["functions"][0]["ensure"][0]["proven"], False)
        self.assertTrue(self.json("cert", self.tmp / "inc.dll")["ok"])

    def test_messages_have_the_words_of_the_program(self):
        # A temp path can contain the very tokens this test forbids in diagnostics.
        self.tmp = self.tmp.resolve() / "__tmp_i64"
        for text, says in (("fn main() { var a = []\n  var b = [a]\n  b[0].push(42) }", "what this value holds is not known here"),
                           ("struct Q[T] { a: [T] }\nfn main() { let q: Q[(str, float?)] = Q { a: [] }\n  print(q.n) }", "struct Q[(str, float?)] has no field '.n'"),
                           ("fn hi() {}\nfn main() { print(hi > 3) }", "got fn() and int"),
                           ("struct A { v: [str] }\nfn main() { let a = A { v: [] }\n  let {\"a\": 1} = a }", None),
                           ("fn f(v: [Mutex[int]]) { let m = v[0] }\nfn main() {}", "Mutex[int]")):
            done = kaelo("check", self.write("w.klo", text + "\n"))
            self.assertNotEqual(done.returncode, 0, text)
            self.assertIn(says or "error", done.stdout, text)
            shown = done.stdout.replace(str(self.tmp), "<dir>")
            self.assertNotRegex(shown, r"__\w+|i64|f64|String|Vec\[|void", text)
        for text, fix in (("struct A { n: int\n  fn drop(mut self) { print(1) } }", "write 'mut fn drop() { ... }' inside the struct"),
                          ("struct A { n: int\n  fn add(self, k: int) { print(1) } }", "write 'fn add(...) { ... }' inside the struct, or 'mut fn add(...) { ... }'"),
                          ("struct A { n: int\n  mut fn drop() { print(1) } }\nfn main() { let a = A(1, 2) }", "write 'A { n: 1 }'")):
            self.assertIn("fix: " + fix, kaelo("check", self.write("w.klo", text + "\n")).stdout, text)
        done = kaelo("build", self.write("w.klo", "@gpu\nfn f(a: [str], mut out: [int]) { parallel for i in 0..out.len { out[i] = a[i].len as int } }\n"), "--gpu-backend=wgsl")
        self.assertNotRegex(done.stdout.replace(str(self.tmp), "<dir>"), r"i64|String")
        self.assertIn("[str]", done.stdout)

    def test_check_and_run(self):
        source = self.write("a.klo", "fn seven() -> int { 7 }\nfn add(a: int, b: int) -> int { a + b }\n")
        self.assertTrue(self.json("check", source)["ok"])
        self.assertIn("result: 7", kaelo("run", source, "--fn", "seven").stdout)
        self.assertIn("result: 5", kaelo("run", source, "--fn", "add", "--args", "2, 3").stdout)
        nums = self.write("nums.klo", "fn id(x: int) -> int { x }\nfn root(x: float) -> float { x.sqrt() }\n")
        self.assertEqual(self.json("run", nums, "--fn", "id", "--args", "9007199254740993")["result"], 9007199254740993)
        for bad in ("1e999", "9007199254740993.0"):
            self.assertEqual(self.json("run", nums, "--fn", "id", "--args", bad, ok=False)["diagnostics"][0]["code"], "E204_TYPE_MISMATCH")
        raw_nan = kaelo("run", nums, "--fn", "root", "--args", "-1.0", "--json").stdout
        parsed_nan = json.loads(raw_nan, parse_constant=lambda s: (_ for _ in ()).throw(ValueError(s)))
        self.assertEqual(parsed_nan["result"], "nan")
        self.write("bad.klo", "fn f() -> int { x }\n")
        found = self.json("check", self.tmp / "bad.klo", ok=False)["diagnostics"][0]
        self.assertEqual((found["code"], found["span"]["line"]), ("E205_UNDEFINED_NAME", 1))
        (self.tmp / "text.klo").write_bytes(b"# ok\nfn f() { } # \xff\n")
        self.assertIn("UTF-8", kaelo("check", self.tmp / "text.klo").stdout)
        self.assertIn("does not exist", kaelo("test", self.tmp / "missing.klo").stdout)

    def test_one_name_in_two_files_behind_one_interface(self):
        self.write("shape.klo", "pub interface Shape { fn area() -> int }\n")
        for file, times in (("a.klo", 1), ("b.klo", 10)):
            self.write(file, f'import "shape.klo"\npub struct Box: shape.Shape {{\n  w: int\n  pub fn area() -> int {{ self.w * {times} }}\n}}\n')
        main = self.write("main.klo", 'import "shape.klo"\nimport "a.klo"\nimport "b.klo"\nfn main() {\n'
                                     "  let all: [shape.Shape] = [a.Box { w: 1 }, b.Box { w: 2 }]\n  for s in all { print(s.area()) }\n}\n")
        self.assertEqual(kaelo("run", main).stdout.split(), ["1", "20"])

    def test_copies(self):
        source = self.write("a.klo", 'struct A { name: str }\nfn f(a: A) -> A { A { name: a.name } }\n')
        self.assertIn("a.klo:2", kaelo("check", source, "--copies").stdout)
        self.assertNotEqual(kaelo("check", source, "--no-copies").returncode, 0)
        loop_src = self.write("loop_copy.klo", """fn keep(xs: [int]) -> [int] { xs }
fn work(xs: [int]) -> int {
  var total = 0
  for i in 0..3 {
    for j in 0..2 {
      let c = keep(xs)
      total += c.len
    }
  }
  total
}
fn main() { print(work([1, 2])) }
""")
        out = kaelo("check", loop_src, "--copies").stdout
        self.assertIn("copied inside a loop (depth 2)", out)
        self.assertIn("Slice[int]", out)

    def test_a_template_only_reads_too(self):
        """A template that hands its list to another one, or to JSON, copies as little as a function without type parameters."""
        self.write("far.klo", "pub fn first[T](v: [T]) -> T { v[0] }\n")
        source = self.write("a.klo", """import "far.klo"
struct Bag[T] {
  items: [T]
  fn weight(other: [int]) -> int { other[0] + self.items.len as int }
}
struct Node { value: int, name: str, next: Node? }
fn inner[T](v: [T]) -> T { v[0] }
fn outer[T](v: [T]) -> T { inner(v) }
fn away[T](v: [T]) -> T { far.first(v) }
fn even[T](v: [T], n: int) -> int { if n == 0 { 0 } else { odd(v, n - 1) } }
fn odd[T](v: [T], n: int) -> int { if n == 0 { 1 } else { even(v, n - 1) } }
fn fresh[T](x: T, v: [int]) -> int {
  let bag = Bag { items: [x] }
  bag.weight(v)
}
fn at[B](b: B, v: [int]) -> int { b.weight(v) }
fn size(n: Node?) -> int { json.write(n).len as int + json.pretty(n).len as int }
fn main() {
  let v = [4, 5]
  let n: Node? = Node { value: 1, name: "a", next: Node { value: 2, name: "b" } }
  print(outer(v), away(v), even(v, 3), fresh("a", v), size(n), at(Bag { items: [1] }, v), v, n)
}
""")
        self.assertEqual(kaelo("check", source, "--copies").stdout, f"{source}: 0 copies\n")
        keeps = self.write("b.klo", "fn keep[T](v: [T]) -> [T] { v }\nfn hand[T](v: [T]) -> [T] { keep(v) }\n"
                                    "fn main() {\n  let v = [1]\n  var w = hand(v)\n  w.push(2)\n  print(v, w)\n}\n")
        self.assertIn("b.klo: 1 copies", kaelo("check", keeps, "--copies").stdout)
        self.assertEqual(kaelo("run", keeps).stdout, "[1] [1, 2]\n")

    def test_outline(self):
        shown = kaelo("outline", EXAMPLES / "project").stdout
        self.assertIn("read_count(text: str) -> int or str", shown)
        self.assertNotIn("below zero", shown)  # no bodies

    def test_contracts(self):
        source = self.write("s.klo", "fn f(x: int) -> int\n  require x > 100\n  ensure result == result\n{ x }\n")
        self.assertIn("notices 0 of 2", kaelo("contract", source, "--fn", "f").stdout)
        known = self.json("contract", source)["contract_hash"]
        self.assertEqual(kaelo("contract", source, "--expect", known).returncode, 0)
        self.write("s.klo", source.read_text().replace("100", "10"))
        self.assertIn("E218", kaelo("contract", source, "--expect", known).stdout)

        saving = self.write("u.klo", "pub fn save(p: str) uses fs { fs.write_file(p, p) }\n")
        known = self.json("contract", saving)["contract_hash"]
        self.write("u.klo", saving.read_text().replace("uses fs", "uses fs, env"))
        self.assertIn("E218", kaelo("contract", saving, "--expect", known).stdout)

    def test_contract_hash_covers_referenced_entities(self):
        base = ("const K: int = 1\n"
                "struct P { a: int }\n"
                "fn g(x: int) -> int { x + 1 }\n"
                "fn f(x: int, p: P, d: int = 5) -> int\n"
                "  require x > K\n"
                "  ensure result == g(x)\n"
                "{ g(x) }\n"
                "fn other(y: int) -> int { y + 99 }\n")
        source = self.write("contract_dep.klo", base)
        known = self.json("contract", source)["contract_hash"]
        self.assertEqual(known, self.json("contract", source)["contract_hash"])
        for label, text in (
                ("const value", base.replace("const K: int = 1", "const K: int = 2")),
                ("called body", base.replace("x + 1", "x + 2")),
                ("default value", base.replace("d: int = 5", "d: int = 6")),
                ("default const", base.replace("d: int = 5", "d: int = K")),
                ("default const value", base.replace("d: int = 5", "d: int = K").replace("const K: int = 1", "const K: int = 3")),
                ("field type", base.replace("a: int", "a: i32"))):
            self.write("contract_dep.klo", text)
            self.assertNotEqual(known, self.json("contract", source)["contract_hash"], label)
        for text in ("\n".join(line.strip() for line in base.splitlines()),
                     base.replace("y + 99", "y + 98")):
            self.write("contract_dep.klo", text)
            self.assertEqual(known, self.json("contract", source)["contract_hash"])
        # CLI --expect notices a semantic change in a function that an ensure calls.
        self.write("contract_dep.klo", base)
        changed = self.write("contract_dep_g.klo", base.replace("x + 1", "x + 2"))
        self.assertNotEqual(known, self.json("contract", changed)["contract_hash"])
        self.write("contract_dep.klo", base.replace("x + 1", "x + 2"))
        done = kaelo("contract", source, "--expect", known)
        self.assertNotEqual(0, done.returncode)
        self.assertIn("E218", done.stdout + done.stderr)

    def test_contract_hash_tracks_generic_function_called_indirectly(self):
        base = ("fn h[T](x: T) -> int { 1 }\n"
                "fn g() -> int { h(1) }\n"
                "fn f() -> int ensure result == g() { g() }\n")
        source = self.write("contract_generic.klo", base)
        known = self.json("contract", source)["contract_hash"]
        self.assertEqual(known, self.json("contract", source)["contract_hash"])
        changed = self.write("contract_generic_changed.klo", base.replace("{ 1 }", "{ 2 }"))
        self.assertNotEqual(known, self.json("contract", changed)["contract_hash"])
        done = kaelo("contract", changed, "--expect", known)
        self.assertNotEqual(0, done.returncode)
        self.assertIn("E218", done.stdout + done.stderr)

    def test_a_contract_tries_methods_and_loops(self):
        source = self.write("m.klo", '''struct Counter {
  n: int
  fn get() -> int ensure result == self.n { return self.n }
  mut fn up(by: int) -> int ensure self.n == old(self.n) + by { self.n += by
   return self.n }
}
fn sum_to(n: int) -> int
  require n >= 0
  require n < 1000
  ensure result == n * (n + 1) / 2
{
  var i = 0
  var s = 0
  while i < n { i += 1
    s += i }
  return s
}
fn main() { print(sum_to(3)) }
''')
        for name, says in (("Counter.get", "2 of 2"), ("Counter.up", "1 of 2"), ("sum_to", "3 of 3")):  # nothing is promised about what `up` gives
            self.assertIn(f"{name}: 'ensure' notices {says} wrong versions", kaelo("contract", source, "--fn", name).stdout)

    def test_modules(self):
        self.write("lib/shapes.klo", "pub struct Dot { x: int }\npub fn twice(d: Dot) -> Dot { Dot { x: half() * d.x * 4 } }\nfn half() -> int { 1 }\n")
        main = 'import "lib/shapes.klo" as s\nfn main() { print(s.twice(s.Dot { x: 4 }).x) }\n'
        self.assertEqual(kaelo("run", self.write("main.klo", main)).stdout.split(), ["16"])
        self.assertIn("half", kaelo("check", self.write("b.klo", main.replace("s.twice(s.Dot { x: 4 }).x", "s.half()"))).stdout)
        self.write("x.klo", 'import "y.klo"\n')
        self.assertIn("E227_CIRCULAR", kaelo("check", self.write("y.klo", 'import "x.klo"\n')).stdout)

    def test_defaults_that_name_what_their_file_has(self):
        self.write("a.klo", """struct P { x: int = K, y: [int] = [1, two()] }
const K: int = 13
fn two() -> int { 2 }
pub struct Q { p: P = P {}, name: str = "nn" }
pub fn sum(k: int = K, q: Q = Q {}) -> int { k + q.p.x + q.p.y.sum() }
""")
        source = self.write("b.klo", """import "a.klo"
const K: int = 1000
fn two() -> int { 999 }
fn main() { print(a.sum(), a.sum(1), a.Q {}.name) }
""")
        for how in ([], ["--interp"]):
            self.assertEqual(kaelo("run", source, *how).stdout, "29 17 nn\n")

    def test_a_look_runs_nothing(self):
        """What 'check' tries out for a promise in doubt is the program of somebody else."""
        mark = self.tmp / "mark.txt"
        source = self.write("t.klo", "fn need(x: int) -> int\n  require x > 0\n{ x }\n@test\nfn t() uses proc, fs {\n"
                                    f"  let _ = proc.run({json.dumps(sys.executable)}, [\"-c\", {json.dumps(f'open({str(mark)!r}, chr(119))')}])\n"
                                    f"  let _ = fs.write_file({json.dumps(str(mark))}, \"x\")\n  let _ = need(-1)\n}}\n")
        kaelo("check", source)
        self.assertFalse(mark.exists())

    def test_the_name_of_a_header_is_only_a_name(self):
        secret = self.write("secret.txt", "HIDDEN_WORDS here\n")
        for name in (f'x.h\\"\\n#include \\"{secret.as_posix()}\\"\\n// .h', 'x.h\\n#define A .h'):
            for what in ("check", "build"):
                done = kaelo(what, self.write("h.klo", f'import "{name}" as c\nfn main() {{ print(1) }}\n'))
                self.assertEqual((done.returncode, "HIDDEN_WORDS" in done.stdout + done.stderr), (1, False), done.stdout)

    def test_odd_places_to_look_in(self):
        """An empty part of PATH, and an empty TMP, do not mean this folder or the root of the drive."""
        source = self.write("o.klo", """fn main() {
  print(match proc.run("beside", []) { _ => "ran", fail why => "no" })
  let made = fs.temp_folder("odd")
  print(made.replace("\\\\", "/").starts_with("/odd"), fs.exists(made))
  fs.remove(made)
}
""")
        shutil.copy(sys.executable, self.tmp / "beside.exe")
        program, _ = self.build(source, "o.exe")
        room = os.environ.get("TEMP", str(self.tmp))
        env = {**{k: v for k, v in os.environ.items() if k.upper() not in ("KAELO_TEMP", "TMPDIR", "TEMP", "TMP")}, "TMP": "", "USERPROFILE": room}
        for path in ("", ";", f";{os.environ['PATH']};;.;"):
            for how in ([str(program)], [sys.executable, "-B", str(ROOT / "kaelo.py"), "run", "--interp", str(source)]):
                done = subprocess.run(how, capture_output=True, text=True, cwd=self.tmp, env={**env, "PATH": path})
                self.assertEqual(done.stdout.split(), ["no", "false", "true"], (how, path, done.stderr))

    @unittest.skipUnless(os.name == "nt", "elsewhere a quote is a part of the name, and ':' divides")
    def test_folders_in_quotes(self):
        """PATH may hold `"C:\\a;b"`: the quotes are no part of the name, and the ';' between them divides nothing."""
        source = self.write("q.klo", 'fn main() { print(match proc.run("beside", []) { done => done.text.trim().clone(), fail why => "no" }) }\n')
        folder = self.tmp / "a;b c"
        folder.mkdir()
        program, _ = self.build(source, "q.exe")
        self.build(self.write("seven.klo", "fn main() { print(7) }\n"), "a;b c/beside.exe")
        for path, says in ((f'C:\\nowhere;"{folder}";C:\\', "7"), (f'"{folder}', "7"), (str(folder), "no")):
            for how in ([str(program)], [sys.executable, "-B", str(ROOT / "kaelo.py"), "run", "--interp", str(source)]):
                done = subprocess.run(how, capture_output=True, text=True, cwd=self.tmp, env={**os.environ, "PATH": path})
                self.assertEqual(done.stdout.split(), [says], (how, path, done.stderr))

    def test_a_line_that_is_no_text(self):
        source = self.write("l.klo", "fn main() { while let l = io.read_line() { print(l.len, l) } }\n")
        for how in ([], ["--interp"]):
            ran = subprocess.run([sys.executable, "-B", str(ROOT / "kaelo.py"), "run", str(source), *how], input=b"a\xff\xfeb\r\nch\xc3\xa0o\n\xc3", capture_output=True, timeout=100)
            self.assertEqual(ran.stdout.decode().split(), ["8", "a\ufffd\ufffdb", "5", "ch\u00e0o", "3", "\ufffd"])

    def test_programs(self):
        source = self.write("e.klo", 'fn main() -> int {\n  var m = {"k": 7}\n  m["k"] += 9.0.sqrt() as int\n  print(m["k"])\n  3\n}\n')
        for flags in ((), ("--debug",), ("--no-heap-stats",)):
            exe, _ = self.build(source, "e.exe", *flags)
            done = subprocess.run([str(exe)], capture_output=True, text=True)
            self.assertEqual((done.stdout.split(), done.returncode), (["10"], 3), flags)
        plain = self.write("p.klo", "@export_c pub fn f(x: int) -> int { x +% 1 }\n")
        text = self.build(plain, "p.ll")[0].read_text()
        self.assertNotIn("atomicrmw", text)

    def test_plain_code_needs_no_runtime(self):
        from cases import check
        from codegen import generate
        typed, errors = check("@export_c pub fn add(a: int, b: int) -> int { a + b }")
        self.assertFalse(errors)
        text, errors, result = generate(typed)
        self.assertEqual([], errors)
        self.assertNotIn("malloc", text)
        self.assertIsNone(result.runtime_object)

    def test_a_constant_list_waits_for_its_use(self):
        from cases import check
        typed, errors = check("const D: [int] = [1, 2]\npub fn f(k: int) -> int { if k == 1 { D.len } else { 0 } }")
        self.assertFalse(errors)
        self.assertEqual([type(s).__name__ for f in typed.functions.values() if f.ast.name == "f" for s in f.ast.body], ["ReturnStmt"])

    def test_chosen_keys_do_not_slow_a_map(self):
        """Every key i * STEP lands in one place of the plain hash; without a secret seed this takes minutes."""
        step = pow(11400714819323198485, -1, 2 ** 64) - 2 ** 64
        source = self.write("m.klo", "fn main() {\n  var m: Map[int, int] = {}\n  for i in 1..=200000 { m[i *% STEP] = i }\n  var sum = 0\n"
                                    "  for i in 1..=200000 { sum += m[i *% STEP] }\n  print(sum)\n}\n".replace("STEP", f"({step})"))
        self.assertEqual(kaelo("run", source, timeout=60).stdout.split(), ["20000100000"])

    def test_debug_build_says_where_it_stopped(self):
        body = "fn add(a: i32, b: i32) -> i32\n  require a >= 0\n{ a + b }\n\nfn read(i: int) -> int {\n  let v = [1, 2]\n  v[i]\n}\n"
        for name, call, why, line in (("a", "add(-5, 1)", "require", 2), ("b", "add(2147483640, 100)", "does not fit", 3), ("c", "read(9)", "out of bounds", 7)):
            source = self.write(name + ".klo", body + f"fn main() {{ print({call}) }}\n")
            exe, _ = self.build(source, name + ".exe", "--debug")
            if os.name == "nt":  # elsewhere the program itself holds what a debugger reads
                self.assertGreater(exe.with_suffix(".pdb").stat().st_size, 0)
            done = subprocess.run([str(exe)], capture_output=True, text=True)
            self.assertNotEqual(done.returncode, 0)
            self.assertIn(why, done.stderr)
            self.assertIn(f"{name}.klo:{line}:", done.stderr)


    def test_a_stop_in_the_library_names_the_line_that_called_it(self):
        for number, (line, at) in enumerate({
                "print([int.MAX, 1].sum())": 9, "print([1].windows(0).len)": 9, 'print(ord(""))': 9, "var v = [1]\n v.swap(0, 7)": 2,
                "print(Date { year: 2026, month: 2, day: 30 }.add_days(1))": 9, "print([1, 2].map(|x| x * int.MAX))": 24,  # here it is the line itself
                "parallel for i in 0..4 { print([int.MAX, i as int + 1].sum()) }": 34}.items()):
            source = self.write(f"stop{number}.klo", f"fn main() {{\n  {line}\n}}\n")
            for how in ((), ("--interp",)):
                with self.subTest(line, how=how):
                    ran = subprocess.run([sys.executable, "-B", str(ROOT / "kaelo.py"), "run", str(source), *how], capture_output=True, text=True, encoding="utf-8", timeout=100)
                    self.assertEqual(ran.returncode, 1 if how else 101)
                    self.assertRegex(ran.stdout + ran.stderr, rf"stop{number}\.klo:{3 if 'swap' in line else 2}:{at}\b")


    def test_boxes_of_every_size(self):
        """What a finished program frees goes back to where blocks of its size lie."""
        sizes = 1, 2, 14, 15, 16, 17, 18, 30, 31, 60, 100, 130, 1000, 4000
        source = self.write("boxes.klo", "".join(f"struct N{n} {{ a: [int; {n}], next: N{n}? }}\n" for n in sizes) + "fn main() {\n  var bad = 0\n" + "".join(f"""  for round in 0..3 {{
    var kept: [N{n}] = []
    for i in 0..40 {{ kept.push(N{n} {{ a: [i; {n}], next: N{n} {{ a: [-i; {n}] }} }}) }}
    for i in 0..40 {{ if i % 2 == 0 {{ kept[i].next = None }} }}
    var lists: [[int]] = []
    for i in 0..60 {{ lists.push([i; {n} + round as usize]) }}
    for i, k in kept {{ bad += (k.a.sum() != i as int * {n}) as int
      if let other = k.next {{ bad += (other.a.sum() != -(i as int) * {n}) as int }} }}
    for i, v in lists {{ bad += (v.sum() != i as int * v.len as int) as int }}
  }}
""" for n in sizes) + "  print(bad)\n}\n")
        ran = subprocess.run([str(self.build(source, "boxes.exe")[0])], capture_output=True, text=True, timeout=100)
        self.assertEqual((ran.returncode, ran.stdout.strip()), (0, "0"), ran.stderr)

    def test_memory_of_a_finished_program(self):
        """Its blocks come from lists that each thread has (runtime.c); what one thread makes, another frees. Every list still holds what was put in."""
        source = self.write("blocks.klo", """fn filled(size: int, seed: int) -> [int] {
  var v: [int] = []
  for i in 0..size { v.push(i * 31 + seed) }
  v
}
fn wrong(v: [int], size: int, seed: int) -> int {
  var bad = (v.len != size as usize) as int
  for i, x in v { bad += (x != i as int * 31 + seed) as int }
  bad
}
fn size_of(i: int) -> int { [1, 3, 17, 40, 129, 600, 2047, 2049, 9000, 20000, 65000, 131000, 140000][(i * 7 % 13) as usize] + i % 3 }

fn main() {
  var bad = [0; 24]
  parallel for k in 0..24 {
    var kept: [[int]] = []
    for i in 0..60 { kept.push(filled(size_of(i + k as int), i)) }
    for i in 0..60 {
      if i % 3 == 0 { kept[i as usize] = filled(size_of(i + k as int), i) }
      if i % 3 == 1 { kept[i as usize].truncate(1) }
    }
    for i in 0..60 { bad[k] += if i % 3 == 1 { kept[i as usize][0] - i } else { wrong(kept[i as usize], size_of(i + k as int), i) } }
  }
  let pipe: Channel[(int, [int], str)] = Channel.new(8)
  var here = 0
  parallel {
    spawn {
      for i in 0..3000 { pipe.send((i, filled(size_of(i), i), f"number {i} ".repeat((i % 50 + 1) as usize))) }
      pipe.close()
    }
    spawn {
      for (i, v, text) in pipe { here += wrong(v, size_of(i), i) + (text != f"number {i} ".repeat((i % 50 + 1) as usize)) as int }
    }
  }
  print(bad.sum(), here)
}
""")
        ran = subprocess.run([str(self.build(source, "blocks.exe")[0])], capture_output=True, text=True, timeout=100)
        self.assertEqual((ran.returncode, ran.stdout.strip()), (0, "0 0"), ran.stderr)


class Tests(ToolTest):
    def test_project(self):
        shutil.copytree(EXAMPLES / "project", self.tmp / "p")
        found = self.json("test", self.tmp / "p")
        self.assertEqual({r["name"]: r["status"] for r in found["tests"]}, dict.fromkeys(
            ("adds_the_fee_of_every_product", "reads_a_count", "both_ends", "a_count_below_zero_is_refused", "more_costs_more"), "PASS"))
        built = kaelo("build", "--project", self.tmp / "p" / "kaelo.toml")
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        library = {"win32": "*.dll", "darwin": "*.dylib"}.get(sys.platform, "*.so")
        self.assertTrue(list(self.tmp.rglob(library)) and list((self.tmp / "p" / "generated").glob("*.py")))
        test = self.tmp / "p" / "tests" / "billing_test.klo"
        test.write_text(test.read_text(encoding="utf-8").replace("135 + 20", "1"), encoding="utf-8")
        self.assertNotEqual(kaelo("build", "--project", self.tmp / "p" / "kaelo.toml").returncode, 0)  # test_before_release

    def test_what_calls_c_is_left_alone(self):
        source = self.write("t.klo", """extern "C" { fn atoll(s: CPtr[u8]) -> int }
fn number(text: str) -> int { unsafe { atoll(text) } }
@test
fn one() { assert_eq(number("12"), 12) }
""")
        done = kaelo("test", source)
        self.assertEqual(done.returncode, 0, done.stdout)
        self.assertIn("nothing found", done.stdout)
        self.assertIn("call C: number", done.stdout)
        self.write("t.klo", source.read_text(encoding="utf-8") + "@test\nfn any(n: int) { assert_eq(number(f\"{n}\"), n) }\n")
        self.assertIn("write one without", kaelo("test", source).stdout)

    def test_what_fails_is_shown(self):
        source = self.write("t.klo", '''fn half(x: int) -> int ensure result * 2 == x { x / 2 }
struct Stack {
  limit: int
  items: [int] = []
  mut fn push(x: int) { self.items.push(x) }
  fn room() -> int { self.items.len as int / self.limit }
}
@test
fn wrong() { assert_eq(1 + 1, 3) }
@test
fn sorted_is_same(v: [int]) { var w = v.clone()
  w.sort()
  assert_eq(w, v) }
@test(fuzz = 20)
fn leaks_nothing(mut rng: Rng) { let v = [rng.range_i64(0, 9); 3]
  assert(v.sum() >= 0) }
''')
        done = kaelo("test", source)
        self.assertNotEqual(done.returncode, 0)
        for text in ("FAIL wrong", "2 is not 3", "FAIL sorted_is_same", "[-1, 0] is not [0, -1]", "PASS leaks_nothing", "FAIL half(1)",
                     "Stack { limit: 0 }; it.room()"):
            self.assertIn(text, done.stdout)
        self.assertNotIn("half(1)", kaelo("test", source, "--no-auto").stdout)

    def test_nobody_waits_and_every_number_comes_again(self):
        source = self.write("t.klo", '''@test
fn an_hour() { let before = now()
  sleep(3600)
  let took = now() - before
  assert(took >= 3600 and took < 3660) }
@test
fn the_same_hour(n: int) { let before = now()
  sleep(3600)
  assert(now() - before >= 3600) }
@test
fn own_folder() {
  let folder = fs.temp_folder("own")
  assert(fs.list(folder).is_empty())
  fs.write_file(f"{folder}/a.txt", folder)
}
@test
fn a_number() { assert_eq(random(1..=1000000000), 0) }
''')
        first, again, other = (self.json("test", source, *more, ok=False)["tests"] for more in ((), (), ("--seed", "5")))
        self.assertEqual([r["name"] for r in first if r["status"] == "FAIL"], ["a_number"])
        self.assertEqual([r["reason"] for r in first], [r["reason"] for r in again])
        self.assertNotEqual([r["reason"] for r in first], [r["reason"] for r in other])

    def test_what_is_unchanged_is_not_tried_again(self):
        self.write("kit.klo", "pub fn two() -> int { 2 }\n")
        source = self.write("t.klo", 'import "kit.klo"\n@test\nfn sum() { assert_eq(kit.two() + 1, 3) }\n')
        self.assertEqual([self.json("test", source)["unchanged"] for _ in range(2)], [[], ["t.klo"]])
        self.assertEqual(self.json("test", source, "--seed", "7")["unchanged"], [])
        self.write("kit.klo", "pub fn two() -> int { 3 }\n")
        self.assertEqual([self.json("test", source, ok=False)["failed"] for _ in range(2)], [1, 1])  # what fails is tried each time
        self.write("kit.klo", "pub fn two() -> int { 2 }\n")
        source.write_text(source.read_text() + "@test\nfn reads() { assert(not fs.exists(\"no such file\")) }\n")
        self.assertEqual([self.json("test", source)["unchanged"] for _ in range(2)], [[], []])  # a file may change behind its back


class Libraries(ToolTest):
    PAIR = '''@repr_c pub struct Pair { x: i32, y: i32 }
@repr_c pub struct Three { a: int, b: int, c: int }
'''

    def test_c_structs_by_value(self):
        helper = self.write("h.c", '''#include <stdint.h>
typedef struct { int32_t x, y; } Pair;
typedef struct { int64_t a, b, c; } Three;
Pair move_pair(Pair p, int32_t k) { Pair out = { p.x + k, p.y - k }; return out; }
Three scale(Three t, int64_t m) { Three out = { t.a * m, t.b * m, t.c * m }; return out; }
''')
        source = self.write("c.klo", self.PAIR + '''extern "C" {
  fn move_pair(p: Pair, k: i32) -> Pair
  fn scale(t: Three, m: int) -> Three
}
@export_c
pub fn both(k: i32) -> int uses ffi
  require k > 0
{
  let p = move_pair(Pair { x: 10, y: 30 }, k)
  let t = scale(Three { a: 2, b: 3, c: 5 }, 4)
  p.x + p.y * 100 + t.a + t.b + t.c
}
''')
        dll, _ = self.build(source, "c.dll", "--link", helper)
        self.assertEqual(self.function(self.load(dll), "kaelo_both", ctypes.c_int64, ctypes.c_int32)(5), 15 + 2500 + 40)
        stopped = subprocess.run([sys.executable, "-c", CALL, str(dll), "kaelo_both"], capture_output=True)  # k is 0
        self.assertNotEqual(stopped.returncode, 0)
        trusting, _ = self.build(source, "u.dll", "--link", helper, "--unchecked-entry")
        self.assertEqual(self.function(self.load(trusting), "kaelo_both", ctypes.c_int64, ctypes.c_int32)(0), 10 + 3000 + 40)

    def test_what_c_gave_is_given_back(self):
        helper = self.write("h.c", '''#include <stdlib.h>
static int count;
void *begin(int n) { int *p = malloc(sizeof(int)); *p = n; count++; return p; }
int look(int *p) { return *p; }
void end(int *p) { free(p); count--; }
int still(void) { return count; }
''')
        source = self.write("c.klo", '''extern "C" {
  fn begin(n: i32) -> RawPtr
  fn look(p: RawPtr) -> i32
  fn end(p: RawPtr)
  fn still() -> i32
}
struct Thing {
  p: RawPtr
  fn n() -> int { unsafe { look(self.p) as int } }
  mut fn drop() { unsafe { end(self.p) } }
}
fn thing(n: int) -> Thing { Thing { p: unsafe { begin(n as i32) } } }
fn sum(n: int) -> int or str {
  let a = thing(n)
  var all = [thing(1), thing(2)]
  if n < 0 { fail "below" }
  all[0] = thing(40)
  a.n() + all[0].n() + all.len
}
@export_c
pub fn left(n: int) -> int uses ffi { (sum(n) ?? 1000) + (unsafe { still() } as int) * 7 }
''')
        dll, _ = self.build(source, "c.dll", "--link", helper)
        left = self.function(self.load(dll), "kaelo_left", ctypes.c_int64, ctypes.c_int64)
        self.assertEqual([left(5), left(-5)], [47, 1000])

    LISTS = '''@repr_c pub struct Cell { on: bool, at: [i16; 3] }
@repr_c pub struct Two { v: [f32; 2] }
@repr_c pub struct Board { name: [u8; 8], cells: [[Cell; 2]; 2], n: int }
'''

    def test_c_structs_with_lists(self):
        helper = self.write("h.c", '''#include <stdint.h>
#include <stdbool.h>
typedef struct { bool on; int16_t at[3]; } Cell;
typedef struct { float v[2]; } Two;
typedef struct { char name[8]; Cell cells[2][2]; int64_t n; } Board;
Board turned(Board b, Cell c) { b.cells[1][0] = c; b.name[0] = 'Z'; b.n += sizeof(Board); return b; }
Cell next(Cell c) { c.on = !c.on; for (int i = 0; i < 3; i++) c.at[i] += i + 1; return c; }
Two half(Two t) { t.v[0] /= 2; t.v[1] /= 2; return t; }
void touch(Board *b) { b->cells[0][1].at[2] = 77; }
''')
        source = self.write("c.klo", self.LISTS + '''extern "C" {
  fn turned(b: Board, c: Cell) -> Board
  fn next(c: Cell) -> Cell
  fn half(t: Two) -> Two
  fn touch(mut b: Board)
}
@export_c
pub fn all() -> int uses ffi {
  let empty = Cell { on: false, at: [0; 3] }
  var b = Board { name: [65; 8], cells: [[empty; 2]; 2], n: 1 }
  let c = next(Cell { on: false, at: [10, 20, 30] })
  assert(c.on and c.at == [11, 22, 33])
  assert_eq(half(Two { v: [3.0, 5.0] }).v, [1.5, 2.5])
  touch(mut b)
  let t = turned(b, c)
  assert(b.name[0] == 65 and t.name.decode() == "ZAAAAAAA" and t.cells[1][0] == c and b.cells[1][0] == empty)
  t.n + t.cells[0][1].at[2]
}
''')
        dll, _ = self.build(source, "c.dll", "--link", helper)
        self.assertEqual(self.function(self.load(dll), "kaelo_all", ctypes.c_int64)(), 1 + 48 + 77)

    def test_bindings_with_lists(self):
        source = self.write("b.klo", self.LISTS + '''@export_c pub fn turn(mut b: Board, c: Cell) -> int {
  b.cells[1][0] = c
  b.name[7] += 1
  b.cells[1][0].at[2] + b.cells[0][1].at[0]
}
@export_c pub fn next(c: Cell) -> Cell { Cell { on: not c.on, at: [c.at[0] + 1, c.at[1] + 2, c.at[2] + 3] } }
@export_c pub fn half(t: Two) -> Two { Two { v: [t.v[0] / 2, t.v[1] / 2] } }
@export_c pub fn sum(all: Slice[Cell]) -> int { all.map(|c| c.at.sum()).sum() }
''')
        _, made = self.build(source, "b.dll", "--bindgen=py,cs")
        m = self.binding(Path(made["bindgen"]["files"]["py"]))
        board, cell = m.Board(), m.next(m.Cell(True, (1, 2, 3)))
        board.cells[0][1].at[0] = 100
        self.assertEqual((cell.on, list(cell.at), m.turn(board, cell)), (False, [2, 4, 6], 106))
        self.assertEqual((list(board.cells[1][0].at), board.name[7], list(m.half(m.Two((3, 5))).v)), ([2, 4, 6], 1, [1.5, 2.5]))
        self.assertEqual(m.sum([cell, (True, [1, 2, 3])]), 18)
        self.assertEqual(self.in_csharp(Path(made["bindgen"]["files"]["cs"]), """
var cell = new Cell { on = true }; cell.at[0] = 1; cell.at[1] = 2; cell.at[2] = 3; cell = Native.next(cell);
var b = new Board(); b.cells[0][1].at[0] = 100; var two = new Two(); two.v[0] = 3; two.v[1] = 5; two = Native.half(two);
Console.WriteLine($"{Native.turn(ref b, cell)} {b.cells[1][0].at[2]} {b.name[7]} {cell.on} {two.v[0] + two.v[1]} {Native.sum(new[] { cell, cell })}");"""),
                         ["106", "6", "1", "False", "4", "24"])

    def test_bindings(self):
        source = self.write("b.klo", self.PAIR + '''@export_c
pub fn bump(mut counter: int, mut p: Pair, delta: i32) -> int {
  counter += delta
  p.x += delta
  p.y += delta * 2
  counter + p.x + p.y
}
@export_c pub fn sum(all: Slice[Pair], ref: int, from: int) -> int { all.map(|p| p.x + p.y).sum() + ref + from }
''')
        _, made = self.build(source, "b.dll", "--bindgen=py,cs")
        cs = Path(made["bindgen"]["files"]["cs"]).read_text(encoding="utf-8")
        self.assertIn("ref long counter, ref Pair p, int delta", cs)
        self.assertIn("long @ref", cs)
        module = self.binding(Path(made["bindgen"]["files"]["py"]))
        counter, pair = ctypes.c_int64(10), module.Pair(3, 4)
        self.assertEqual(module.bump(counter, pair, 5), 15 + 8 + 14)
        self.assertEqual((counter.value, pair.x, pair.y), (15, 8, 14))
        with self.assertRaises(TypeError):  # the result would be lost in a plain number
            module.bump(10, pair, 5)
        again = module.prealloc_bump(counter, pair, 1)
        self.assertEqual((again.call(), pair.y), (16 + 9 + 16, 16))
        self.assertEqual(module.sum([module.Pair(1, 2), module.Pair(3, 4)], 10, 20), 40)

    def test_a_bool_in_python(self):
        source = self.write("b.klo", "@export_c pub fn flip(on: bool) -> bool { not on }\n@export_c pub fn asked(f: fn(bool) -> bool) -> bool { f(true) }\n")
        module = self.binding(Path(self.build(source, "p.dll", "--bindgen=py")[1]["bindgen"]["files"]["py"]))
        self.assertEqual([module.flip(True), module.flip(False), module.asked(lambda x: not x)], [False, True, False])

    def test_bindings_in_csharp(self):
        source = self.write("b.klo", self.PAIR + '''@export_c pub fn bump(mut counter: int, mut p: Pair) -> int {
  counter += p.x
  p.y += 5
  counter
}
@export_c pub fn sum(all: Slice[Pair], ref: int) -> int { all.map(|p| p.x + p.y).sum() + ref }
@export_c pub fn fill(mut xs: Slice[float], v: float) { for mut x in xs { x = v } }
@export_c pub fn flip(on: bool, k: u8) -> bool { not on and k > 3 }
@export_c pub fn twice(f: fn(int) -> int, x: int) -> int { f(f(x)) }
@repr_c pub struct Lamp { on: bool, watt: i32 }
@export_c pub fn press(mut lamp: Lamp, mut all: Slice[bool], mut last: bool, f: fn(bool) -> bool) {
  lamp.on = not lamp.on
  for mut x in all { x = f(x) }
  last = lamp.on
}
''')
        _, made = self.build(source, "b.dll", "--bindgen=cs")
        self.assertEqual(self.in_csharp(Path(made["bindgen"]["files"]["cs"]), """
long c = 10; var p = new Pair { x = 3, y = 4 }; var xs = new double[3];
Native.fill(xs, 7);
Console.WriteLine($"{Native.bump(ref c, ref p)} {c} {p.y} {xs[2]} {Native.flip(false, 9)} {Native.flip(true, 9)}");
Console.WriteLine($"{Native.sum(new[] { p, p }, 1)} {Native.sum(ReadOnlySpan<Pair>.Empty, 2)} {Native.twice(x => x * 3, 5)}");
var lamp = new Lamp { on = false, watt = 40 }; var all = new[] { true, false, true }; var last = false;
Native.press(ref lamp, all, ref last, x => !x);
Console.WriteLine($"{lamp.on} {lamp.watt} {last} {string.Join('-', all)}");"""),
                         "13 13 9 7 True False 25 2 45 True 40 True False-True-False".split())

    def test_a_stop_reaches_the_caller(self):
        """A library does not end the program that calls it: what would stop it comes as an exception, from any thread and from the card."""
        source = self.write("t.klo", self.PAIR + """fn deep(v: [int], n: int) -> int {
  let text = [f"{n}"; 100]
  if n == 0 { v[text.len] } else { deep(v, n - 1) }
}
@export_c pub fn half(n: int) -> int require n >= 0 { if n == 7 { panic("bảy: 7") }
  100 / n }
@export_c pub fn far(n: int) -> int { deep([1, 2], n) }
@export_c pub fn nested(n: int) -> int {
  var a = [0; 50]
  parallel for i in 0..50 {
    var b = [0; 50]
    parallel for k in 0..50 { b[k] = if i as int * 50 + k as int >= n { 100 / (n - n) } else { 1 } }
    a[i] = b.sum()
  }
  a.sum()
}
@export_c pub fn moved(p: Pair, by: int) -> Pair { assert(by > 0)
  Pair { x: (p.x + by) as i32, y: p.y } }
@export_c pub fn again(f: fn(int) -> int, x: int) -> int { f(x) + 100 / x }
@gpu @export_c pub fn work(v: Slice[int], mut out: Slice[int], bad: int, stop_here: int) {
  var w = [0; 100000]
  parallel for i in 0..w.len { w[i] = v[i % v.len] + 1 }
  parallel for i in 0..w.len { w[i] = w[i] + 100 / (i as int - bad) * 0 }
  if w[7] == stop_here { panic("host") }
  parallel for i in 0..out.len { out[i] = w[i] * 2 }
}
""")
        _, made = self.build(source, "t.dll", "--bindgen=py,cs")
        m = self.binding(Path(made["bindgen"]["files"]["py"]))

        def why(f, *given):
            with self.assertRaises(m.KaeloError) as found:
                f(*given)
            return str(found.exception)
        for _ in range(200):
            self.assertIn("division by zero", why(m.half, 0))
            self.assertIn("'require n >= 0' does not hold in 'half' at t.klo:", why(m.half, -1))
            self.assertIn("bảy: 7 at t.klo:", why(m.half, 7))
            self.assertIn("index out of bounds", why(m.far, 20))
            self.assertIn("by > 0", why(m.moved, m.Pair(1, 2), 0))
            self.assertEqual((m.half(5), m.moved(m.Pair(1, 2), 3).x, m.nested(2500)), (20, 4, 2500))
            self.assertIn("division by zero", why(m.nested, 1234))
        seen = []

        def inner(x):  # a stop inside of a stop
            seen.append(why(m.half, -1))
            return x
        self.assertEqual(m.again(inner, 10), 20)
        self.assertIn("division by zero", why(m.again, inner, 0))
        self.assertEqual(len(seen), 2)
        some, out = list(range(1000)), (ctypes.c_int64 * 300)()
        for bad, stop_here in ((-1, 0), (99999, 0), (-1, 8), (5, 0), (-1, 0)) * 4:
            if (bad, stop_here) == (-1, 0):
                m.work(some, out, bad, stop_here)
                self.assertEqual(list(out), [2 * i + 2 for i in range(300)])
            else:
                self.assertIn("host" if stop_here else "division by zero", why(m.work, some, out, bad, stop_here))
        wrong = []

        def many():
            for _ in range(100):
                try:
                    m.nested(1234)
                    wrong.append("no stop")
                except m.KaeloError as e:
                    wrong.extend(["other words"] * ("division by zero" not in str(e)))
                if m.half(5) != 20:
                    wrong.append("not 20")
        threads = [threading.Thread(target=many) for _ in range(6)]
        for x in threads:
            x.start()
        for x in threads:
            x.join()
        self.assertEqual(wrong, [])
        self.assertEqual(self.in_csharp(Path(made["bindgen"]["files"]["cs"]), """
string Why(Action f) { try { f(); return "none"; } catch (KaeloException e) { return e.Message.Split(' ')[0]; } }
Console.WriteLine($"{Why(() => Native.half(0))} {Native.half(5)} {Why(() => Native.moved(new Pair(), 0))} {Why(() => Native.nested(3))} {Why(() => Native.half(5))}");"""),
                         "division 20 this division none".split())

    def test_values_from_python(self):
        """What Python gives is what the function gets, and what the function changes comes back; else there is an error, not another number."""
        source = self.write("v.klo", """@export_c pub fn grow(mut xs: Slice[int], by: i32) { for mut x in xs { x += by as int } }
@export_c pub fn count(b: Slice[u8]) -> int { b.map(|x| x as int).sum() }
@export_c pub fn mean(xs: Slice[float]) -> float require xs.len > 0 { xs.sum() / (xs.len as float) }
""")
        m = self.binding(Path(self.build(source, "v.dll", "--bindgen=py")[1]["bindgen"]["files"]["py"]))
        xs, ys, none = [1, 2, 3], array.array("q", [1, 2, 3]), []
        for given in (xs, ys, none):
            m.grow(given, 5)
        self.assertEqual((xs, list(ys), none, m.count(b"abc"), m.count(bytearray(b"ab")), m.count(b""), m.mean((1, 2.0, 6))), ([6, 7, 8], [6, 7, 8], [], 294, 195, 0, 3.0))
        for wrong, f, *given in ((OverflowError, m.grow, xs, 2**31), (OverflowError, m.grow, [2**63], 1), (OverflowError, m.count, [256]), (TypeError, m.grow, (1, 2), 1),
                                 (TypeError, m.grow, b"12345678", 1), (TypeError, m.grow, array.array("d", [1]), 1), (TypeError, m.mean, ys), (TypeError, m.count, memoryview(b"abcd")[::2]), (TypeError, m.grow, xs, 1.5)):
            with self.assertRaises(wrong):
                f(*given)
        self.assertEqual(xs, [6, 7, 8])

    def test_import_in_python(self):
        other, home = self.tmp / "elsewhere", self.tmp / "home"
        (home / "pack").mkdir(parents=True)
        other.mkdir()
        (home / "pack" / "__init__.py").write_text("")
        (home / "part.klo").write_text("pub fn more() -> int { 1 }\n")
        (home / "quick.klo").write_text('import "part.klo"\n@export_c pub fn next(n: int) -> int require n > 0 { n + part.more() }\n')
        (home / "pack" / "deep.klo").write_text("@export_c pub fn seven() -> int { 7 }\n")
        (home / "wrong.klo").write_text("@export_c pub fn f() -> int { nothing }\n")
        (other / "far.klo").write_text("@export_c pub fn f() -> int { 1 }\n")
        (home / "use.py").write_text(f"""
import importlib, os, sys, time
sys.path += [{str(ROOT / "python")!r}, {str(other)!r}]
import kaelo, kaelo.importer
import quick
import pack.deep
from quick import next
print(next(1), pack.deep.seven(), quick.__file__.endswith("quick.klo"))
try:
    next(0)
except kaelo.KaeloError as why:
    print(why)
for name in ("wrong", "far", "nowhere"):
    try:
        importlib.import_module(name)
    except ImportError as why:
        print(type(why).__name__, str(why).replace(chr(10), " "))
def libraries():
    suffix = ".dll" if sys.platform == "win32" else ".dylib" if sys.platform == "darwin" else ".so"
    return sum(f.endswith(suffix) for _, _, files in os.walk(".kaelo-cache") for f in files)
print(libraries())
importlib.reload(quick)
print(libraries())
time.sleep(0.05)
with open("part.klo", "w") as f:
    f.write("pub fn more() -> int {{ 100 }}")
print(importlib.reload(quick).next(1), libraries())
""")
        ran = subprocess.run([sys.executable, "-B", "use.py"], cwd=home, capture_output=True, text=True, encoding="utf-8", timeout=100)
        said = ran.stdout.splitlines()
        self.assertFalse(ran.stderr, ran.stderr)
        self.assertEqual((said[0], said[5:]), ("2 7 True", ["2", "2", "101 3"]), ran.stdout)
        for line, words in zip(said[1:5], ("'require n > 0' does not hold in 'next' at", "ImportError wrong.klo cannot be built error[E", "does not belong to this project", "ModuleNotFoundError")):
            self.assertIn(words, line)

    def test_the_package(self):
        """What 'pip install .' puts on a computer is enough to run, build, import and ask."""
        sys.path.insert(0, str(ROOT / "tools"))
        self.addCleanup(sys.path.remove, str(ROOT / "tools"))
        import package
        site, home = self.tmp / "site-packages", self.tmp / "home"
        name = package.build_wheel(self.tmp)
        self.assertEqual((self.tmp / name).read_bytes(), (Path(self.tmp / "again").mkdir(), package.build_wheel(self.tmp / "again"), (self.tmp / "again" / name).read_bytes())[2])
        with zipfile.ZipFile(self.tmp / name) as packed:
            packed.extractall(site)
        self.write("home/hi.klo", '@export_c pub fn twice(n: int) -> int { n * 2 }\nfn main() { print("hello", twice(4)) }\n')
        self.write("home/use.py", "import kaelo.importer, hi\nprint(hi.twice(21))\n")
        env = {**os.environ, "PYTHONPATH": str(site), "LOCALAPPDATA": str(self.tmp / "local")}
        env.pop("KAELO_RT_CACHE", None)
        for command, says in ((["-m", "kaelo", "run", "hi.klo"], "hello 8\n"), (["-m", "kaelo", "run", "--interp", "hi.klo"], "hello 8\n"), (["use.py"], "42\n")):
            ran = subprocess.run([sys.executable, "-B", *command], cwd=home, env=env, capture_output=True, text=True, encoding="utf-8", timeout=100)
            self.assertEqual((ran.stdout, ran.stderr), (says, ""))
        self.assertFalse((site / "kaelo" / "compiler" / ".kaelo-cache").exists())
        (self.tmp / "editable").mkdir()
        with zipfile.ZipFile(self.tmp / "editable" / package.build_editable(self.tmp / "editable")) as packed:
            self.assertEqual(packed.read("kaelo.pth").decode().strip(), str(ROOT / "python"))

    def test_without_clang(self):
        # Windows itself writes the folder of the programs into the environment of each new process.
        code = f"import os, sys; os.environ.update(PATH='', ProgramFiles='nowhere'); sys.path.insert(0, {str(ROOT)!r}); from tools.cli import main; main()"
        ran = subprocess.run([sys.executable, "-B", "-c", code, "build", self.write("a.klo", "fn main() { print(1) }")], capture_output=True, text=True, timeout=100)
        self.assertIn("there is no clang on this computer", ran.stdout + ran.stderr)
        self.assertIn("winget install LLVM.LLVM" if os.name == "nt" else "install LLVM 22", ran.stdout + ran.stderr)

    def test_a_handle_kept_by_the_caller(self):
        lib = self.load(self.build(EXAMPLES / "solver.klo", "s.dll")[0])
        new, free = self.function(lib, "kaelo_solver_new", ctypes.c_void_p), self.function(lib, "kaelo_solver_free", None, ctypes.c_void_p)
        ask = self.function(lib, "kaelo_solver_ask", ctypes.c_int64, ctypes.c_void_p, ctypes.c_int64, ctypes.c_uint64)
        solver = new()
        self.assertEqual([ask(solver, n, 4) for n in (43, 100, 1001, 43, 0)], [172, 418, 4030, 172, -1])
        free(solver)
        self.assertEqual(self.function(lib, "kaelort_live_bytes", ctypes.c_int64)(), 0)

    def test_callbacks_and_c_files(self):
        dll, made = self.build(EXAMPLES / "engine" / "engine.klo", "engine.dll", "--bindgen=py")
        engine = self.binding(Path(made["bindgen"]["files"]["py"]))
        asked = []

        def go_on(turn, best):
            asked.append(best)
            return turn < 4
        items = [engine.Item(4.5, 2.25, 1.5, 0), engine.Item(6.0, 3.5, 2.0, 2)]
        best = engine.run_search(items, 100, 8, 4, 7, go_on)
        self.assertEqual((len(asked), asked[-1]), (5, best))
        self.assertEqual(engine.run_search(items, 100, 8, 1, 7, lambda turn, best: turn < 4), best)  # as with four threads

    def test_a_header_of_c(self):
        """Structs, lists, constants, callbacks, texts and pointers of a C library, with nothing declared by hand."""
        self.write("point.h", """#pragma once
typedef struct { int x, y; } Point;
""")
        self.write("shapes.h", """#include "point.h"
#include <stddef.h>
typedef struct shapes shapes;                     /* only C knows what is in it */
typedef struct Color { unsigned char r, g, b, a; } Color;
typedef enum { FLAT = 1, ROUND, MANY = 40 } Kind;
typedef struct { int in; Point at; union { int i; double d; } more; struct { short deep; }; char name[8]; } Odd;
struct shapes_each { int calls; };                /* also the name of a function */
typedef void (*seen)(void *user, const char *name, Point at);
#define MAKE(t) (t)
#define RED MAKE(Color){ 230, 41, 55, 255 }
#define LIMIT (1 << 4)
#define VERSION "2.5"
#define TWICE(x) ((x) * 2)
#define shapes_sum sum
#define NOW (counter + 1)
extern int counter;
int shapes_new(const char *name, shapes **out);
void shapes_free(shapes *s);
int shapes_each(shapes *s, seen f, void *user);
unsigned sum(const unsigned *all, size_t n);
void fill(int *all, int n);
Point *corners(shapes *s);
Point move(Point p, int by);
int is_red(Color c);
int odd(const Odd *o);
int add(int count, ...);
const char *kind_name(Kind k);
static inline int three_times(int x) { return 3 * x; }
""")
        self.write("shapes.c", """#include "shapes.h"
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
int counter = 6;
struct shapes { char name[16]; Point at[2]; };
int shapes_new(const char *name, shapes **out) {
  if (!name) return -1;
  shapes *s = calloc(1, sizeof *s);
  strncpy(s->name, name, 15); s->at[1].y = 7; *out = s;
  return 0;
}
void shapes_free(shapes *s) { free(s); }
int shapes_each(shapes *s, seen f, void *user) { if (!f) return -2; f(user, s->name, s->at[0]); f(user, NULL, s->at[1]); return 2; }
unsigned sum(const unsigned *all, size_t n) { unsigned s = 0; while (n--) s += *all++; return s; }
void fill(int *all, int n) { for (int i = 0; i < n; i++) all[i] = i * i; }
Point *corners(shapes *s) { return s->at; }
Point move(Point p, int by) { p.x += by; return p; }
int is_red(Color c) { return c.r == 230 && c.g == 41 && c.b == 55 && c.a == 255; }
int odd(const Odd *o) { return o->in * 100 + o->at.y * 10 + o->deep + (o->more.i == 0 && o->name[0] == 0); }
int add(int count, ...) { va_list a; int s = 0; va_start(a, count); while (count--) s += va_arg(a, int); va_end(a); return s; }
const char *kind_name(Kind k) { return k == ROUND ? "round" : NULL; }
""")
        source = self.write("main.klo", """import "point.h" as p
import "shapes.h" as c

struct Shapes {
  own: CMutPtr[c.shapes]
  mut fn drop() {
    unsafe { c.shapes_free(self.own) }
    print("freed")
  }
}

fn shapes(name: str) -> Shapes or str {
  var own: CMutPtr[c.shapes] = None
  unsafe {
    if c.shapes_new(name, mut own) != 0 { fail "no shapes" }
  }
  Shapes { own }
}

fn seen(user: RawPtr, name: CPtr[u8], at: CPtr[p.Point]) { }

fn word(k: i32) -> str {
  match k {
    c.FLAT => "flat",
    c.MANY => "many",
    _ => "other",
  }
}

fn main() {
  let s = shapes("abc")?
  var squares: [i32; c.LIMIT] = [0; 16]
  let numbers: [u32] = [1, 2, 3]
  unsafe {
    c.fill(mut squares, 4)
    print(squares[..5], c.sum(numbers, numbers.len))
    let at = c.corners(s.own)
    at[0].x = 5
    at[0].x += 1
    at[1] = p.Point { x: 2 }
    print(at[0].x, at[1].x, at[1].y, c.corners(s.own)[0].x)
    print(c.shapes_each(s.own, None, None), c.add(3, 10, 20, 30))
    print(String.from_cstr(c.kind_name(c.ROUND)) ?? "?", c.kind_name(c.FLAT).is_null())
    print(c.odd(c.Odd { in_: 4, at: p.Point { y: 3 }, deep: 5 }), c.shapes_sum([5, 6], 2), at == None)
  }
  var paint = c.RED
  print(c.is_red(paint), c.move(p.Point { x: 1 }, 5).x, c.three_times(5), c.VERSION, word(40), word(2))
  print(c.counter(), c.NOW(), c.struct_shapes_each { calls: 3 }.calls)
  paint.g = 0
  print(c.is_red(paint), c.RED.g)
}
""".replace("fn seen(user: RawPtr, name: CPtr[u8], at: CPtr[p.Point]) { }\n\n", ""))
        said = """[0, 1, 4, 9, 0] 6
6 2 0 6
-2 60
round true
436 11 false
1 6 15 2.5 many other
6 7 3
0 41
freed
"""
        for how in ("run", "build"):
            done = kaelo(how, source, *["-o", self.tmp / "main.exe"] * (how == "build"))
            self.assertEqual((done.returncode, done.stderr), (0, ""), done.stdout)
        self.assertEqual(kaelo("run", source).stdout, said)
        self.assertEqual(subprocess.run([self.tmp / "main.exe"], capture_output=True, text=True).stdout, said)
        self.write("point.h", "typedef struct { int before, x, y; } Point;\n")  # everything that saw the old one is made anew
        self.assertEqual(kaelo("run", source).stdout, said)
        for wrong, why in (("c.counter", "write 'c.counter(...)'"), ("c.TWICE(2)", "a macro that is no value"), ("c.is_red(3)", "takes shapes.Color"),
                           ("c.is_rde(c.RED)", "did you mean 'is_red'"), ("c.corners(None)", "inside 'unsafe"),
                           ("c.shapes_each(None, None, None)", "inside 'unsafe")):
            done = kaelo("run", self.write("wrong.klo", f'import "shapes.h" as c\nfn main() {{ print({wrong}) }}\n'))
            self.assertIn(why, done.stdout + done.stderr)

    @unittest.skipUnless(os.name == "nt", "elsewhere clang has its own library for it")
    def test_two_threads_meet(self):
        """runtime/races.c finds two threads at the same number, also if all goes well this time, and nothing in a program that is right."""
        self.write("meet.h", "void add_twice(long long *p, int wait);\n")
        self.write("meet.c", MEETING)
        source = self.write("main.klo", """import "meet.h" as c
fn main() uses ffi, io, env {
  var n = 0
  let numbers = Channel[str].new(2)
  parallel {
    spawn {
      for i in 0..500 { numbers.send(f"{i}") }
      numbers.close()
    }
    spawn { for x in numbers { n += x.len as int } }
  }
  unsafe { c.add_twice(mut n, if env.args().len > 0 { 0 } else { 1 }) }
  print(n)
}
""")
        program = self.tmp / "main.exe"
        built = kaelo("build", source, "-o", program, "--sanitize=thread")
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        right, wrong = (subprocess.run([program, *given], capture_output=True, text=True, encoding="utf-8", timeout=60) for given in ([], ["meet"]))
        self.assertEqual((right.returncode, right.stdout), (0, "2390\n"), right.stderr)
        self.assertEqual(wrong.returncode, 66, wrong.stdout + wrong.stderr)
        self.assertRegex(wrong.stderr, r"two threads use the same memory(?s:.*)by thread \d+ in \w+ at .*meet\.c:3")

    def test_a_header_calls_back(self):
        self.write("each.h", "typedef int (*each_f)(void *user, int n, char **texts);\nint each(each_f f, void *user);\n")
        self.write("each.c", """#include "each.h"
int each(each_f f, void *user) { char *t[2] = { "a", 0 }; return f(user, 2, t) + f(user, 1, t); }
""")
        source = self.write("main.klo", """import "each.h" as c
import "stdlib.h" as std

fn one(user: RawPtr, n: i32, texts: CMutPtr[CMutPtr[u8]]) -> i32 {
  unsafe {
    let count = user as CMutPtr[int]
    count[0] += n
    for i in 0..n { print(String.from_cstr(texts[i]) ?? "nothing") }
  }
  n * 10
}

fn smaller(a: RawPtr, b: RawPtr) -> i32 { unsafe { ((a as CPtr[int])[0] - (b as CPtr[int])[0]) as i32 } }

fn main() {
  var count = 0
  var v = [5, 3, 9]
  unsafe {
    print(c.each(one, mut count), count)
    std.qsort(mut v, v.len, 8, smaller)
  }
  print(v)
}
""")
        done = kaelo("run", source)
        self.assertEqual((done.stdout, done.stderr), ("a\nnothing\na\n30 3\n[3, 5, 9]\n", ""))

    def test_two_headers_with_the_same_names(self):
        """What looks the same is one type only if all that it holds is the same."""
        for name, p, value in (("a", "int x;", "7"), ("b", "double x, y;", "1.5, 2.5")):
            self.write(name + ".h", f"""typedef struct {{ {p} }} P;
typedef struct {{ P p; }} Outer;
typedef struct {{ int k; }} Same;
static inline Outer made(void) {{ Outer o = {{{{{value}}}}}; return o; }}
static inline int k_of(Same s) {{ return s.k; }}
""")
        source = self.write("main.klo", """import "a.h"
import "b.h"
fn main() { print(a.made().p.x, b.made().p.y, a.k_of(b.Same { k: 4 }), b.k_of(a.Same { k: 5 })) }
""")
        self.assertEqual(kaelo("run", source).stdout, "7 2.5 4 5\n")

    def test_the_same_c_name_in_two_files(self):
        """What one file declares of C says nothing about the functions of another."""
        self.write("other.klo", """extern "C" { fn llabs(x: int) -> int }
pub fn far(x: int) -> int uses ffi { llabs(x) }
""")
        source = self.write("main.klo", """import "other.klo"
fn llabs(x: int) -> int { x * 100 }
fn main() { print(llabs(-3), other.far(-3)) }
""")
        for how in ([], ["--interp"]):
            self.assertEqual(kaelo("run", source, *how).stdout, "-300 3\n")

    def test_threads_are_kept(self):
        source = self.write("p.klo", '''@export_c
pub fn probe(mut a: Slice[int]) {
  parallel for i in 0..4 threads 4 { let _ = i + 1 }
  parallel for i in 0..a.len threads 4 { a[i] += 1 }
}
''')
        lib = self.load(self.build(source, "p.dll")[0])
        numbers = (ctypes.c_int64 * 16)()
        probe = self.function(lib, "kaelo_probe", None, ctypes.POINTER(ctypes.c_int64), ctypes.c_uint64)
        for _ in range(50):
            probe(numbers, 16)
        self.assertEqual(list(numbers), [50] * 16)
        self.assertEqual(lib.kaelort_threads_spawned(), lib.kaelort_handles_closed())
        self.assertEqual((lib.kaelort_alloc_count(), lib.kaelort_live_bytes()), (0, 0))

    def test_sorting_what_c_owns(self):
        source = self.write("s.klo", "@export_c pub fn arrange(mut data: Slice[int]) { data.sort_by(|a, b| a.cmp(b)) }\n")
        lib = self.load(self.build(source, "s.dll")[0])
        arrange = self.function(lib, "kaelo_arrange", None, ctypes.POINTER(ctypes.c_int64), ctypes.c_uint64)
        rng = random.Random(5)
        for numbers in ([], [1], [1, 1], [-1, -3, 2], list(range(100, -1, -1)), [rng.randrange(-9999, 9999) for _ in range(4096)]):
            data = (ctypes.c_int64 * len(numbers))(*numbers)
            arrange(data, len(numbers))
            self.assertEqual(list(data), sorted(numbers))


class Notes(ToolTest):
    """kaelo build --cert, kaelo cert"""
    SOURCE = """import "less.klo"
pub fn clamp(x: int, low: int, high: int) -> int
  require low <= high
  ensure result >= low and result <= high
{
  if x > high { high } else { less.most(x, low) }
}
@export_c
pub fn save(x: int) -> bool uses fs { fs.write_file("a.txt", f"{x}") == 0 }
"""

    def built(self, *flags):
        self.write("less.klo", "pub fn most(a: int, b: int) -> int ensure result >= a and result >= b and (result == a or result == b) { a.max(b) }\n")
        out, made = self.build(self.write("lib.klo", self.SOURCE), "lib.dll", "--cert", *flags)
        return out, Path(made["cert"])

    def test_what_it_says(self):
        out, note = self.built("--bindgen=py")
        says = json.loads(note.read_text(encoding="utf-8"))
        self.assertEqual((says["uses"], says["unsafe"], sorted(says["sources"]), says["built"]["from"]), (["fs"], [], ["less.klo", "lib.klo"], "lib.klo"))
        self.assertEqual([(f["name"], f["uses"], [p["proven"] for p in f["ensure"]]) for f in says["functions"]], [("clamp", [], [True]), ("save", ["fs"], [])])
        self.assertNotIn(str(self.tmp), note.read_text(encoding="utf-8"))
        self.assertTrue(self.json("cert", out)["ok"])  # the same bytes, although it was built elsewhere
        out, note = self.built("--fast")  # there numbers wrap around, so nothing is proven
        self.assertFalse(json.loads(note.read_text(encoding="utf-8"))["functions"][0]["ensure"][0]["proven"])
        self.assertTrue(self.json("cert", out)["ok"])

    def test_what_is_wrong(self):
        out, note = self.built()
        true = note.read_text(encoding="utf-8")
        note.write_text(true.replace('"fs"', '"io"'), encoding="utf-8")
        self.assertEqual(self.json("cert", note, ok=False)["differs"], ["uses", "functions"])
        note.write_text(true, encoding="utf-8")
        self.write("less.klo", "pub fn most(a: int, b: int) -> int { a }\n")
        self.assertEqual(self.json("cert", out, ok=False)["changed"], ["less.klo"])
        (self.tmp / "less.klo").unlink()
        self.assertEqual(self.json("cert", out, ok=False)["missing"], ["less.klo"])
        out.write_bytes(out.read_bytes() + b"x")
        self.assertIn("is not the file", self.json("cert", out, ok=False)["diagnostics"][0]["message"])
        for text in ("{}", "[]", "x", true.replace('"file": "lib.dll"', '"file": "../lib.dll"')):
            note.write_text(text, encoding="utf-8")
            self.assertIn("is not a note", self.json("cert", note, ok=False)["diagnostics"][0]["message"])

    def test_what_an_import_offers(self):
        """The library offers it too, and what is said about its sources is compared."""
        self.write("less.klo", "@export_c\npub fn behind(x: int) -> bool uses fs { if unsafe { x > 0 } { fs.exists(\"a\") } else { false } }\n")
        out, made = self.build(self.write("lib.klo", 'import "less.klo"\n@export_c\npub fn f(x: int) -> int { x }\n'), "lib.dll", "--cert")
        note = Path(made["cert"])
        says = json.loads(note.read_text(encoding="utf-8"))
        self.assertEqual((says["uses"], says["unsafe"]), (["fs"], ["less.klo:2"]))
        self.assertTrue(self.json("cert", out)["ok"])
        note.write_text(json.dumps({**says, "sources": {}}), encoding="utf-8")
        self.assertFalse(self.json("cert", out, ok=False)["ok"])

    def test_what_is_not_shown(self):
        """What a function asks for, and where nobody knows whether a call keeps to that."""
        source = self.write("p.klo", "pub fn half(n: int) -> int require n >= 0 ensure result <= n { n / 2 }\npub fn both(n: int) -> int { half(n) + half(n) }\n")
        out, made = self.build(source, "p.dll", "--cert", "--unchecked-entry")
        half, both = json.loads(Path(made["cert"]).read_text(encoding="utf-8"))["functions"]
        self.assertEqual((half["require"], half["not_shown"], both["not_shown"]), (["n >= 0"], [], ["half: require n >= 0"]))
        shown = kaelo("cert", out).stdout
        for part in ("asks for: n >= 0", "not proven: half: require n >= 0", "--unchecked-entry"):
            self.assertIn(part, shown)
        self.assertIn("for what others get", kaelo("build", source, "-o", out, "--cert", "--debug").stdout)

    def test_every_header(self):
        """A header that another one includes is a source, too; those of the system are not."""
        (self.tmp / "deep").mkdir()
        self.write("deep/size.h", "#define SIZE 7\n")
        self.write("outer.h", '#include <stdint.h>\n#include "deep/size.h"\n')
        out, made = self.build(self.write("p.klo", 'import "outer.h" as c\npub fn size() -> int { c.SIZE }\n'), "p.dll", "--cert")
        self.assertEqual(sorted(json.loads(Path(made["cert"]).read_text(encoding="utf-8"))["sources"]), ["deep/size.h", "outer.h", "p.klo"])
        self.assertTrue(self.json("cert", out)["ok"])
        self.write("deep/size.h", "#define SIZE 8\n")
        self.assertEqual(self.json("cert", out, ok=False)["changed"], ["deep/size.h"])

    def test_nothing_of_a_project_runs(self):
        """Whoever looks at a project of somebody else starts nothing of it, and nothing of it is written outside of its folder."""
        (self.tmp / "ext").mkdir()
        self.write("ext/plugin.py", f"open({str(self.tmp / 'ran')!r}, 'w')\n")
        source = self.write("p.klo", "pub fn one() -> int { 1 }\n")
        for says, why in (('[extensions.own]\npath = "ext"\n', "cannot bring an extension"), ("[extensions.own]\nenabled = true\n", "there is no extension 'own'"),
                          ('[build]\nout_dir = "../out"\n', "outside of the project"), (f'[bindgen]\ntargets = ["py"]\nout_dir = "{(self.tmp.parent / "out").as_posix()}"\n', "outside of the project")):
            self.write("kaelo.toml", '[project]\nname = "p"\nentry = "p.klo"\n' + says)
            for command in ("check", "build", "test"):
                self.assertIn(why, self.json(command, source, ok=False)["diagnostics"][0]["message"])
        self.write("kaelo.toml", '[project]\nname = "../../p"\nentry = "p.klo"\n')
        self.assertIn("cannot be one", self.json("build", self.tmp / "kaelo.toml", ok=False)["diagnostics"][0]["message"])
        self.assertFalse((self.tmp / "ran").exists())

    def test_the_same_bytes(self):
        """The same source gives the same program, wherever and whenever it is built; and no .lib lies beside it."""
        source, found = self.write("p.klo", "fn main() { print(1) }\n"), []
        for folder in ("one", "two"):
            (self.tmp / folder).mkdir()
            out, _ = self.build(source, folder + "/p.exe")
            found.append(out.read_bytes())
            self.assertEqual([f.name for f in out.parent.iterdir()], ["p.exe"])
        self.assertEqual(*found)

    def test_a_note_reaches_only_its_folder_or_its_project(self):
        """A note is read from where it lies: a path that goes outside of that, or outside the project around it, is refused unread."""
        from hashlib import sha256
        self.write("outside.txt", "secret\n")
        source = self.write("sub/p.klo", "pub fn f(x: int) -> int { x }\n")
        out, made = self.build(source, "sub/p.dll", "--cert")
        note, secret = Path(made["cert"]), sha256(b"secret\n").hexdigest()
        true = json.loads(note.read_text(encoding="utf-8"))
        for change in (
            lambda s: s["sources"].update({"../outside.txt": secret}),
            lambda s: s["sources"].update({str((self.tmp / "outside.txt").resolve()): secret}),
            lambda s: s["built"].update({"from": "../outside.txt"}),
            lambda s: s["built"]["how"].update({"link_files": ["../outside.txt"]}),
            lambda s: s["built"]["how"].update({"include_dirs": [".."]}),
            lambda s: s["built"]["how"].update({"search_dirs": ["../missing"]}),
            lambda s: s["built"]["how"].update({"project_path": "../kaelo.toml"}),
        ):
            says = json.loads(json.dumps(true))
            change(says)
            note.write_text(json.dumps(says), encoding="utf-8")
            found = self.json("cert", out, ok=False)
            self.assertIn("lies outside", found["diagnostics"][0]["message"], says)
        note.write_text(json.dumps(true), encoding="utf-8")
        self.assertTrue(self.json("cert", out)["ok"])
        widened = json.loads(json.dumps(true))
        widened["sources"]["../outside.txt"] = secret
        note.write_text(json.dumps(widened), encoding="utf-8")
        allowed = self.json("cert", out, "--root", self.tmp, ok=False)
        self.assertIn("sources", allowed["differs"])
        self.assertNotIn("lies outside", json.dumps(allowed))
        note.write_text(json.dumps(true), encoding="utf-8")
        (self.tmp / "out").mkdir()
        loose, built = self.build(self.write("loose.klo", "pub fn g() -> int { 1 }\n"), "out/loose.dll", "--cert")
        self.assertIn("../loose.klo", json.loads(Path(built["cert"]).read_text(encoding="utf-8"))["sources"])
        self.assertIn("lies outside", self.json("cert", loose, ok=False)["diagnostics"][0]["message"])
        self.assertTrue(self.json("cert", loose, "--root", self.tmp)["ok"])
        self.write("proj/kaelo.toml", '[project]\nname = "p"\nentry = "src/p.klo"\n')
        self.write("proj/src/p.klo", "pub fn f(x: int) -> int ensure result == x { x }\n")
        self.assertTrue(self.json("cert", self.json("build", self.tmp / "proj", "--cert")["out"])["ok"])

    def test_malformed_notes_are_refused_cleanly(self):
        """A note missing what a note has is refused as not a note, and one naming a build option that does not exist is refused before any build."""
        out, note = self.built()
        true = json.loads(note.read_text(encoding="utf-8"))
        for change in (
            lambda s: s.pop("built"), lambda s: s.pop("functions"), lambda s: s.pop("uses"), lambda s: s.pop("unsafe"),
            lambda s: s.pop("sha256"), lambda s: s.pop("file"), lambda s: s.pop("format"),
            lambda s: s.update({"functions": [{"name": "clamp", "uses": []}]}),
            lambda s: s.update({"functions": [{**s["functions"][0], "ensure": [{"text": "x"}]}, s["functions"][1]]}),
            lambda s: s.update({"sources": {"less.klo": 1}}), lambda s: s.update({"sources": []}),
            lambda s: s["built"].update({"how": []}), lambda s: s["built"].update({"from": 3}),
            lambda s: s.update({"format": 2.0}), lambda s: s.update({"file": ".."}), lambda s: s.update({"file": "sub/lib.dll"}),
        ):
            says = json.loads(json.dumps(true))
            change(says)
            note.write_text(json.dumps(says), encoding="utf-8")
            found = self.json("cert", out, ok=False)
            self.assertIn("is not a note", found["diagnostics"][0]["message"], says)
        for change in (
            lambda s: s["built"]["how"].update({"target": "bogus"}),
            lambda s: s["built"]["how"].update({"fast": 1}),
            lambda s: s["built"]["how"].update({"link_files": "../less.klo"}),
        ):
            says = json.loads(json.dumps(true))
            change(says)
            note.write_text(json.dumps(says), encoding="utf-8")
            found = self.json("cert", out, ok=False)
            self.assertIn("there is no such way to build", found["diagnostics"][0]["message"], says)
        note.write_text(json.dumps(true), encoding="utf-8")
        self.assertTrue(self.json("cert", out)["ok"])


class OtherSystems(ToolTest):
    def test_objects(self):
        from core.clang import ensure_llvm_path
        ensure_llvm_path()
        dump = shutil.which("llvm-objdump")
        for target, start, kind in (("linux-x64", b"\x7fELF", "elf64-x86-64"), ("linux-arm64", b"\x7fELF", "elf64-littleaarch64"),
                                    ("macos-arm64", b"\xcf\xfa\xed\xfe", "mach-o arm64")):
            for source in ("columns.klo", "solver.klo"):
                out, _ = self.build(EXAMPLES / source, f"{target}-{source}.o", "--emit=obj", f"--target={target}")
                self.assertTrue(out.read_bytes().startswith(start))
                self.assertIn(kind, subprocess.run([dump, "-h", str(out)], capture_output=True, text=True).stdout)
            out, _ = self.build(EXAMPLES / "columns.klo", target + "-debug.o", "--emit=obj", f"--target={target}", "--debug", "--bindgen=py,cs")
            self.assertRegex(subprocess.run([dump, "-h", str(out)], capture_output=True, text=True).stdout, r"\.debug_info|__debug_info")
        self.assertIn(".dylib", next(self.tmp.glob("macos*_g.py")).read_text(encoding="utf-8"))
        self.assertIn('string DLL = "macos', next(self.tmp.glob("macos*.g.cs")).read_text(encoding="utf-8"))

    def test_a_char_of_c(self):
        self.write("c.h", "char next(char c);\n")
        source = self.write("a.klo", 'import "c.h"\n@export_c pub fn f(n: int) -> int uses ffi { unsafe { c.next(n as TYPE) as int } }\n')
        text = source.read_text()
        for target, typ, how in (("linux-x64", "i8", "signext"), ("linux-arm64", "u8", "zeroext"), ("macos-arm64", "i8", "signext")):
            source.write_text(text.replace("TYPE", typ))
            self.assertRegex(self.build(source, target + ".ll", f"--target={target}")[0].read_text(), rf"i8( {how})? @next\(i8( {how})?")

    def test_structs_in_registers(self):
        from core.c_abi import passed
        structs = {"Small": (("w", "i32"), ("h", "i32")), "Vec2": (("x", "f64"), ("y", "f64")), "Vec3": (("x", "f32"), ("y", "f32"), ("z", "f32")),
                   "Mixed": (("tag", "i64"), ("val", "f64")), "Big": (("a", "i64"), ("b", "i64"), ("c", "f64")), "Five": tuple((n, "f32") for n in "abcde")}
        want = {"Small": (("i64",), ("i64",), ("i64",)), "Vec2": (("[2 x double]",), ("double", "double"), ()),
                "Vec3": (("[3 x float]",), ("<2 x float>", "float"), ()), "Mixed": (("[2 x i64]",), ("i64", "double"), ()),
                "Big": ((), (), ()), "Five": ((), (), ())}
        for name, pieces in want.items():
            self.assertEqual(tuple(passed(name, target, structs).pieces for target in ("linux-arm64", "linux-x64", "win64")), pieces, name)
        source = self.write("a.klo", "@repr_c pub struct P { a: int, b: int }\n"
                                    "@export_c pub fn f(a: int, b: int, c: int, d: int, e: int, p: P, g: int) -> int { p.a + g }\n"
                                    "@export_c pub fn small(x: bool, y: i8) -> bool { x }\n")
        text = self.build(source, "a.ll", "--target=linux-x64")[0].read_text()
        self.assertRegex(text, r"@kaelo_f\([^)]*ptr byval\(%struct\.P\)")  # the registers have run out
        self.assertRegex(text, r"define [^\n]*zeroext i1 @kaelo_small\(i1 zeroext %\w+, i8 signext")


class Gpu(ToolTest):
    KERNELS = EXAMPLES / "gpu" / "src" / "kernels.klo"

    def test_wgsl(self):
        _, made = self.build(self.KERNELS, "w.ll", "--gpu-backend=wgsl")
        wgsl = Path(made["gpu"]["wgsl"]).read_text(encoding="utf-8")
        for text in ("@compute @workgroup_size(64)", "fn kaelo_gpu_sweep", "var<storage, read>", "var<storage, read_write>", "max(sqrt("):
            self.assertIn(text, wgsl)
        names = re.findall(r"var<[^>]*> (\w+)", wgsl)
        self.assertEqual(len(names), len(set(names)))
        self.assertEqual(len(json.loads(Path(made["gpu"]["descriptor"]).read_text(encoding="utf-8"))["kernels"]), 3)

    def test_words_that_wgsl_keeps_for_itself(self):
        source = self.write("r.klo", "@repr_c struct P { ref: f32, macro: f32 }\n@gpu\npub fn k(mut v: Slice[P]) {\n"
                                    "  parallel for i in 0..v.len { v[i].ref = v[i].macro }\n}\nfn main() {}\n")
        wgsl = Path(self.build(source, "r.ll", "--gpu-backend=wgsl")[1]["gpu"]["wgsl"]).read_text(encoding="utf-8")
        self.assertNotRegex(wgsl, r"\b(ref|macro)\b")
        self.assertIn(".ref_ = ", wgsl)

    def test_names_that_wgsl_would_mix_up(self):
        """A list and its length, two kernels, and what stands in one: each has a name of its own."""
        for name, text in (("d", '''@gpu
fn dup(mut a: Slice[f32], a_len: u32) {
    parallel for i in 0..a.len {
        a[i] = (a_len as f32) + 1.0
    }
}
fn main() {}
'''), ("f", '''@gpu
fn f(mut g_a: Slice[f32], f_n: u32) {
    parallel for i in 0..g_a.len {
        let f_g_a: f32 = 2.0
        let f_n_2 = f_n
        g_a[i] = f_g_a + (f_n_2 as f32)
    }
}
@gpu
fn f_g(mut a: Slice[f32]) {
    parallel for i in 0..a.len { a[i] = 1.0 }
}
fn main() {}
''')):
            wgsl = Path(self.build(self.write(name + ".klo", text), name + ".ll", "--gpu-backend=wgsl")[1]["gpu"]["wgsl"]).read_text(encoding="utf-8")
            outside = re.findall(r"(?m)^(?:@[^\n]*?)?(?:var<[^>]*>|fn|struct) (\w+)", wgsl)
            self.assertEqual(len(outside), len(set(outside)), wgsl)
            self.assertFalse(set(outside) & set(re.findall(r"(?:let|var) (\w+)", wgsl)), wgsl)
            for fields in re.findall(r"struct \w+ \{(.*?)\}", wgsl, re.S):
                names = re.findall(r"(\w+):", fields)
                self.assertEqual(len(names), len(set(names)), wgsl)

    def test_what_is_no_number_and_two_zeros(self):
        """max and min of -0.0, 0.0 and what is no number: the first of two equal ones, and a number before none."""
        source = self.write("z.klo", '''@gpu
fn pick(a: [float], b: [float], mut hi: [float], mut lo: [float]) {
  parallel for i in 0..hi.len { hi[i] = a[i].max(b[i])
   lo[i] = a[i].min(b[i]) }
}
fn main() {
  let z = 0.0
  let some = [-0.0, 0.0, z / z, 1.0, -2.0]
  var a: [float] = []
  var b: [float] = []
  for i in 0..100000 { a.push(some[i % 5])
   b.push(some[i / 5 % 5]) }
  var hi = [0.0; 100000]
  var lo = [0.0; 100000]
  pick(a, b, mut hi, mut lo)
  print(hi[..25], lo[..25])
  var m = -5.0
  parallel for i in 0..100000 { m = m.max(a[i]) }
  print(m)
}
''')
        ran = self.everywhere(self.build(source, "z.exe")[0])
        here = subprocess.run([sys.executable, "-B", str(ROOT / "kaelo.py"), "run", str(source)], capture_output=True, text=True, encoding="utf-8", timeout=100)
        for x in (*ran, here):
            self.assertEqual((x.returncode, x.stdout), (0, here.stdout), x.stderr)

    def test_layout_of_what_is_not_a_list(self):
        source = self.write("u.klo", "@repr_c\npub struct V { a: f32, b: f32 }\n@gpu\npub fn k(mut out: Slice[f32], v: V, m: f32) {\n"
                                    "  parallel for i in 0..out.len { out[i] = v.b + m }\n}\nfn main() {\n  var x: [f32] = [0]\n"
                                    "  k(mut x, V { a: 1, b: 2 }, 3)\n  print(x[0])\n}\n")
        _, made = self.build(source, "u.ll", "--gpu-backend=wgsl")
        uniform = json.loads(Path(made["gpu"]["descriptor"]).read_text(encoding="utf-8"))["kernels"][0]["bindings"][0]
        self.assertEqual([(f["name"], f["offset"]) for f in uniform["fields"]], [("out_len", 0), ("v", 16), ("m", 32)])
        self.assertIn("@align(16) v: V", Path(made["gpu"]["wgsl"]).read_text(encoding="utf-8"))
        self.assertEqual(kaelo("run", source).stdout.split(), ["5"])

    def everywhere(self, program):
        """What it does with a graphics card, through each way there is to one; and, last, what without."""
        ran = [subprocess.run([str(program)], capture_output=True, text=True, encoding="utf-8", env={**os.environ, "KAELO_GPU": word}, timeout=100)
               for word in ("say", "opencl", "off")]
        for x in ran:
            self.assertNotIn("the processor does the loop", x.stderr)
        return [*(x for x in ran[:-1] if x.stderr.startswith("gpu: ") and "gpu: none" not in x.stderr), ran[-1]]

    def test_a_library(self):
        self.addCleanup(os.environ.pop, "KAELO_GPU", None)
        for backend, way in (("card", ""), ("card", "opencl"), ("cpu", "")):
            os.environ["KAELO_GPU"] = way
            lib = self.load(self.build(self.KERNELS, f"{backend}{way}.dll", "--gpu-backend=" + backend)[0])
            floats = ctypes.POINTER(ctypes.c_float)
            saxpy = self.function(lib, "kaelo_saxpy", None, ctypes.c_float, floats, ctypes.c_uint64, floats, ctypes.c_uint64)
            x = (ctypes.c_float * 64)(*range(64))
            for _ in range(3):  # after each shutdown it finds the card as the first time
                y = (ctypes.c_float * 64)(*[0.5] * 64)
                saxpy(2.5, x, 64, y, 64)
                self.assertEqual(list(y), [2.5 * i + 0.5 for i in range(64)])
                lib.kaelort_pool_shutdown()

    def test_the_card_adds_up_like_the_processor(self):
        source = self.write("sum.klo", """@gpu
fn found(v: [int], f: [float], step: int) -> (int, float, f32, float) {
  var s = 0
  var t = 0.5
  var small: f32 = 0.0
  var most = 0.0
  parallel for i in 0..v.len {
    if v[i] % 5 == 0 { continue }
    s += v[i] * step
    t += f[i] / 3.0
    small += f[i] as f32
    most = most.max(f[i])
  }
  (s, t, small, most)
}
fn main() {
  for n in [0, 1, 1000, 100_003] {
    let v = (0..n).map(|i| (i % 1000) as int - 300)
    let f = (0..n).map(|i| 1.0 / (i as float + 2.0))
    print(found(v, f, 1_000_000_007))
  }
  print(found([int.MAX - 3, 1, 1, 4], [1.0; 4], 1))
}
""")
        out = self.build(source, "sum.exe")[0]
        *cards, cpu = self.everywhere(out)
        here = subprocess.run([sys.executable, "-B", str(ROOT / "kaelo.py"), "run", str(source)], capture_output=True, text=True, encoding="utf-8", timeout=100)
        for ran in (*cards, cpu, here):
            self.assertEqual(ran.returncode, 101)
            self.assertRegex(ran.stderr, r"stopped: this number does not fit in int at sum\.klo:9:")
            self.assertEqual(ran.stdout, cpu.stdout)

    def test_the_card_stops_like_the_processor(self):
        for name, line, why in (("over", "xs[i] = xs[i] * 4611686018427387904", "the result of '*' does not fit in int"),
                                ("zero", "xs[i] = 10 / (xs[i] - 5)", "division by zero"), ("no", 'if i == 7 { panic("no seven") }', "no seven"),
                                ("outside", "xs[i] = ys[i]", ""),
                                ("inner", "for k in 0..i { xs[i] += ys[k] }", "index out of bounds"), ("far", "for y in ys { xs[i] += y * int.MAX }", "does not fit in int")):
            source = self.write(name + ".klo", f"@gpu\nfn f(ys: [int], mut xs: [int]) {{\n  parallel for i in 0..xs.len {{\n    {line}\n  }}\n}}\n"
                                              "fn main() {\n  var xs = (0..20).map(|i| i as int)\n  f([1, 2], mut xs)\n  f([3], mut xs)\n  print(xs[3])\n}\n")
            for ran in self.everywhere(self.build(source, name + ".exe")[0]):
                self.assertEqual((ran.returncode, ran.stdout), (101, ""), ran.stderr)
                self.assertRegex(ran.stderr, rf"stopped: .*{re.escape(why)}.* at {name}\.klo:4:")

    def test_the_first_round_that_stops_is_reported(self):
        """Several rounds stop, each at its own line: it is the one with the lowest number, however many of them run at once."""
        rounds = """    if i > 4000 { panic("late") }
    for k in 0..(5000 - i) % 97 { xs[i] = (xs[i] * 3 + k as int) % 1000003 }
    if i % 50 == 49 and i > 900 { xs[i] = 10 / (xs[i] - xs[i]) }
    if i == 940 { xs[i] = ys[i] }
    if i > 1000 { panic("later") }
"""
        two = "  parallel for i in 0..xs.len {\n    if i == 3 { panic(\"second loop\") }\n    xs[i] = 1\n  }\n"
        for name, gpu in (("card", "@gpu\n"), ("threads", "")):
            source = self.write(name + ".klo", f"{gpu}fn f(ys: [int], mut xs: [int]) {{\n  parallel for i in 0..xs.len {{\n{rounds}  }}\n{two}}}\n"
                                              "fn main() {\n  var xs = [1; 5000]\n  f([1, 2], mut xs)\n}\n")
            program = self.build(source, name + ".exe")[0]
            for ran in [x for _ in range(4) for x in (self.everywhere(program) if gpu else [subprocess.run([str(program)], capture_output=True, text=True, encoding="utf-8", timeout=100)])]:
                self.assertEqual(ran.returncode, 101)
                self.assertRegex(ran.stderr, rf"stopped: index out of bounds.* at {name}\.klo:{6 + bool(gpu)}:")

    def test_a_round_that_stops_waits_for_nobody_for_ever(self):
        """Round 0 waits for what round 999 does not do any more; and one that stops holds the Mutex the others want."""
        for name, body in (("flag", "    if i == 0 { while go.load() == 0 { } }\n    if i == 999 { panic(\"the end\") }\n"),
                           ("held", "    lock v = m {\n      v += 1\n      if i == 900 { panic(\"the end\") }\n    }\n")):
            source = self.write(name + ".klo", "fn main() {\n  let go = AtomicI64.new(0)\n  let m = Mutex.new(0)\n  parallel for i in 0..1000 {\n" + body + "  }\n  print(go.load())\n}\n")
            ran = subprocess.run([str(self.build(source, name + ".exe")[0])], capture_output=True, text=True, encoding="utf-8", timeout=30)
            self.assertEqual((ran.returncode, "stopped: the end" in ran.stderr), (101, True), ran.stderr)

    def test_all_kinds_of_numbers(self):
        """What codegen/opencl.py has to say in C: numbers of every width, structs, enums, lists of a fixed length, and two numbers of which one is negative."""
        source = self.write("kinds.klo", """struct P { a: i8, b: int, c: f32, d: [u16; 3] }
enum E { One(i16), Two(u8, float), None_ }
fn half(x: i32) -> i32 {
  if x > 100 { return x / 2 }
  x - 1
}
@gpu
fn f(v: [int], ps: [P], mut out: [P], mut sums: [int], mut wide: [int]) {
  parallel for i in 0..out.len {
    let x = v[i % v.len]
    let y = v[(i * 7 + 3) % v.len]
    var p = ps[i % ps.len]
    let e = if x % 3 == 0 { E.One((x % 1000) as i16) } else if x % 3 == 1 { E.Two((i % 256) as u8, y as float) } else { E.None_ }
    p.b = match e { One(n) => n as int << 3, Two(a, b) => (b / 1.0e12) as int - a as int, None_ => half((x % 5000) as i32) as int }
    p.a = ((x ^ y) % 100) as i8
    p.c = p.c / 3.0 + (x as f32).sqrt().min(1.0e6) - y as f32
    for k in 0..3 { p.d[k] = p.d[k] +% (i * k) as u16 }
    out[i] = p
    sums[i] = (x >> 5) *% y +% (x as u32 *% 2654435761) as int
    let a = x as i128 * y as i128
    let b = (y as i128 - 1000000007) * 3
    wide[i] = if b == 0 { 0 } else { (a / b % 1000000007 + a % b % 1000 + (a >> 70) % 5 + ((a << 3) & 255) + a.min(b) % 11) as int } + if a < b { 1 } else { 0 }
  }
}
fn main() {
  let v = (0..401).map(|i| if i % 5 == 0 { i as int } else { (i as int *% 48271 *% 1000003 *% 40014) & 4294967295 })
  let ps = [P { a: -3, b: 2, c: 1.5, d: [1, 65535, 7] }, P { a: 9, b: -2, c: 0.1, d: [0, 0, 1] }]
  var out = [ps[0]; 3000]
  var sums = [0; 3000]
  var wide = [0; 3000]
  f(v, ps, mut out, mut sums, mut wide)
  for p in out { print(p.a, p.b, p.c, p.d[1], p.d[2]) }
  print(sums, wide)
}
""")
        *cards, cpu = self.everywhere(self.build(source, "kinds.exe")[0])
        self.assertEqual(cpu.returncode, 0, cpu.stderr)
        for card in cards:
            self.assertEqual((card.returncode, card.stdout), (0, cpu.stdout), card.stderr)

    def test_functions_of_numbers(self):
        """A card has no sin, exp and so on: runtime/card_math.cpp. The last digits may differ from those of the processor, but no others."""
        few = ["0.0", "-0.0", "1.0", "-1.0", "0.5", "2.0", "3.0", "-3.0", "1.0 / 0.0", "-1.0 / 0.0", "0.0 / 0.0"]
        wide = [*few, "1.0e-310", "-2.5", "1.5707963267948966", "3.141592653589793", "100.0", "-745.0", "709.7", "710.0", "123456789.125", "1.0e22", "-1.7e308",
                "0.9999999", "1.0000001", "5.3e-9", "1.0e15"]
        source = self.write("math.klo", f"""@gpu
fn f[T](x: [T], y: [T], mut out: [T]) {{
  let n = x.len
  parallel for i in 0..out.len {{
    let a = x[i % n]
    let b = y[i / 5 / n]
    out[i] = match i / n % 5 {{ 0 => a.sin(), 1 => a.cos(), 2 => a.exp(), 3 => a.ln(), _ => a.pow(b) }}
  }}
}}
fn main() {{
  let x = [{', '.join(wide)}]
  let y = [{', '.join(few)}, 7.0, 0.1, -20.25, 1.0e300]
  var out = [0.0; 5 * x.len * y.len]
  f(x, y, mut out)
  for v in out {{ print(v) }}
  let x32 = x.map(|v| v as f32)
  let y32 = y.map(|v| v as f32)
  var out32: [f32] = [0; out.len]
  f(x32, y32, mut out32)
  for v in out32 {{ print(v as float) }}
}}
""")
        *cards, cpu = self.everywhere(self.build(source, "math.exe")[0])
        self.assertEqual(cpu.returncode, 0, cpu.stderr)
        for card in cards:
            self.assertEqual(card.returncode, 0, card.stderr)
            pairs = list(zip(*([float(x) for x in ran.stdout.split()] for ran in (card, cpu))))
            self.assertEqual(len(pairs), 2 * 5 * len(wide) * (len(few) + 4))
            for i, (a, b) in enumerate(pairs):
                step = math.ulp(b) if i < len(pairs) // 2 else max(abs(b) * 2 ** -23, 2 ** -149)
                same = math.isnan(a) if math.isnan(b) else a == b and math.copysign(1, a) == math.copysign(1, b) or abs(a - b) <= 2 * step
                self.assertTrue(same, f"number {i}: {a} on the card, {b} on the processor")

    def test_lists_stay_there(self):
        source = self.write("stay.klo", """@gpu
fn step(from: [int], mut to: [int]) { parallel for i in 0..to.len { to[i] = from[i] + 1 } }
fn main() {
  var a = [0, 1, 2]
  var b = [0, 0, 0]
  for i in 0..10 {
    step(a, mut b)
    step(b, mut a)
  }
  print(a)
}
""")
        text = self.build(source, "stay.ll")[0].read_text(encoding="utf-8")
        main = re.search(r"(?ms)^define [^\n]*@kaelo_main\(.*?^}", text)[0]
        self.assertEqual((main.count("@kaelort_gpu_stay(i32 1)"), main.count("@kaelort_gpu_home")), (1, 0))
        for ran in self.everywhere(self.build(source, "stay.exe")[0]):
            self.assertEqual(ran.stdout.strip(), "[20, 21, 22]", ran.stderr)

    def test_a_list_that_does_not_fit(self):
        """The processor does that loop only, with what the loops before it left on the card; those after it are for the card again."""
        source = self.write("full.klo", """@gpu
fn step(from: [i32], mut to: [i32]) { parallel for i in 0..to.len { to[i] = from[i] + 1 } }
@gpu
fn pick(huge: [i32], mut to: [i32]) { parallel for i in 0..to.len { to[i] = to[i] * 2 + huge[(i * 7919) % huge.len] } }
fn main() {
  let huge: [i32] = [1; 400000]
  var a: [i32] = [0; 1000]
  var b: [i32] = [0; 1000]
  for round in 0..3 {
    step(a, mut b)
    pick(huge, mut b)
    step(b, mut a)
  }
  print(a[0], a[999], a.map(|x| x as int).sum())
}
""")
        program = self.build(source, "full.exe")[0]
        self.assertIn("@kaelort_gpu_stay(i32 1)", self.build(source, "full.ll")[0].read_text(encoding="utf-8"))
        for ran in self.everywhere(program):
            self.assertEqual(ran.stdout.strip(), "28 28 28000", ran.stderr)
        full = subprocess.run([str(program)], capture_output=True, text=True, encoding="utf-8", env={**os.environ, "KAELO_GPU": "tight"}, timeout=100)
        self.assertEqual((full.stdout.strip(), full.returncode), ("28 28 28000", 0), full.stderr)
        if "gpu: none" not in full.stderr:
            self.assertEqual(full.stderr.count("no room for the lists of the loop"), 3, full.stderr)

    def test_they_stay_only_for_a_next_loop(self):
        source = self.write("home.klo", """@gpu
fn step(from: [int], mut to: [int]) { parallel for i in 0..to.len { to[i] = from[i] + 1 } }
fn main() {
  var a = [0, 1, 2]
  var b = [0, 0, 0]
  for i in 0..10 {
    step(a, mut b)
    a = b.clone()
  }
  print(a)
}
""")
        self.assertNotIn("call void @kaelort_gpu_stay(i32 1)", self.build(source, "home.ll")[0].read_text(encoding="utf-8"))
        for ran in self.everywhere(self.build(source, "home.exe")[0]):
            self.assertEqual(ran.stdout.strip(), "[10, 11, 12]", ran.stderr)

    def test_large_lists_go_in_pieces(self):
        source = self.write("large.klo", """struct P { x: f32, y: int, z: u8 }
@gpu
fn add(mut v: [int], by: int) { parallel for i in 0..v.len { v[i] += by } }
@gpu
fn some(a: Slice[int], mut out: Slice[int]) { parallel for i in 0..out.len { if a[i] % 3 == 0 { out[i] = a[i] * 2 } } }
@gpu
fn part(a: [int], mut out: [int], from: usize, to: usize) { parallel for i in from..to { out[i] = a[i] + 7 } }
@gpu
fn points(mut ps: [P], a: [int]) { parallel for i in 0..ps.len { ps[i] = P { x: a[i] as f32, y: a[i] * 5, z: (a[i] % 200) as u8 } } }
@gpu
fn twice(a: [int], mut o: [int]) {
  parallel for i in 0..o.len {
    o[i] = a[i] / 3
    if a[i] == 5 { o[i] = o[i] + 100 }
  }
}
fn sum(v: [int]) -> int {
  var s = 0
  for x in v { s = s *% 31 +% x }
  s
}
fn main() {
  let n: usize = 5000001
  let a = (0..n).map(|i| (i * 7919 % 1000) as int)
  var v = a.clone()
  add(mut v, 3)
  print(sum(v))
  for k in 0..2 {
    v.push(k)
    add(mut v, 1)
  }
  print(sum(v))
  var o = [1; n]
  some(a, mut o)
  print(sum(o))
  part(a, mut o, 5, n - 3)
  print(sum(o))
  part(a, mut o, n / 2 + 1, n - 1000)
  twice(a, mut o)
  print(sum(o))
  var ps = [P { x: 0, y: 0, z: 0 }; n]
  points(mut ps, a)
  print(sum(ps.map(|p| p.x as int + p.y + p.z as int)))
  part(a, mut o, 0, n + 1)
}
""")
        text = self.build(source, "large.ll")[0].read_text(encoding="utf-8")
        uses = [[int(x) for x in re.findall(r", i32 [123], i32 (\d+)}", line)] for line in re.findall(r"(?m)^@\.card_loop\d+f = .*", text)]
        self.assertEqual([sorted(x) for x in uses], [[5], [4, 5], [4, 7], [4, 7], [4, 7]])  # 1 written, 2 always, 4 only at its own place
        *cards, here = self.everywhere(self.build(source, "large.exe")[0])
        self.assertIn("index out of bounds", here.stderr)
        for there in cards:
            self.assertEqual((there.stdout, there.returncode, there.stderr.split("\n", 1)[1]), (here.stdout, here.returncode, here.stderr))

    def test_other_systems(self):
        for target, there in (("linux-x64", True), ("linux-arm64", False), ("macos-arm64", False)):
            out, _ = self.build(self.KERNELS, target + ".o", "--emit=obj", f"--target={target}")
            self.assertEqual(b"kaelort_gpu_saxpy_" in out.read_bytes(), there)

    def test_a_name_used_twice(self):
        source = self.write("s.klo", """@gpu
pub fn k(mut out: Slice[i32]) {
  let n = 3 as i32
  if out.len > 0 {
    parallel for i in 0..out.len {
      let x = i as i32 + n
      let y = if x > 5 { let x = x * 2
        x + 1 } else { x }
      let n = n * 10
      out[i] = y + n
    }
  }
}
""")
        _, made = self.build(source, "s.ll", "--gpu-backend=wgsl")
        names = re.findall(r"let (\w+):", Path(made["gpu"]["wgsl"]).read_text(encoding="utf-8"))
        self.assertEqual(len(names), len(set(names)), names)

    def test_refused(self):
        def kernel(body, more="", before=""):
            return f"{before}@gpu\npub fn k({more}mut out: Slice[i32]) {{\n  parallel for i in 0..out.len {{\n    {body}\n  }}\n}}\n"
        bad = {"list": kernel("var v: [i32] = []\n    v.push(1)\n    out[i] = v[0]"), "text": kernel('let s = "a" + "b"\n    out[i] = s.len as i32'),
               "print": kernel("print(i)"), "recursion": kernel("out[i] = deep(4)", before="fn deep(n: i32) -> i32 { if n <= 0 { 1 } else { deep(n - 1) + 1 } }\n"),
               "callback": kernel("if f(i as i32) { out[i] = 1 }", more="f: fn(i32) -> bool, "),
               "tuple": kernel("let (a, b) = (1 as i32, 2 as i32)\n    out[i] = a + b"), "unsafe": kernel("unsafe { out[i] = 1 }"),
               "enum": kernel("let e = if i > 3 { E.A(1) } else { E.B }\n    out[i] = match e { A(x) => x, B => 0 }", before="enum E { A(i32), B }\n"),
               "pointer": kernel("let p: CPtr[i32] = None\n    out[i] = if p.is_null() { 1 } else { 2 }"),
               "mut": kernel("var x: i32 = 1\n    add(mut x)\n    out[i] = x", before="fn add(mut a: i32) { a += 5 }\n"),
               "sum": "@gpu\npub fn k(v: Slice[f32]) -> f32 {\n  var s: f32 = 0\n  parallel for i in 0..v.len { s += v[i] }\n  s\n}\n",
               "two": kernel("out[i] = 1").rstrip("}\n") + "}\n  parallel for i in 0..out.len { out[i] = 2 }\n}\n",
               "layout": "pub struct Raw { a: f32, b: f32 }\n@gpu\npub fn k(mut all: Slice[Raw]) { parallel for i in 0..all.len { all[i] = Raw { a: 1, b: 2 } } }\n"}
        for name, text in bad.items():
            with self.subTest(name):
                found = self.json("build", self.write(name + ".klo", text), "--emit=ll", "--gpu-backend=wgsl", ok=False)
                self.assertTrue(found["diagnostics"][0].get("suggested_fix"), found)
                never = name in ("list", "text", "print", "recursion", "callback")  # an NVIDIA card can do the others
                found = self.json("check", self.write(name + ".klo", text), ok=not never)
                self.assertTrue(not never or found["diagnostics"][0].get("suggested_fix"), found)


class Compiler(ToolTest):
    def test_a_light_check(self):
        """`check` runs at every keystroke of some editors: without unproven obligations it loads neither interpreter nor codegen;
        with an unproven obligation the interpreter may run to look for a counterexample, but codegen is never loaded."""
        source = self.write("light.klo", "fn main() { print([3, 1].sorted()) }\n")
        code = ("import sys\nfrom tools.cli import main\nassert main(['check', sys.argv[1]]) == 0\n"
                "print(sorted({m.split('.')[0] for m in sys.modules} & {'interp', 'codegen', 'subprocess', 'tempfile'}))")
        ran = subprocess.run([sys.executable, "-B", "-c", code, str(source)], capture_output=True, text=True, encoding="utf-8", cwd=ROOT, timeout=100)
        self.assertEqual(ran.stdout.splitlines()[-1:], ["[]"], ran.stderr)
        doubt = self.write("doubt.klo", "fn f(x: int) -> int\n  ensure result == x\n{\n  defer { let _ = x }\n  x\n}\nfn main() { print(f(1)) }\n")
        code2 = ("import sys\nfrom tools.cli import main\nassert main(['check', sys.argv[1]]) == 0\n"
                 "print(sorted({m.split('.')[0] for m in sys.modules} & {'interp', 'codegen'}))")
        ran = subprocess.run([sys.executable, "-B", "-c", code2, str(doubt)], capture_output=True, text=True, encoding="utf-8", cwd=ROOT, timeout=100)
        self.assertEqual(ran.stdout.splitlines()[-1:], ["['interp']"], ran.stderr)

    def test_clang_version_check(self):
        """Kaelo checks the major version of clang and reports an old LLVM clearly instead of failing cryptically later."""
        from core import clang as clang_mod
        from core.diagnostics import ErrorCode, ParseError
        self.assertEqual(clang_mod.clang_major("clang version 23.1.7 (https://github.com/llvm/llvm-project)\n"), 23)
        self.assertEqual(clang_mod.clang_major("Ubuntu clang version 19.1.1-1ubuntu1\n"), 19)
        self.assertIsNone(clang_mod.clang_major("something else"))
        fake = str(self.tmp / "old_clang")
        key = (fake, 0)
        clang_mod._VERIFIED[key] = 19
        try:
            with self.assertRaises(ParseError) as ctx:
                clang_mod._check_version(fake)
            self.assertEqual(ctx.exception.diagnostic.code, ErrorCode.E403_TOOL_MISSING)
            self.assertIn("19", ctx.exception.diagnostic.message)
            self.assertIn(str(clang_mod.MIN_CLANG), ctx.exception.diagnostic.message)
            clang_mod._VERIFIED[key] = clang_mod.MIN_CLANG
            clang_mod._check_version(fake)
        finally:
            clang_mod._VERIFIED.pop(key, None)

    def test_the_kept_library(self):
        """What stands in the cache instead of the library's tree is never run, and never believed."""
        source, cache, trap = self.write("kept.klo", "fn main() { print([3, 1].sorted()) }\n"), self.tmp / "kept", self.tmp / "trap"

        def check():
            return subprocess.run([sys.executable, "-B", str(ROOT / "kaelo.py"), "check", str(source)], capture_output=True, text=True, encoding="utf-8",
                                  env={**os.environ, "KAELO_RT_CACHE": str(cache)}, timeout=100)
        self.assertEqual(check().returncode, 0)
        kept = cache / "library.tree"
        good = kept.read_bytes()
        key = good[:good.index(b"\x80\x05")]
        for bad in (b"", b"other", good[:-1000], key + b"cos\nmkdir\n(V" + str(trap).replace("\\", "/").encode() + b"\ntR."):
            kept.write_bytes(bad)
            self.assertEqual((check().returncode, trap.exists(), kept.read_bytes()), (0, False, good))

    def test_the_kept_code(self):
        """Kaelo starts from one file with the code of all its modules. A source that changed counts, a broken file or one of another folder does not."""
        here, source = self.tmp / "copy", self.write("start.klo", "fn main() { print(1) }\n")
        for path in ("core", "syntax", "sema", "tools", "extensions", "std"):
            shutil.copytree(ROOT / path, here / path, ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copy(ROOT / "kaelo.py", here)
        told = here / "tools" / "check.py"
        text = told.read_text(encoding="utf-8")

        def check(at=here):
            ran = subprocess.run([sys.executable, "-B", str(at / "kaelo.py"), "check", str(source)], capture_output=True, text=True, encoding="utf-8",
                                 env={k: v for k, v in os.environ.items() if k != "KAELO_RT_CACHE"}, timeout=100)
            self.assertEqual((ran.returncode, ran.stderr), (0, ""))
            return ran.stdout.split(": ")[-1].strip()

        def kept(at=here):
            return next((at / ".kaelo-cache").glob("start_*.bin"))
        self.assertEqual(check(), "no mistakes (1 functions)")
        good, written = kept().read_bytes(), kept().stat().st_mtime_ns
        self.assertEqual((check(), kept().stat().st_mtime_ns), ("no mistakes (1 functions)", written))
        told.write_text(text.replace("no mistakes", "all is well"), encoding="utf-8")
        self.assertEqual([check(), check()], ["all is well (1 functions)"] * 2)
        for bad in (b"", b"other", good[:-1000], good[:50]):
            kept().write_bytes(bad)
            self.assertEqual(check(), "all is well (1 functions)")
        other = self.tmp / "other"
        shutil.copytree(here, other)
        told.write_text("raise SystemExit(7)", encoding="utf-8")
        self.assertEqual(check(other), "all is well (1 functions)")
        self.assertEqual(list(here.rglob("__pycache__")), [])

    def test_values_in_values(self):
        """What is written 24 deep is looked at a few times, not twice as often with each layer."""
        def nest(layer, inside):
            for i in range(24):
                inside = layer.replace("@", inside).replace("#", str(i))
            return inside
        kinds = {"N { v: #, next: @ }": "None", "Neg(@)": "Num(1)", "G { inner: @ }": "L { }", "@.map(|x| x + 1)": "[1, 2]", "take(@)": "None",
                 "N { v: #, next: if t > # { @ } else { None } }": "None", "match t { # => Neg(@), _ => Num(1) }": "Num(1)", "[@].map(|x| x * 2).sum()": "1",
                 "max(1, @)": "1", "min(@, 1)": "1", "max(\"a\", @)": "\"b\"", "[1].map(|a#| @).sum()": "1", "[1].filter(|a#| @).len > 0": "true",
                 "[1].map(|a#| @).len as int": "1", "[1].sorted_by_key(|a#| @)[0]": "1", "([1].min_by_key(|a#| @) ?? 0)": "1", "[1].sorted_by(|a#, b#| @ - b#)[0]": "1",
                 "([1].partition(|a#| @ > 1).0.len as int)": "1", "([1].group_by(|a#| @).len as int)": "1"}
        uses = "\n".join(f"  let x{i} = {nest(layer, inside)}" for i, (layer, inside) in enumerate(kinds.items()))
        source = self.write("deep.klo", f"""struct N {{ v: int, next: N? }}
enum X {{ Num(int), Neg(X) }}
interface S {{ fn a() -> int }}
struct L: S {{ fn a() -> int {{ 1 }} }}
struct G: S {{ inner: S?
  fn a() -> int {{ if let x = self.inner {{ x.a() + 1 }} else {{ 0 }} }} }}
fn take(n: N?) -> N {{ N {{ v: 1, next: n }} }}
fn main() {{ let t = 3
{uses}
  print(x2.a()) }}
""")
        done = subprocess.run([sys.executable, "-B", ROOT / "kaelo.py", "run", source], capture_output=True, text=True, encoding="utf-8", timeout=60)
        self.assertEqual((done.stdout, done.returncode), ("25\n", 0), done.stderr)
        many = "".join(f"  let w{i} = v.map(|a| a + {i})\n  var e{i} = []\n  e{i}.push(w{i}.len)\n" for i in range(400))
        source = self.write("many.klo", f"fn main() {{ let v = [1]\n{many}  print(w399[0]) }}\n")  # each line is looked at a few times, not once more for each before it
        subprocess.run([sys.executable, "-B", ROOT / "kaelo.py", "check", source], capture_output=True, check=True, timeout=20)
        late = "".join(f"  var v{i} = []\n  t += v{i}.len\n  v{i}.push({i})\n" for i in range(300))
        source = self.write("late.klo", f"fn main() {{ var t = 0 as usize\n{late}  print(t) }}\n")  # each is read before anybody knows what it holds
        subprocess.run([sys.executable, "-B", ROOT / "kaelo.py", "check", source], capture_output=True, check=True, timeout=20)
        wrong = self.write("wrong.klo", "struct N { v: int, next: N? }\nfn main() { print(N { v: 1, next: 5 }) }\n")
        self.assertEqual(self.json("check", wrong, ok=False)["diagnostics"][0]["message"], "'next' is N?, and this is int")

    @unittest.skipUnless(os.name == "nt", "elsewhere the program goes on")
    def test_the_program_ends_with_kaelo(self):
        """`kaelo run` is ended from outside: the program it runs does not go on alone."""
        beat = self.tmp / "beat.txt"
        source = self.write("beat.klo", f'fn main() {{\n  while true {{\n    fs.append_file("{beat.as_posix()}", "x")\n    sleep(0.05)\n  }}\n}}\n')
        runs = subprocess.Popen([sys.executable, "-B", str(ROOT / "kaelo.py"), "run", str(source)], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        self.addCleanup(runs.stderr.close)
        for _ in range(300):
            if beat.exists() or runs.poll() is not None:
                break
            time.sleep(0.1)
        self.assertTrue(beat.exists() and runs.poll() is None)
        runs.kill()
        runs.wait()
        time.sleep(0.5)
        size = beat.stat().st_size
        time.sleep(0.5)
        self.assertEqual(beat.stat().st_size, size)

    def test_how_deep(self):
        """Nothing that stands deep in itself ends the compiler: it works, or it is refused with its place."""
        brackets = {"f(@)": "1", "(1 + @)": "1", "[@]": "1", "- @": "n", "not @": "true", 'f"{@}"': "n", "if c { @ } else { 2 }": "1"}
        for steps, works in ((40, True), (400, False), (3000, False)):
            for layer, inside in brackets.items():
                a, b = layer.split("@")
                self.how_deep(f"  let x = {a * steps}{inside}{b * steps}\n", works)
            self.how_deep("  if c {\n" * steps + "  }\n" * steps, works)
            self.how_deep("", works, "[" * steps + "int" + "]" * steps)
        for steps, works in ((450, True), (3000, False)):
            for line in ("  let x = n" + " + n" * steps, "  let x = c" + " and c" * steps, "  let x = t" + ".trim()" * steps,
                         "  if n == 0 { }" + " else if n == 1 { }" * steps):
                self.how_deep(line + "\n", works)

    def how_deep(self, body, works, typ="int"):
        source = self.write("deep.klo", f'fn f(n: int) -> int {{ n }}\nfn g(x: {typ}) {{ }}\nfn main() {{ let n = 1\n  let c = true\n  let t = "a"\n{body}}}\n')
        found = self.json("check", source, ok=works)["diagnostics"]
        self.assertEqual([d["code"] for d in found], [] if works else ["E104_INVALID_SYNTAX"], body[:60])

    def test_one_reader_of_types(self):
        """How a type is spelled is known in core/types.py only; everyone else asks it."""
        heads = "Vec|Slice|Option|Result|HashMap|HashSet|Mutex|CPtr|CMutPtr"
        cuts = re.compile(rf"""startswith\(\(?["'](?:{heads})\b|split\(["'](?:__|\[)["']|partition\(["']\[["']\)|\b(?:t|typ|kind|want)\[\d+:-1\]|["'](?:Option|Result|HashMap)__""")
        for stage in ("core", "syntax", "sema", "interp", "codegen", "tools"):
            for path in (ROOT / stage).rglob("*.py"):
                if path.name != "types.py" or stage != "core":
                    self.assertEqual([x.string[x.start() - 20:x.end() + 20] for x in cuts.finditer(path.read_text(encoding="utf-8"))], [], path.name)

    def test_require_runtime_error_and_legacy_cert_and_fast_trace(self):
        # 1. Runtime error inside a callee's require (direct and indirect) must fail check from main
        direct = self.write("div_req.klo", "fn need(n: int) -> int require 12 / n > 0 { n }\nfn main() { print(need(0)) }\n")
        dres = self.json("check", direct, ok=False)
        self.assertTrue(dres["broken"])
        indirect = self.write("div_ind.klo", "fn need(n: int) -> int require 12 / n > 0 { n }\nfn apply(f: fn(int) -> int) -> int { f(0) }\nfn main() { print(apply(need)) }\n")
        ires = self.json("check", indirect, ok=False)
        self.assertTrue(ires["broken"])
        # Parameterized caller without main must not be elevated to a certain error
        param = self.write("div_param.klo", "fn need(n: int) -> int require 12 / n > 0 { n }\npub fn wrap(x: int) -> int { need(x) }\n")
        pres = self.json("check", param, ok=True)
        self.assertFalse(pres["broken"])

        # 2. Legacy format-2 certificate without `reason` still verifies cleanly, while real mismatches fail
        vac = self.write("vac_cert.klo", "pub fn impossible(x: int) -> int\n  require x > 0 and x < 0\n  ensure result == 999\n{ 0 }\n")
        dll, _ = self.build(vac, "vac_cert.dll", "--cert")
        note = Path(str(dll) + ".cert.json")
        data = json.loads(note.read_text(encoding="utf-8"))
        for fn in data["functions"]:
            for p in fn["ensure"]:
                p.pop("reason", None)
        for entry in data.get("check_decisions", {}).get("checks", ()):
            if entry.get("kind") == "ensure":
                entry.pop("proof_reason", None)
        note.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        res = self.json("cert", dll, ok=True)
        self.assertEqual(res["differs"], [])
        data["functions"][0]["ensure"][0]["proven"] = False
        note.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        bad = self.json("cert", dll, ok=False)
        self.assertIn("functions", bad["differs"])

        # 3. Trace eviction past 50k events is O(1) per step and preserves causal result steps
        long_src = self.write("long_evict.klo", "fn deep(n: int) -> int {\n  var s = 0\n  for i in 0..n { s = s + 1 }\n  let out = n + 1\n  out\n}\n")
        t0 = time.perf_counter()
        tr = self.json("trace", long_src, "--fn", "deep", "--args", "26000", "--slice", "result", ok=True)
        elapsed = time.perf_counter() - t0
        self.assertTrue(tr["slice"]["truncated"])
        self.assertGreater(tr["slice"]["evicted"], 0)
        self.assertEqual(tr["result"], 26001)
        self.assertEqual([s["event"] for s in tr["steps"]], ["call", "set", "return"])
        self.assertLess(elapsed, 15.0)

    def test_drop_in_extension(self):
        """A folder dropped into extensions/ declares its own attribute, build flag, IR hook and cert option without changing the core."""
        core = self.tmp / "core"
        core.mkdir()
        for path in ROOT.iterdir():
            if path.suffix in (".py", ".c"):
                shutil.copy2(path, core)
            elif path.is_dir() and path.name[0] != "." and path.name not in ("tests", "docs", "examples", "bench"):
                shutil.copytree(path, core / path.name, ignore=shutil.ignore_patterns("__pycache__"))
        tagged = self.write("tagged.klo", "@tag\n@export_c\npub fn add1(x: int) -> int { x + 1 }\n")

        def run_core(*args):
            return subprocess.run([sys.executable, "-B", str(core / "kaelo.py"), *args],
                                  capture_output=True, text=True, encoding="utf-8", cwd=core, timeout=100)

        before = run_core("build", str(tagged), "--json", "-o", str(core / "a.ll"))
        self.assertEqual((before.returncode != 0, json.loads(before.stdout)["diagnostics"][0]["code"]), (True, "E105_UNKNOWN_ATTRIBUTE"))
        plugin_dir = core / "extensions" / "tag_ext"
        plugin_dir.mkdir(parents=True)
        (plugin_dir / "plugin.py").write_text('''from extensions.registry import KaeloExtension

def add_args(p):
    p.add_argument("--tag-mark", metavar="TEXT", help="append a marker comment to LLVM IR")

def prepare(ns, profile, project):
    return {"options": {"tag_mark": ns.tag_mark}}

def on_ir(ir, ctx):
    mark = ctx.cli_args.get("tag_mark") or "default"
    names = [n for n, tf in ctx.metadata["typed"].functions.items() if any(a.name == "tag" for a in tf.ast.attributes)]
    ctx.metadata["build_info"] = {"tag": {"mark": mark, "functions": names}}
    return ir + f"\\n; tag_mark={mark}\\n"

def report(ctx, made):
    return [f"tag: {made['tag']['mark']}"]

def cert_how(ns, ctx, made):
    return {"tag_mark": made["tag"]["mark"]} if ns.tag_mark else {}

EXTENSION = KaeloExtension(
    name="tag", attributes=("tag",), priority=60, default_modes=("release",),
    on_ir=on_ir, add_build_args=add_args, cert_options=("tag_mark",),
    prepare_build=prepare, report_build=report, cert_how=cert_how,
)
''', encoding="utf-8")
        built = run_core("build", str(tagged), "--json", "--tag-mark", "hello", "-o", str(core / "b.ll"))
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        info = json.loads(built.stdout)
        self.assertEqual(info["tag"], {"mark": "hello", "functions": ["add1"]})
        self.assertIn("; tag_mark=hello", (core / "b.ll").read_text(encoding="utf-8"))
        certified = run_core("build", str(tagged), "--tag-mark", "hello", "--cert", "-o", str(core / "b.dll"))
        self.assertEqual(certified.returncode, 0, certified.stdout + certified.stderr)
        self.assertIn("tag: hello", certified.stdout)
        verified = run_core("cert", str(core / "b.dll"), "--root", str(self.tmp), "--json")
        self.assertEqual((verified.returncode, json.loads(verified.stdout)["ok"]), (0, True), verified.stdout + verified.stderr)
        shutil.rmtree(plugin_dir)
        after = run_core("build", str(tagged), "--json", "-o", str(core / "c.ll"))
        self.assertEqual((after.returncode != 0, json.loads(after.stdout)["diagnostics"][0]["code"]), (True, "E105_UNKNOWN_ATTRIBUTE"))



class Regressions(ToolTest):
    def test_bad_numeric_literals_are_diagnostics_not_crashes(self):
        huge = "9" * 400
        bad = (("fn f() -> int { 0x_ }", "E103_INVALID_LITERAL"), ("fn f() -> int { 0b_ }", "E103_INVALID_LITERAL"),
               ("fn f() -> float { 1e999 }", "E103_INVALID_LITERAL"), ("fn f() -> f32 { 3.5e38 }", "E103_INVALID_LITERAL"),
               (f"fn f() -> float {{ {huge} }}", "E103_INVALID_LITERAL"), (f"fn f() -> float {{ 1.0 + {huge} }}", "E103_INVALID_LITERAL"),
               (f"const C: float = {huge}\nfn f() -> float {{ C }}", "E224_INVALID_CONST"))
        for i, (source, code) in enumerate(bad):
            path = self.write(f"bad{i}.klo", source + "\n")
            done = kaelo("check", path, "--json")
            self.assertNotEqual(done.returncode, 0, source)
            self.assertNotIn("Traceback", done.stdout + done.stderr, source)
            found = json.loads(done.stdout)
            self.assertEqual(found["diagnostics"][0]["code"], code, (source, found))

    def test_comments_use_hash_and_double_slash_is_refused(self):
        path = self.write("ok.klo", "# header\nfn f() -> int { 7 # inline\n}\n")
        self.assertTrue(self.json("check", path)["ok"])
        self.assertEqual(self.json("run", path, "--fn", "f")["result"], 7)
        bad = self.write("bad.klo", "fn f(n: int) -> int { let half = n // 2 + 1\n half }\n")
        done = kaelo("check", bad, "--json")
        self.assertNotEqual(done.returncode, 0)
        self.assertEqual(json.loads(done.stdout)["diagnostics"][0]["code"], "E103_INVALID_LITERAL")
        self.assertIn("'#'", json.loads(done.stdout)["diagnostics"][0].get("suggested_fix", ""))

    def test_bom_is_stripped_for_sources_replacements_and_manifest(self):
        path = self.tmp / "bom.klo"
        path.write_bytes(b"\xef\xbb\xbffn f() -> int { 1 }\nfn g() -> int { 2 }\n")
        self.assertTrue(self.json("check", path)["ok"])
        new = self.tmp / "new.klo"
        new.write_bytes(b"\xef\xbb\xbffn g() -> int { 3 }\n")
        self.json("replace-fn", path, "g", "--with", new)
        self.assertIn("fn g() -> int { 3 }", path.read_text(encoding="utf-8"))
        replaced = kaelo("replace-fn", path, "f", input="\ufefffn f() -> int { 4 }\n")
        self.assertEqual(replaced.returncode, 0, replaced.stdout + replaced.stderr)
        self.assertIn("fn f() -> int { 4 }", path.read_text(encoding="utf-8"))
        (self.tmp / "proj").mkdir()
        (self.tmp / "proj" / "a.klo").write_text("fn main() { print(1) }\n", encoding="utf-8")
        manifest = self.tmp / "proj" / "kaelo.toml"
        manifest.write_bytes(b"\xef\xbb\xbf[project]\nname = \"p\"\nentry = \"a.klo\"\n")
        self.assertTrue(self.json("check", manifest)["ok"])

    def test_run_args_extremes_obey_the_json_error_contract(self):
        path = self.write("args.klo", "fn f(x: float) -> float { x }\nfn h(x: f32) -> f32 { x }\nfn g(s: str) -> int { s.len as int }\n")
        for fn, arg in (("f", "9" * 400), ("h", "3.5e38"), ("g", '"\\ud800"'), ("g", "[" * 2000 + "]" * 2000)):
            done = kaelo("run", path, "--fn", fn, "--args", arg, "--json")
            self.assertNotEqual(done.returncode, 0, (fn, done.stdout, done.stderr))
            self.assertNotIn("Traceback", done.stdout + done.stderr)
            self.assertEqual(json.loads(done.stdout)["diagnostics"][0]["code"], "E204_TYPE_MISMATCH")

    def test_cert_with_an_explicit_project(self):
        (self.tmp / "proj").mkdir()
        manifest = self.write("proj/kaelo.toml", '[project]\nname = "p"\nentry = "missing.klo"\nemit = "exe"\n[build]\ncpu = "generic"\n')
        source = self.write("hello.klo", "fn main() { print(1 + 2) }\n")
        out = self.tmp / "hello.exe"
        made = self.json("build", source, "--project", manifest, "-o", out, "--cert")
        self.assertEqual(made["cpu"], "generic")  # settings of an explicit project are used for a file too
        self.assertTrue(self.json("cert", out)["ok"])

    def test_project_paths_cannot_escape_the_project(self):
        (self.tmp / "proj").mkdir()
        self.write("outside.klo", "fn f() -> int { 1 }\n")
        extra = (("", 'entry = "../outside.klo"'), ("", 'src_dir = "../src"'), ("", 'tests_dir = "../tests"'),
                 ("[link]\n", 'include_dirs = [".."]'), ("[link]\n", 'files = ["../outside.c"]'))
        for i, (section, part) in enumerate(extra):
            head = '[project]\nname = "p"\n' + ('' if part.startswith("entry") else 'entry = "a.klo"\n')
            manifest = self.write(f"proj{i}/kaelo.toml", head + section + part + "\n")
            done = kaelo("build", manifest, "--json")
            self.assertNotEqual(done.returncode, 0, part)
            self.assertIn("outside of the project", json.loads(done.stdout)["diagnostics"][0]["message"], part)

if __name__ == "__main__":
    unittest.main()
