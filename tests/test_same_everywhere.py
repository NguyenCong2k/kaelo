"""A program does the same however it runs: in the interpreter, in a debug build, in a finished one, with --fast, on the card and without it.

The programs are random: a `@gpu` function whose loops compute with numbers of every type, near the limits of these types too. It gives the
same numbers everywhere, or stops with the same words."""
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from cases import check, kaelo
from interp.library import raw
from interp.machine import ContractViolation, Interpreter, KaeloRuntimeError

INTS = {"int": (-1 << 63, (1 << 63) - 1), "i32": (-1 << 31, (1 << 31) - 1), "u8": (0, 255), "u64": (0, (1 << 64) - 1), "usize": (0, (1 << 64) - 1)}
FLOATS = "float", "f32"
VAGUE = "a number in this loop does not fit in its type"  # a finished build may ask only once, after the loop
LENGTH = 24
HEAD = """struct Pair { a: int, b: float }
enum Kind { None_, One(int), Two { x: int, y: float } }
fn kind(n: int) -> Kind { if n % 3 == 0 { None_ } else if n % 3 == 1 { One(n) } else { Two { x: n, y: 0.5 } } }
fn worth(k: Kind) -> int { match k { None_ => 1, One(n) => n / 2, Two { x, y } => if y > 0.0 { x - 1 } else { 0 } } }
"""
DRIVER = """import ctypes, json, sys, importlib.util
spec = importlib.util.spec_from_file_location("lib", sys.argv[1])
lib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)
said = []
for i in range(int(sys.argv[2])):
    room = bytearray(20000)
    try:
        n = getattr(lib, f"e{i}")(room)
        said.append(room[:n].decode())
    except lib.KaeloError as why:
        said.append("stopped: " + str(why).rpartition(" at ")[0])
print(json.dumps(said))
lib._lib.kaelort_pool_shutdown()
"""


def number(r, typ, wild=False):
    if typ in FLOATS:
        return f"({r.choice([0.0, 1.0, -1.0, 0.5, 2.25, 100.125, -3.75, *[1e30, -1e30, 1e-30] * wild])})"
    low, high = INTS[typ]
    if wild and r.random() < .25:
        return f"({r.choice([low, high, high // 2, high // 2 + 1, low + 1])})"
    return f"({max(low, r.randint(-3, 9))})"


def value(r, typ, depth):
    """An expression of this type, for round `i`."""
    if depth <= 0:
        return r.choice(["x", "a[i]", "b[i]", "b[(i * 7 + 3) % b.len]", "a[a.len - 1 - i]", f"(i as {typ})", number(r, typ), "s", "t[i % 4]"])
    one, two = value(r, typ, depth - 1), value(r, typ, depth - r.choice([1, 2]))
    some = [f"({one} {r.choice('+-*')} {two})"] * 3 + [f"({one}).{r.choice(['max', 'min'])}({two})", f"(if {condition(r, depth - 1, typ)} {{ {one} }} else {{ {two} }})"]
    if typ in FLOATS:
        some += [f"({one} / ({two} + 7.5))", f"({one}).abs().sqrt()", f"({one}).floor()", f"({value(r, 'int', depth - 1)} as {typ})"]
        if typ == "float":
            some.append(f"Pair {{ a: i as int, b: {one} }}.b")
    else:
        other = r.choice([t for t in (*INTS, *FLOATS) if t != typ])
        some += [f"({one} {r.choice(['+%', '-%', '*%'])} {two})"] * 2 + [f"({one} {r.choice('/%')} {two})", f"({one} / {r.choice([2, 3, 7])})", f"({one} % {r.choice([2, 5, 10])})",
                 f"({one} {r.choice('&|^')} {two})", f"({one} {r.choice(['<<', '>>'])} (i % {r.choice([4, 8, 70])}))", f"({value(r, other, depth - 1)} as {typ})"]
        if typ == "int":
            some += [f"worth(kind({one}))", f"Pair {{ a: {one}, b: 1.0 }}.a", f"({one}, {two}).{r.randrange(2)}"]
    return r.choice(some)


def condition(r, depth, typ):
    simple = f"{value(r, typ, depth - 1)} {r.choice(['<', '>', '<=', '>=', '==', '!='])} {value(r, typ, depth - 1)}"
    return r.choice([simple, simple, f"i % 3 == {r.randrange(3)}", f"not ({simple})", f"({simple}) and i > 4", f"({simple}) or i == 9"])


def program(r) -> str:
    """fn w(...) @gpu, and fn r() -> str that calls it."""
    typ = r.choice([*INTS, "int", *FLOATS])
    wild = r.random() < .3
    lists = [f"[{', '.join(number(r, typ, wild) for _ in range(LENGTH))}]" for _ in range(2)]
    depth = r.choice([1, 2, 2, 3])
    body = [f"    let x = {r.choice(['a[i]', 'a[i]', 'b[i]', f'i as {typ}'])}",
            f"    let t: [{typ}; 4] = [x, a[i], {number(r, typ)}, {number(r, typ)}]", f"    var s: {typ} = {number(r, typ)}"]
    if r.random() < .4:
        body.append(f"    for j in 0..{r.choice([2, 5])} {{ s = {value(r, typ, 1)} }}")
    if r.random() < .3:
        body.append(f"    if {condition(r, 1, typ)} {{ s = {value(r, typ, 1)} }}")
    if r.random() < .15:
        body.append("    if i == 11 { out[i] = a[i + 13] }")
    body.append(f"    out[i] = {value(r, typ, depth)}")
    if r.random() < .4:
        body.append(r.choice([f"    total += {value(r, typ, 1)}", f"    total = total.max({value(r, typ, 1)})"]))
    again = [f"  parallel for i in 0..out.len {{ out[i] = {r.choice([f'out[i] + ((i % 2) as {typ})', f'out[i].max(b[i])'])} }}"] * (r.random() < .3)
    zero = "0.0" if typ in FLOATS else "0"
    return "\n".join([f"@gpu fn w(a: [{typ}], b: [{typ}], mut out: [{typ}]) -> {typ} {{", f"  var total: {typ} = {zero}", "  parallel for i in 0..out.len {", *body, "  }", *again, "  total", "}",
                      "fn r() -> str {", f"  let a: [{typ}] = {lists[0]}", f"  let b: [{typ}] = {lists[1]}", f"  var out: [{typ}] = [{zero}; a.len]", "  let total = w(a, b, mut out)", '  f"{out} {total}"', "}"])


def without_numbers(words):
    """The interpreter also says which numbers they were."""
    for short, long in ((r"^\S+ (\S+) \S+ does not fit", r"the result of '\1' does not fit"), (r"^(?:[-\d.e+]+|-?inf|nan) does not fit", "this number does not fit"),
                        (r"^index \d+ out of bounds for length \d+", "index out of bounds"), ("^division by zero$", "division by zero, or a result that does not fit")):
        words = re.sub(short, long, words)
    return words


class SameEverywhere(unittest.TestCase):
    MANY = 150

    def test_random_loops(self, seed=3):
        r, programs, refused = random.Random(seed), [], 0
        while len(programs) < self.MANY:
            source = program(r)
            typed, wrong = check(HEAD + source)
            if wrong:
                refused += 1
                self.assertLess(refused, 4 * self.MANY, f"too much is refused to say anything, such as\n{wrong[0].message}\n{source}")
                continue
            vm = Interpreter(typed)
            try:
                want = raw(vm.call_function("r", [])).decode()
            except (KaeloRuntimeError, ContractViolation) as why:
                want = "stopped: " + without_numbers(why.diagnostic.message)
            programs.append((source, want))
        stops = sum(want.startswith("stopped") for _, want in programs)
        self.assertTrue(self.MANY // 10 < stops < self.MANY * 2 // 3, f"{stops} of {self.MANY} stop")
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            source, driver = Path(tmp) / "same.klo", Path(tmp) / "driver.py"
            source.write_text(HEAD + "\n".join(p.replace("fn w(", f"fn w{i}(").replace(" w(a, b", f" w{i}(a, b").replace("fn r()", f"fn r{i}()")
                              + f"\n@export_c pub fn e{i}(mut room: Slice[u8]) -> int {{\n  let text = r{i}()\n  for k in 0..text.len {{ room[k] = text[k] }}\n  text.len as int\n}}"
                              for i, (p, _) in enumerate(programs)), encoding="utf-8")
            driver.write_text(DRIVER, encoding="utf-8")
            built_already, wrong = {}, []
            for how, flags, card in (("a debug build", ["--debug"], "off"), ("a finished build", [], "off"), ("the card", [], "say"), ("--fast", ["--fast"], "off")):
                out = Path(tmp) / f"same{''.join(flags).replace('-', '_')}.dll"
                if out not in built_already:
                    built = built_already[out] = kaelo("build", source, "-o", out, "--bindgen=py", *flags)
                    self.assertEqual(built.returncode, 0, built.stdout[-3000:] + built.stderr)
                ran = subprocess.run([sys.executable, "-B", driver, out.with_name(out.stem + "_g.py"), str(self.MANY)], env={**os.environ, "KAELO_GPU": card},
                                     capture_output=True, text=True, encoding="utf-8", timeout=300)
                self.assertEqual(ran.returncode, 0, how + ran.stderr[-3000:])
                if card == "say" and "NVIDIA" in ran.stderr:
                    self.assertNotIn("processor does", ran.stderr)
                for (text, want), got in zip(programs, json.loads(ran.stdout), strict=True):
                    if how == "--fast" and want.startswith("stopped") or want.startswith("stopped") and got == f"stopped: {VAGUE}" and how != "a debug build":
                        continue
                    if got != want:
                        wrong.append(f"{how} gives\n  {got}\nand the interpreter\n  {want}\n{text}")
            self.assertFalse(wrong, f"{len(wrong)} differ\n" + "\n\n".join(wrong[:3]))


if __name__ == "__main__":
    unittest.main()
