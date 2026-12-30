"""Loops written without their checks (codegen/clear.py): random ones, with numbers close to the limits of their types.

A debug build keeps every check where it is written. A release build has to print the same, or stop with the same words.
"""
import contextlib
import random
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from cases import kaelo, check
from codegen import clear, tops
from core.tree import ForStmt, Lit, WhileStmt, walk
from interp.machine import KaeloRuntimeError, Interpreter

RANGES = {"int": (-1 << 63, (1 << 63) - 1), "i32": (-1 << 31, (1 << 31) - 1), "u8": (0, 255), "usize": (0, (1 << 64) - 1)}
VAGUE = "a number in this loop does not fit in its type"  # several did not fit: the loop is over, so nobody knows which was first
SUMS = ["s += x", "s -= x", "s += x * 3 + 1", "s += x * x", "if x > 1 { s += 5 }", "s += x\n    s += x", "if x % 2 == 0 { s += x } else { s -= x }",
        "let y = x * 3 + 1\n    s += y", "let y = x * x\n    let z = y + y\n    s += z",
        "s += x / u", "s += x % u", "s += x << (u % 70)", "s += x >> (u % 70)", "s += u - x", "s = s * 3 + 1\n    let _y = if x > 1 { continue } else { x }\n    s = s % 100"]
LISTS = ["w[i] = x + s", "w[i] = x * 3 - 1", "w[i] += x * s", "w[i] += x * a[i]", "w[i] += x * w[i]", "w[i / 2] += x * x", "w[i] += x * a[a.len - 1 - i]",
         "w[i] += x * x\n    s += 1", "v.push(x * 3 + 1)", "v.push(x)\n    s += x * x", "v.push(x * s)\n    w[i] = x + x", "v.push(x)\n    s += v.len as {typ}", "if x > 1 { w[i] += x * s }", "w[i] = a[i + 1]", "w[i] = a[i - 1] + x",
         "let y = x * x\n    w[i] += y + y", "let y = x * s\n    if y > w[i] { w[i] = y }",
         "let y = x + u\n    if y > w[i] { w[i] = y }", "if i >= 2 { w[i] = w[i - 2] + x }", "w[i] = w[(i + 3) % w.len] - u"]
CHANGES = ["s = (k -% 1) as {typ}", "for j in i..w.len { s = (k -% 8) as {typ} }", "for j in 0..3 { s = (k +% 1) as {typ} }", "s = (k *% (i + 1)) as {typ}", "for j in i..w.len { k = (x -% 5) as usize }",
           "for j in 0..2 { s = ((x -% 1) as usize +% k) as {typ} }", "w[i] = (i -% k) as {typ}"]  # from a type with a sign to one without, and back
STATES = ["s = s * 10 + x\n    if s > 9999 { s = 0 }", "if x > 2 { s = s * 3 + 1 } else { s = 0 }", "if s < 100 { s = s * 2 + x } else { s = s % 7 }"]
FAR = ["w[i] = w[i - n] + u", "let y = w[i - n] + u\n    if y > w[i] { w[i] = y }", "w[i] = w[i + n] - u", "w[i] = w[i].max(w[i - n] - u)", "w[i] = u - w[i + n]"]
HEADS = ["for i, x in a {", "for i in 0..a.len {\n    let x = a[i]", "for i in (0..a.len).rev() {\n    let x = a[i]", "for i in (0..a.len).step_by(3) {\n    let x = a[i]"]


def loop(r: random.Random) -> str:
    """The body of a function with one loop that is about to go too far, or just does not."""
    typ, n = r.choice(["int", "int", *RANGES]), r.choice([1, 2, 9, 17, 40])
    low, high = RANGES[typ]
    body, off = r.choice(SUMS + LISTS + STATES + CHANGES).replace("{typ}", typ), r.choice([-1, 0, 0, 1])
    limit = high if low == 0 or r.random() < .6 else low
    each = int(limit / n) if r.random() < .5 else r.randint(0, 5)
    if "* x" in body or "* a" in body:
        each = r.choice([3, int(high ** .5), int((high / n) ** .5)])
    values = [each] * n
    if r.random() < .5:
        values[r.randrange(n)] += off
    if r.random() < .2:
        values[r.randrange(n)] = r.choice([low, high, high // 2 + 1])
    if r.random() < .15:
        return far(r, typ, low, high)
    start = r.choice([0, 3, limit - sum(values) + off, limit - 5 * n + off])

    def write(v):
        return f"({min(max(v, low), high)})"
    lines = [f"  var a: [{typ}] = [{', '.join(map(write, values))}]", f"  var w: [{typ}] = [{write(r.choice([0, 1, high]))}; {n}]", f"  var s: {typ} = {write(start)}", f"  var v: [{typ}] = {r.choice(['[]', '[1]', '[1, 2, 3]'])}", f"  let u: {typ} = {write(r.choice([1, 5, -3, limit - each]))}"]
    if " k" in body or "(k" in body:
        lines.append(f"  var k: usize = {r.choice([0, 1, 7, 8, 9, 1 << 63, (1 << 63) - 1])}")
    if r.random() < .25 and "continue" not in body:
        lines += [f"  var i: {r.choice(['usize', 'int'])} = 0", f"  while i < a.len {{\n    let x = a[i as usize]\n    {body.replace('[i', '[i as usize')}\n    i += 1\n  }}"]
    else:
        lines.append(f"  {r.choice(HEADS)}\n    {body}\n  }}")
    return "\n".join([*lines, '  print(f"{s} {w} {v} {v.capacity()}")'])


def far(r, typ, low, high) -> str:
    """A list from which each round reads what lies some way from what it writes."""
    size, apart = r.choice([5, 40, 70]), r.choice([0, 1, 2, 5, 16, 30])
    u = r.choice([1, 7, high // size, *[-1, -7, low // size] * bool(low)])
    body, head = r.choice(FAR), r.choice(["n..w.len - n", "0..w.len - n", "n..w.len"])
    if apart > size:
        apart = 1
    values = [f"({min(max(r.choice([0, 1, high - 5, low + 5, high // 2]), low), high)})" for _ in range(size)]
    return (f"  var w: [{typ}] = [{', '.join(values)}]\n  let n: usize = {apart}\n  let u: {typ} = ({u})\n  for i in {r.choice([head, f'({head}).rev()'])} {{\n    {body}\n  }}"
            '\n  print(f"{w}")')


def states(r) -> str:
    """A loop that goes on with what its last round left in `s` and `t`, close to where they would not fit."""
    typ = r.choice(["u8", "i8", "i8"])
    low, high = (0, 255) if typ == "u8" else (-128, 127)

    def number():
        return f"({min(max(r.choice([0, 1, 2, 3, 9, 15, 31, 63, 64, 99, high // 2, high - 1, high, -1, -5, low, low // 2]), low), high)})"

    def value(depth):
        a, b = (value(depth - 1), value(depth - 1)) if depth else ("", "")
        return r.choice(["s", "t", "x", number(), *[f"({a} + {b})", f"({a} - {b})", f"({a} * {b})", f"({a} % 7)", f"({a} & 15)", f"{a}.max({b})", f"(if {test()} {{ {a} }} else {{ {b} }})"] * bool(depth)])

    def test():
        return f"{r.choice(['s', 't', 'x', '(s + 1)'])} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {r.choice([number(), number(), 't', 'x'])}"

    def step():
        return r.choice([f"{r.choice('st')} = {value(2)}", f"{r.choice('st')} {r.choice(['+=', '-=', '*='])} {value(1)}"])

    def branch():
        return f"if {test()} {{ {r.choice([step(), step(), 'continue', 'break'])} }}" + f" else {{ {step()} }}" * r.choice([0, 1])
    body = "\n    ".join(r.choice([step, branch])() for _ in range(r.choice([2, 3, 4])))
    items = ", ".join(f"({min(max(r.choice([0, 1, 2, 5, 9, -1, high, high - 1, low]), low), high)})" for _ in range(12))
    return f"fn main() {{\n  let a: [{typ}] = [{items}]\n  var s: {typ} = {number()}\n  var t: {typ} = {number()}\n  for x in a {{\n    {body}\n  }}\n}}"


def tables(r) -> str:
    """Lists that several loops fill, one after the other: the program keeps in mind how large their numbers can be (codegen/tops.py)."""
    typ = r.choice(["int", "int", "i32", "i16", "i8", "u32", "u8", "usize"])
    signed, bits = typ[0] == "i", {"int": 64, "usize": 64}.get(typ) or int(typ[1:])
    high, n, times = (1 << bits - signed) - 1, r.choice([1, 2, 18, 40, 60]), r.choice([1, 2, 3, 7])
    unit = max(1, r.choice([high // times, high // (times + 1), high // times // n, high // 2, high // 3, 1, 5]) + r.choice([-1, 0, 0, 1]))

    def write(v):
        return f"({min(v, high)})" if v >= 0 or not signed else f"({max(v, -high - 1)})"

    def name():
        return r.choice("ppq")

    def place(back=True):
        return r.choice(["i", "i", "i - k", "i - k", "i - 1", "i + 1", "n - 1 - i", "i / 2", "(i * 3) % n"] if back else ["i", "i", "i", "i", "i / 2", "n - 1 - i", "0"])

    def value(depth=1):
        some = r.choice(["v", "v", "x", f"{name()}[{place()}]", f"{name()}[{place()}]", f"{name()}[i]", write(unit), "1", f"(i as {typ})" if bits > 8 else "3", "m"])
        if not depth or r.random() < .15:
            return some
        return r.choice([f"{some} + {value(depth - 1)}", f"{some} + {value(depth - 1)}", f"{some} - {value(depth - 1)}", f"{some}.max({value(depth - 1)})", f"{some}.min({value(depth - 1)})",
                         f"(if x > 2 {{ {some} }} else {{ {value(depth - 1)} }})", f"{some} / 2 + v", f"({some} % 7) * v", f"({some}).max({value(depth - 1)} + v)", *([f"-({some})", f"({some}).abs()"] if signed else [])])

    def inner():
        body = []
        for _ in range(r.choice([1, 1, 1, 2])):
            a, at = name(), place(False)
            if r.random() < .5:  # a round that may need what the last ones wrote
                other, add = f"{a}[{r.choice(['i - k', 'i - k', 'i + k', 'i - 1', 'i + 1', 'i - 17', 'i + 17', 'i', '0', 'n - 1 - i'])}]", r.choice(["v", "v", "x", "m", "1"])
                body.append(r.choice([f"{a}[i] = {other} + {add}", f"{a}[i] = {a}[i].max({other} + {add})", f"let y = {other} + {add}\n      if y > {a}[i] {{ {a}[i] = y }}", f"{a}[0] = {a}[0] + {add}",
                                      f"let y = {a}[i] + {add}\n      {a}[i] = y\n      {a}[{r.choice(['i - 1', 'i - k', '0'])}] = {r.choice(['y', add])}", f"{a}[i] = {add}\n      {other} = {a}[i] + {add}"]))
                continue
            body.append(r.choice([f"{a}[{at}] = {value()}", f"{a}[{at}] = {value()}", f"let y = {value()}\n      if y > {a}[{at}] {{ {a}[{at}] = y }}", f"{a}[{at}] += {value(0)}", f"{a}[{at}] {r.choice('+-*')}= {r.choice(['v', 'x', '1', '2'])}",
                                  f"var y = {value()}\n      if y > v {{ y = {value(0)} }}\n      {a}[{at}] = y", f"if i % 5 == 3 {{ {r.choice(['continue', 'break'])} }}\n      {a}[{at}] = {value()}"]))
        if r.random() < .15:  # a variable that goes round and round
            body.insert(r.choice([0, len(body)]), r.choice(["m += 1\n      if m > 3 { m = 0 }", "m = (m + 2) % 9", "if m > 4 { m = 0 } else { m = m * 2 + 1 }"]))
        if r.random() < .1:  # the list is written by another name
            a = name()
            return f"let part = {a}[0..n]\n    part[{r.choice(['0', 'n / 2'])}] = {r.choice(['v', write(high), write(unit)])}\n    for i in 1..n {{\n      {r.choice(['part[i] = part[i - 1] + v', 'm = m.max(part[i] / 2)', 'part[i] += x'])}\n    }}"
        text, low, end = "\n      ".join(body), r.choice(["0", "k", "k", "1", "17"]), r.choice(["n", "n", "n - k", "n - 1", "n - 17"])
        if r.random() < .15:
            return f"var i: usize = {low}\n    while i < {end} {{\n      {text.replace('continue', 'break')}\n      i += 1\n    }}"
        if r.random() < .15:
            return f"for i, z in {r.choice(['p', 'q', 'xs'])} {{\n      if i >= {low} and i < {end} {{\n      {text.replace('v', 'z', 1)}\n      }}\n    }}"
        if r.random() < .15:
            return f"var i: usize = n\n    for z in xs {{\n      if i > 0 {{ i -= 1 }}\n      {text.replace('v', 'z')}\n    }}"
        return f"for i in {r.choice([f'{low}..{end}', f'({low}..{end}).rev()', f'({low}..{end}).step_by(2)'])} {{\n      {text}\n    }}"

    def between():
        return r.choice([f"{name()}[k % n] = v", f"{name()}[0] = {name()}[n - 1] / 2", "swap(mut p, mut q)", "p = q.clone()", f"q = [{write(r.choice([0, 1, unit]))}; n]", "q.sort()", f"p[0] {r.choice('+-')}= v", "m = p[0]", "q.push(v)\n    m = q.pop() ?? 0", f"for i in 0..n {{ m = m.max(p[i]) }}"])
    def near():
        """Does a round need what one before it wrote?"""
        a, by, back, up = name(), r.choice(["k", "k", "k", "1", "17", "0"]), r.random() < .5, r.random() < .5
        other, there = f"{a}[i {'-' if back else '+'} {by}]", f"{by}..n" if back else f"0..n - {by}"
        if r.random() < .2:  # which of both comes first is only known when the program runs
            other, there = f"{a}[(i as {(t := r.choice(['i32', 'int']))} + d as {t}) as usize]", "2..n - 2"
        text = r.choice([f"{a}[i] = {other} + v", f"{a}[i] = {a}[i].max({other} + v)", f"let y = {other} + v\n      if y > {a}[i] {{ {a}[i] = y }}", f"{a}[i] += v\n      {other} = v", f"{other} = v\n      {a}[i] = {a}[i] + v",
                         f"{a}[i] = v\n      {a}[i] = {a}[i] + v", f"{a}[i] = ({a}[i] + {other}) % 100", f"{a}[i] = ({other} + {name()}[i] + v) / 3", f"{a}[i] = {a}[i].max({name()}[i] + {other})", f"{a}[i] = {a}[i].min({other} - 1)",
                         f"{a}[0] = v / 2\n      {a}[i] = {other} + v"])
        return f"for i in {there if up else f'({there}).rev()'} {{\n      {text}\n    }}"
    steps = [near()] if r.random() < .5 else [r.choice([near, inner, inner, between])() for _ in range(r.choice([1, 1, 2, 3]))]
    xs = [r.choice([unit, 1, 0, -unit if signed else 2, high if r.random() < .05 else unit]) for _ in range(times)]
    first = r.choice([0, 0, 1, unit, unit])
    return "\n".join([f"  let xs: [{typ}] = [{', '.join(map(write, xs))}]", f"  let n: usize = xs.len * 0 + {n}", f"  var p: [{typ}] = [{write(first)}; n]", f"  var q: [{typ}] = [{write(r.choice([0, 0, unit]))}; n]",
                      f"  var m: {typ} = 0", "  for j, v in xs {", "    let d = 2 - (j as int * 3) % 5", f"    let k: usize = {r.choice(['j % 3 + 1', 'j % 3', '1', 'j + 17', '18'])}", f"    let x = {r.choice(['v / 2', 'v', 'v / 3'])}",
                      *(f"    {s}" for s in steps), "  }", '  print(f"{m} {p} {q}")'])


class Watching(Interpreter):
    """Notes the least and the largest value of the expressions of one loop, and whether its variables began where its plan asks."""
    begins, seen = False, None

    def eval_expr(self, e, tf, env):
        value = super().eval_expr(e, tf, env)
        if self.seen is not None and e.node_id in self.expected and type(value) is int:
            low, high = self.seen.get(e.node_id, (value, value))
            self.seen[e.node_id] = min(low, value), max(high, value)
        return value

    def exec_stmt(self, stmt, tf, env):
        if stmt is self.loop:
            self.begins, self.seen = all(low <= env[tf.resolved[var.node_id]] <= high for var, low, high in self.starts), {}
        return super().exec_stmt(stmt, tf, env)


class Loops(unittest.TestCase):
    def test_same_as_with_every_check(self):
        r, bodies = random.Random(20), [f"  let n: usize = 40\n  var p: [{typ}] = [{first}; n]\n  for i in {way} {{ p[i] = {value} }}\n  print(p)" for way in ("3..n", "(3..n).rev()")
                                         for typ, first, value in (("int", 1 << 62, "(p[i] + p[i - 3]) % 100"), ("int", (1 << 62) - 1, "(p[i] + p[i - 3]) % 100"), ("i32", 715827883, "(p[i] + p[i - 3] + p[i]) / 3"),
                                                                   ("u8", 1, "p[i] - p[i - 3]"), ("u32", 1, "p[i - 3] - 1"), ("i8", 100, "p[i].max(p[i - 3] + 27)"), ("i8", 100, "p[i].max(p[i - 3] + 28)"), ("i32", -1 << 30, "-p[i] - p[i - 3] - 1"))]
        while len(bodies) < 360:
            body = loop(r) if len(bodies) < 200 else tables(r)
            if not check(f"fn main() {{\n{body}\n}}")[1]:
                bodies.append(body)
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            source = Path(tmp) / "loops.klo"
            source.write_text("\n".join(f"fn loop_{i}() {{\n{b}\n}}" for i, b in enumerate(bodies)) + "\nfn main() {\n  let which = env.args()[0]\n"
                              + "\n".join(f'  if which == "{i}" {{ loop_{i}() }}' for i in range(len(bodies))) + "\n}\n", encoding="utf-8")
            done = {}
            for flag in ("--debug", None):
                exe = Path(tmp) / f"loops{flag}.exe"
                built = kaelo("build", source, "-o", exe, *[flag] * bool(flag))
                self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
                with ThreadPoolExecutor(8) as pool:
                    done[flag] = list(pool.map(lambda i: subprocess.run([exe, str(i)], capture_output=True, text=True, encoding="utf-8", timeout=60), range(len(bodies))))
        stopped = 0
        for body, want, got in zip(bodies, done["--debug"], done[None]):
            stopped += want.returncode != 0
            self.assertEqual((got.returncode, got.stdout), (want.returncode, want.stdout), body + want.stderr + got.stderr)
            if VAGUE not in got.stderr:
                self.assertEqual(got.stderr, want.stderr, body)
        self.assertTrue(90 < stopped < 270, f"{stopped} of {len(bodies)} stopped: too few of one kind to say anything")

    def test_no_check_is_left(self):
        """These loops have to go through the processor several rounds at once."""
        for body in ("for x in a { s += x }", "for i in 0..a.len { s += a[i] * a[i] }", "for x in a { if x > 3 { s += 1 } }", "for i in 0..a.len { w[i] = a[i] + 1 }",
                     "for i in 0..n { w[y * n + i] += s * a[y * n + i] }", "for i in (0..n).rev() { w[i] = a[i] }", "for i in 0..w.len { w[i] = a[i] * a[i] }", "var v: [int] = []\n  for x in a { v.push(x * 3) }",
                     "var i = 0\n  while i < n as int {\n    s += a[i as usize]\n    i += 1\n  }"):
            plans = self.plans(body)
            self.assertTrue(plans and all(p and p.apart for p in plans), body)

    def plans(self, body):
        typed, errors = check(f"fn f(mut w: [int], a: [int], b: [u8], n: usize, y: usize, from: int) -> int {{\n  var s = from\n  {body}\n  s\n}}")
        self.assertFalse(errors, body)
        tf = next(f for f in typed.functions.values() if f.ast.name == "f")
        return [clear.plan(tf, typed, s, True) for s in walk(tf.ast.body) if isinstance(s, (ForStmt, WhileStmt))]

    def test_a_short_product(self):
        """If the numbers of a loop have to be small, it does not multiply them as if they were large."""
        for body, there in (("for i in 0..n { w[y * n + i] += s * a[y * n + i] }", 1), ("for x in a { let z = x * x\n s += z }", 1), ("for x in a { s += x * 4294967296 }", 0)):
            plan, = self.plans(body)
            self.assertEqual(len(plan.short), there, body)

    def test_many_names(self):
        """Each `let` uses the one before it twice: it must not take twice as long with each of them."""
        body = "for x in a {\n let a0 = x + 1\n" + "".join(f" let a{i} = a{i - 1} + a{i - 1}\n" for i in range(1, 40)) + " s += a39 }"
        self.assertEqual(len(self.plans(body)), 1)

    def test_places_apart(self):
        """What is asked before the loop says that a round does not need what the one before it wrote: then many rounds go at once."""
        for body, apart, least in (("for i in (y..n).rev() { let z = w[i - y] + s\n if z > w[i] { w[i] = z } }", True, 1), ("for i in y..n { w[i] = w[i - y] + s }", True, clear.NEAR),
                                   ("for i in y..n { w[i - y] = w[i] + 1 }", True, 1), ("for i in 1..n { w[i] = w[i - 1] + a[i] }", False, None), ("for i in 1..n { w[i - 1] = w[i] + a[i] }", True, None)):
            plan, = self.plans(body)
            self.assertEqual((plan.apart, [at for _var, at in plan.apart_by.values()]), (apart, [least] * (least is not None)), body)

    def test_how_large_a_list_gets(self):
        """One question before the loop stands for every sum in it, if all that changes the list is seen."""
        def look(inner, between="", start="[0; n]"):
            typed, errors = check(f"fn change(mut p: [int]) {{ p[0] = 9 }}\nfn f(xs: [int], n: usize) {{\n  var p = {start}\n  for j, v in xs {{\n    {between}\n    {inner}\n  }}\n  print(p[0])\n}}")
            self.assertFalse(errors, inner + between)
            tf = next(f for f in typed.functions.values() if f.ast.name == "f")
            found = [p.growth for p in tops.Tops(tf, typed, True, clear.plan).plans.values() if p and p.growth and p.growth.fits]
            return found and ("adds up" if found[0].again else "once")
        best = "for i in (3..n).rev() { p[i] = p[i].max(p[i - 3] + v) }"
        for inner, want in ((best, "once"), (best.replace("(3..n).rev()", "3..n"), "adds up"), ("for i in 0..n { p[i] += v }", "once"), ("for i in 0..n { p[0] += v }", "adds up"),
                            ("for i in 0..n { p[i / 2] += v }", "adds up"), ("for i in 1..n { let y = p[i] + v\n p[i] = y\n p[i - 1] = y }", "adds up"), ("for i in 0..n { p[i] = p[i] + p[n - 1 - i] }", []), ("for i in (3..n).rev() { p[i] = (p[i] + p[i - 3]) % 1000007 }", "once"),
                            ("var c: usize = 0\n for i in 0..n / 2 { p[i + c] = p[i + c + 1] + v\n c += 1 }", "adds up"), ("let d = v % 3\n for i in (3..n - 3).rev() { p[i] = p[(i as int + d) as usize] + v }", "adds up")):
            self.assertEqual(look(inner), want, inner)
        for between, want in (("p[j % n] = v * 2", "once"), ("p.sort()", "once"), ("p = [v; n]", "once"), ("change(mut p)", []), ("for mut x in p { x *= 2 }", []), ("p = xs.clone()", [])):
            self.assertEqual(look(best, between), want, between)
        self.assertEqual(look(best, start="xs.clone()"), [])

    def test_where_a_variable_stays(self):
        """`n` never leaves 0 ... 9999 if it starts there, so nothing in the loop has to be asked."""
        body = "var n = from\n  for x in b { if x == 0 { s += n\n n = 0 } else { n = n * 10 + x as int\n if n > 9999 { n = 0 } } }"
        plan, = self.plans(body)
        self.assertEqual([(var.name, low, high) for var, low, high in plan.starts], [("n", 0, 9999)])
        self.assertFalse(plan.flags or plan.small or plan.tried)
        plan, = self.plans("var n = from\n  for x in b { n = n * 3 + x as int\n s += 1 }")
        self.assertEqual(plan.starts, ())

    def test_what_a_number_can_be(self):
        """If the loop begins where the plan asks, nothing in it ever leaves the range that was worked out for it."""
        r, compared = random.Random(3), 0
        while compared < 8000:
            source = states(r)
            typed, errors = check(source)
            if errors:
                continue
            tf = next(f for f in typed.functions.values() if f.ast.name == "main")
            loop = next(s for s in walk(tf.ast.body) if isinstance(s, ForStmt))
            look = clear.Look(tf, typed, loop, True)
            plan = look.look()
            if not plan or look.assumed:
                continue
            vm = Watching(typed)
            vm.expected = {x.node_id: look.limit(x) for x in walk(loop.body) if not isinstance(x, Lit) and tf.expr_types.get(x.node_id) in ("u8", "i8")}
            vm.loop, vm.starts = loop, plan.starts  # `limit` notes there what it takes for granted
            with contextlib.suppress(KaeloRuntimeError):
                vm.call_function("main", [])
            for node, (low, high) in vm.seen.items() if vm.begins else ():
                compared += 1
                self.assertTrue(vm.expected[node][0] <= low and high <= vm.expected[node][1], f"{(low, high)} is not in {vm.expected[node]}\n{source}")

    def test_asked_once(self):
        """`w[i]` was read in the same round: there is nothing to ask when it is written."""
        plan, = self.plans("for i in y..n { let z = w[i - y] + s\n if z > w[i] { w[i] = z } }")
        self.assertEqual([kind for kind, *_ in plan.tried].count("index"), 2)


if __name__ == "__main__":
    unittest.main()
