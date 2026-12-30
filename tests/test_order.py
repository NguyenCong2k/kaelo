"""What stands further left happens first: random programs whose parts change what the others read, next to what they have to give."""
import random
import subprocess
import tempfile
import unittest
from pathlib import Path

from cases import kaelo, check

HEAD = """struct P { a: [int], n: int
  mut fn up(k: int) -> int { self.n += k
    self.n }
}
fn swapped(mut x: int, to: int) -> int { let was = x
  x = to
  was }
fn three(a: int, b: int, c: int) -> int { a * 7 + b * 11 + c * 13 }
fn some(n: int) -> int? { if n % 2 == 0 { Some(n) } else { None } }
"""
START = """  var x = 1
  var y = 2
  var v = [3, 1, 0]
  var w = [0, 2, 1]
  var p = P { a: [1, 0, 2], n: 5 }
  var m: Map[int, int] = {0: 4, 1: 6, 2: 8}
  let bump = |k| { x += k
    x }
  let turn = || { y = (y + 1).abs() % 3
    v[y as usize] += 1
    y }
  let fresh = || { w = [y, 5, x]
    m[1] = x
    7 }
"""
END = '  print(x, y, v, w, p.a, p.n, m[0], m[1], m[2])'


class World:
    """The same variables here."""
    def __init__(self):
        self.x, self.y, self.n, self.v, self.w, self.a, self.m = 1, 2, 5, [3, 1, 0], [0, 2, 1], [1, 0, 2], {0: 4, 1: 6, 2: 8}

    def add(self, name, k):
        setattr(self, name, getattr(self, name) + k)
        return getattr(self, name)

    def swapped(self, name, to):
        was = getattr(self, name)
        setattr(self, name, to)
        return was

    def turn(self):
        self.y = abs(self.y + 1) % 3
        self.v[self.y] += 1
        return self.y

    def fresh(self):
        self.w, self.m[1] = [self.y, 5, self.x], self.x
        return 7

    def shown(self):
        return " ".join(map(str, (self.x, self.y, self.v, self.w, self.a, self.n, *self.m.values())))


def small(part, n):
    """A part between 0 and n - 1."""
    text, act = part
    return f"({text}).abs() % {n}", lambda s: abs(act(s)) % n


def place(r, depth):
    """(text, what it is: something that reads and something that writes it, both for the place that is found now)"""
    kind = r.choice("xynvvwwam")
    if kind in "xyn":
        return "p.n" if kind == "n" else kind, lambda s: (lambda: getattr(s, kind), lambda to: setattr(s, kind, to))
    at, find = small(value(r, depth - 1), 3)

    def found(s):
        i = find(s)
        return lambda: getattr(s, kind)[i], lambda to: getattr(s, kind).__setitem__(i, to)
    return f"m[{at}]" if kind == "m" else f"{'p.a' if kind == 'a' else kind}[({at}) as usize]", found


def value(r, depth):
    """A number: (text, what it does to a world and gives)"""
    if depth <= 0:
        k = r.randrange(4)
        return r.choice([("x", lambda s: s.x), ("y", lambda s: s.y), ("p.n", lambda s: s.n), (str(k), lambda s: k), ("turn()", World.turn), ("fresh()", World.fresh)])
    (ta, a), (tb, b), (tc, c) = (value(r, depth - r.choice([1, 1, 2])) for _ in range(3))
    (tr, rest), (tp, find) = small((ta, a), 5), place(r, depth)
    name, many = r.choice("xy"), r.randrange(3)
    return r.choice([
        (f"({ta} + {tb})", lambda s: a(s) + b(s)), (f"({ta} - {tb})", lambda s: a(s) - b(s)), (f"three({ta}, {tb}, {tc})", lambda s: a(s) * 7 + b(s) * 11 + c(s) * 13),
        (f"bump({tr})", lambda s: s.add("x", rest(s))), (f"swapped(mut {name}, {tr})", lambda s: (to := rest(s), s.swapped(name, to))[1]), (f"p.up({tr})", lambda s: (k := rest(s), s.add("n", k))[1]),
        *[(tp, lambda s: find(s)[0]())] * 3, (f"({ta}, {tb}, {tc}).{many}", lambda s: (a(s), b(s), c(s))[many]), (f"[{ta}, {tb}].sum()", lambda s: a(s) + b(s)),
        (f"({ta}).max({tb})", lambda s: max(a(s), b(s))), (f"(if {ta} < {tb} {{ {tc} }} else {{ {tp} }})", lambda s: c(s) if a(s) < b(s) else find(s)[0]()),
        (f"(some({ta}) ?? {tb})", lambda s: k if (k := a(s)) % 2 == 0 else b(s)), (f"(match {ta} {{ 1 => {tb}, _ => {tc} }})", lambda s: b(s) if a(s) == 1 else c(s)),
    ])


def step(r):
    """A statement: (text, what it does to a world)"""
    (text, act), (there, find), (other, also) = value(r, r.choice([0, 1, 2])), place(r, 2), place(r, 1)

    def put(s):
        write, to = find(s)[1], act(s)
        write(to)

    def grow(s):
        (read, write), was = find(s), None
        was = read()
        write(was + act(s))

    def swap(s):
        (read, write), (read_too, write_too) = find(s), also(s)
        a, b = read(), read_too()
        write(b)
        write_too(a)
    some = [(f"{there} = {text}", put), (f"{there} = {text}", put), (f"{there} += {text}", grow)]
    if "m[" not in (there[:2], other[:2]):
        some.append((f"swap(mut {there}, mut {other})", swap))
    return r.choice(some)


class Order(unittest.TestCase):
    def test_left_to_right(self):
        r, programs, refused = random.Random(7), [], 0
        while len(programs) < 150:
            steps, world = [step(r) for _ in range(2)], World()
            body = START + "".join(f"  {text}\n" for text, _ in steps) + END
            if check(f"{HEAD}fn main() {{\n{body}\n}}")[1]:
                refused += 1
                continue
            for _, act in steps:
                act(world)
            programs.append((body, world.shown()))
        self.assertLess(refused, 300, "too much is refused to say anything")
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            source = Path(tmp) / "order.klo"
            source.write_text(HEAD + "\n".join(f"fn t{i}() {{\n{b}\n}}" for i, (b, _) in enumerate(programs)) + "\nfn main() {\n"
                              + "\n".join(f"  t{i}()" for i in range(len(programs))) + "\n}\n", encoding="utf-8")
            ran = {"interpreter": kaelo("run", "--interp", source)}
            for flag in ("--debug", "--fast", None):
                exe = Path(tmp) / f"order{flag}.exe"
                built = kaelo("build", source, "-o", exe, *[flag] * bool(flag))
                self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
                ran[flag or "release"] = subprocess.run([exe], capture_output=True, text=True, encoding="utf-8", timeout=100)
        for how, done in ran.items():
            self.assertEqual(done.returncode, 0, how + done.stdout[-600:] + done.stderr)
            for (body, want), got in zip(programs, done.stdout.splitlines(), strict=True):
                self.assertEqual(got, want, f"{how}\n{body.removeprefix(START)}")


if __name__ == "__main__":
    unittest.main()
