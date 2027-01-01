"""`kaelo check` looks again only at functions that may say something new (sema/facts/memory.py). Whatever is edited, it has to say exactly what
it says without any memory: about the changed program, and again when the change is taken back."""
from __future__ import annotations

import contextlib
import io
import os
import tempfile
import time
import unittest
from argparse import Namespace
from pathlib import Path

from core import kept, start
from sema.names import prelude
from sema.facts.effects import effects
from sema.facts.memory import _code
from tools import check, front
from tools.report import Refused

SHOP = """
pub struct Item { name: str, count: int = 0
  pub fn worth(price: int) -> int { return self.count *% price }
  pub mut fn take(n: int) { self.count -= n }
  fn less(other: Item) -> bool { return self.count < other.count }
}
pub const LIMIT = 40
const WORDS = ["a", "b"]
pub interface Shape { fn area() -> int }
pub struct Box: Shape { w: int
  pub fn area() -> int { return self.w *% self.w }
}
pub struct Tile[T]: Shape { t: T
  fn area() -> int { tick() let _t = self.t + self.t return 7 }
}
fn tick() { let _n = 1 }
fn log(s: str) { let _n = s.len }
fn small(n: int) -> bool { return n < LIMIT }
pub fn half(n: int) -> int
  require n >= 0
  ensure result <= n and result >= 0
{ return n / 2 }
pub fn quarter(n: int) -> int
  require n >= 0
  ensure result <= n and result >= 0
{ return half(half(as_it_is("x", n))) }
fn as_it_is[T](x: T, n: int) -> int
  ensure result == n
{ return n }
pub fn first(items: [Item], by: int = LIMIT) -> int {
  var sum = by
  for it in items { sum = sum +% it.count }
  log("first")
  return sum
}
pub fn keep(items: [Item]) -> [Item] { return items }
pub fn look(items: [Item]) -> int { return first(items) +% first(items, 3) }
pub fn count_of[T](xs: [T]) -> int { log("n") return xs.len }
pub fn words() -> int { return WORDS.len }
pub fn picks(n: int) -> int or str { if small(n) { fail "small" } return n }
"""
MAIN = """import "shop.klo" as shop

struct Counter { n: int = 0, seen: Map[str, int] = {}
  mut fn add(k: str) { self.n = self.n +% 1
    self.seen[k] = self.n }
  fn total() -> int { return self.n +% self.seen.len }
}
fn area_of(s: Shape2) -> int { return s.size() }
interface Shape2 { fn size() -> int }
struct Dot: Shape2 { x: int
  fn size() -> int { return self.x }
}
fn sum(xs: [int]) -> int { var s = 0 for x in xs { s = s +% x } return s }
fn twice(xs: [int]) -> int { return sum(xs) +% sum(xs) }
fn passes(xs: [int]) -> int { return twice(xs) }
fn ends(xs: [int]) -> int { let a = passes(xs) return a +% xs.len }
fn fits(n: int) -> bool { return n >= 0 and n < 100 }
fn safe(n: int) -> int
  require fits(n)
  ensure result >= n
{ return n + 1 }
fn uses_safe(n: int) -> int { if n >= 0 and n < 50 { return safe(n) } return 0 }
fn quarters(n: int) -> int
  ensure result >= 0
{ if n < 0 { return 0 } return n - shop.quarter(n) }
pub fn shown(n: int) uses io { say(n) }
fn say(n: int) { print(n) }
pub fn quiet(n: int) -> int { return deep(n) }
fn deep(n: int) -> int { return deeper(n) +% 1 }
fn deeper(n: int) -> int { return n *% 3 }
fn change(mut xs: [int], n: int) { xs.push(n) }
fn changes() -> int { var xs = [1, 2] change(mut xs, 3) return ends(xs) }
fn by_fn(f: fn(int) -> int, n: int) -> int { return f(n) }
fn closures(n: int) -> int { return by_fn(deeper, n) +% by_fn(|x| x +% n, 2) }
fn errors(n: int) -> int or str { let a = shop.picks(n)? return a +% 1 }
fn got(n: int) -> int { return errors(n) ?? 0 }
fn items() -> [shop.Item] { return [shop.Item { name: "a", count: 3 }, shop.Item { name: "b" }] }
fn trade() -> int { let xs = items() let n = shop.look(xs) return n +% shop.count_of(xs) }
fn boxes() -> int { return shop.Box { w: 3 }.area() +% area_all(shop.Tile { t: 1 }) }
struct Held { n: int
  mut fn drop() { noted(self.n) }
}
fn noted(n: int) { let _a = n }
fn holds(n: int) -> int { let h = Held { n: n } return h.n }
pub fn holder(n: int) -> int { return holds(n) }
fn step() -> int { return 2 }
fn extra(n: int, by: int = step()) -> int { return n *% by }
fn extras() -> int { return extra(2) +% extra(3) }
fn own_list() -> int { let xs = [1, 2] return sum(xs) +% sum(xs) }
fn own_lists() -> int { let xs = [1, 2] return ends(xs) +% passes(xs) +% xs.len }
fn held(xs: [int]) -> int { return xs.len }
fn own_held() -> int { let xs = [1, 2] let n = held(xs) return n +% xs.len }
fn glance(h: Held) -> int { return h.n }
fn own_glance() -> int { let h = Held { n: 1 } return glance(h) +% h.n }
struct Shared { n: int
  mut fn drop() { let a = AtomicI64.new(1) a.fetch_add(1) }
}
struct Loud { n: int
  pub fn add(o: Loud) -> Loud uses io { print(1) return Loud { n: o.n } }
}
fn a_shape(n: int) -> shop.Shape { if n > 3 { return shop.Tile { t: n } } return shop.Box { w: n } }
fn names() -> int { let t = shop.Tile { t: "x" } let s: shop.Shape = t return s.area() }
pub fn area_all(s: shop.Shape) -> int { return s.area() }
pub fn traded() -> int { return trade() }
fn main() {
  var c = Counter {}
  c.add("x")
  print(holder(1) +% extras() +% own_list() +% own_lists() +% own_held() +% own_glance() +% area_all(a_shape(5)) +% names())
  shown(c.total() +% changes() +% closures(4) +% got(50) +% trade() +% boxes() +% area_of(Dot { x: 2 }))
  print(uses_safe(3) +% quarters(9) +% quiet(1) +% shop.words())
}
"""

# (what is new, which file, old text, new text). Every edit is about something that the answer for another function depends on.
EDITS = [
    # what bodies do counts for those that call them
    ("prints", "main", "let _a = n }", "print(n) }"),  # in a `drop`, which nobody calls by name
    ("prints for a pub fn", "main", "return n *% 3 }", "print(n) return n *% 3 }"),
    ("prints in a template", "shop", 'log("n") return xs.len', 'print("n") return xs.len'),
    ("prints below a template", "shop", "let _n = s.len }", "print(s) }"),
    ("prints behind an interface", "shop", "let _n = 1 }", 'print("t") }'),
    ("prints no longer", "main", "{ print(n) }", "{ let _n = n }"),
    ("a contract that prints", "main", "return n >= 0 and n < 100 }", "print(n) return n >= 0 and n < 100 }"),
    ("a contract with an atomic", "main", "return n >= 0 and n < 100 }", "let a = AtomicI64.new(1) return n >= 0 and n < 100 and a.load() == 1 }"),
    ("a contract with an atomic in a drop", "main", "return n >= 0 and n < 100 }", "let a = Shared { n: 1 } return n >= 0 and n < 100 and a.n == 1 }"),
    ("a contract that goes round", "main", "return n >= 0 and n < 100 }", "return n >= 0 and n < 100 and uses_safe(0) == 1 }"),
    # what is proven counts, too
    ("a contract asks for less", "main", "return n >= 0 and n < 100 }", "return n >= 0 and n < 90 }"),
    ("a contract asks for more", "main", "return n >= 0 and n < 100 }", "return n >= 0 and n < 10 }"),
    ("a contract is not followed", "main", "return n >= 0 and n < 100 }", "var m = n while m > 200 { m = m - 1 } return m >= 0 and m < 100 }"),
    ("a promise breaks", "main", "{ return n + 1 }", "{ return n - 1 }"),
    ("a promise is not kept elsewhere", "shop", "{ return n / 2 }", "{ return n / 2 + 1 }"),
    ("a promise is kept in another way", "shop", "{ return n / 2 }", "{ return n / 4 }"),
    ("a promise says less", "shop", "ensure result <= n and result >= 0\n{ return half", "ensure result >= 0\n{ return half"),
    ("a template promises less", "shop", "  ensure result == n\n", "  ensure result >= 0\n"),
    ("another function counts on that promise", "main", "return n - shop.quarter(n) }", "let q = shop.quarter(n) return n - q }"),
    ("asks for more", "shop", "  require n >= 0\n  ensure result <= n and result >= 0\n{ return half", "  require n > 9\n  ensure result <= n and result >= 0\n{ return half"),
    ("asks for something new", "main", "fn deep(n: int) -> int {", "fn deep(n: int) -> int\n  require n > 0\n{"),
    # what the parameters are
    ("a parameter is kept", "main", "{ var s = 0 for x in xs", "{ var s = 0 let _k = [xs] for x in xs"),
    ("a parameter is kept, and only that", "main", "{ return xs.len }\nfn own_held", "{ let k = [xs] return k.len }\nfn own_held"),
    ("a parameter is kept that cannot be copied", "main", "{ return h.n }\nfn own_glance", "{ let k = [h] return k.len }\nfn own_glance"),
    ("a parameter is changed", "main", "fn sum(xs: [int])", "fn sum(mut xs: [int])"),
    ("another type", "main", "fn deeper(n: int)", "fn deeper(n: i32)"),
    ("another result", "main", "fn step() -> int { return 2 }", 'fn step() -> str { return "2" }'),
    ("another default", "main", "by: int = step()", 'by: int = "x"'),
    ("no default", "main", "by: int = step()", "by: int"),
    ("one more parameter", "shop", "pub fn look(items: [Item])", "pub fn look(items: [Item], n: int)"),
    ("one more parameter with a default", "shop", "pub fn look(items: [Item])", "pub fn look(items: [Item], n: int = LIMIT)"),
    ("an error may leave", "main", "fn step() -> int {", "fn step() -> int or str {"),
    ("no longer pub", "shop", "pub fn look(", "fn look("),
    ("another name", "main", "fn step()", "fn stop()"),
    ("the same name twice", "main", "fn step()", "fn deep(n: int) -> int { return n }\nfn step()"),
    ("one more kind of value", "main", 'shop.Tile { t: "x" }', "shop.Tile { t: Loud { n: 1 } }"),
    # what is no function
    ("a constant of another type", "shop", "LIMIT = 40", 'LIMIT = "x"'),
    ("a constant of another value", "shop", "LIMIT = 40", "LIMIT = 41"),
    ("a list of another type", "shop", '["a", "b"]', "[1.5]"),
    ("a field less", "shop", "{ name: str, count", "{ count"),
    ("a field more", "main", "struct Dot: Shape2 { x: int", "struct Dot: Shape2 { x: int, y: int"),
    ("a field of another type", "main", "struct Dot: Shape2 { x: int", "struct Dot: Shape2 { x: i32"),
    ("a field that ends", "main", "struct Dot: Shape2 { x: int", "struct Dot: Shape2 { x: int, h: Held = Held { n: 1 }"),
    ("no drop", "main", "  mut fn drop() { noted(self.n) }\n", ""),
    ("one more drop", "shop", "pub struct Box: Shape { w: int", "pub struct Box: Shape { w: int\n  mut fn drop() { print(1) }"),
    ("a method of another type", "shop", "fn worth(price: int) -> int {", "fn worth(price: i32) -> int {"),
    ("a method that changes", "main", "  fn total()", "  mut fn total()"),
    ("a method less", "main", "  fn total() -> int { return self.n +% self.seen.len }\n", ""),
    ("an interface asks for more", "main", "interface Shape2 {", "interface Shape2 { fn more() -> int\n "),
    ("an interface is not met", "shop", "struct Tile[T]: Shape", "struct Tile[T]"),
    ("a template of other limits", "shop", "fn count_of[T](xs: [T])", "fn count_of[T: Shape](xs: [T])"),
    ("another import", "main", 'as shop', 'as store'),
    # what the function itself says
    ("a hole", "main", "return deeper(n) +% 1", "return ???"),
    ("a mistake", "main", "return deeper(n) +% 1", "return deeper(n) +% q"),
    ("nothing comes back", "main", "return deeper(n) +% 1", ""),
    ("a test", "main", "fn main()", "@test fn tried() { assert(deep(1) == 4) }\nfn main()"),
    ("a comment", "main", "struct Held", "# about it\nstruct Held"),
    ("a line more", "main", "fn sum(", "\n\nfn sum("),
]


class Folder:
    def __init__(self, path):
        self.path = Path(path)
        self.texts = {"main": MAIN, "shop": SHOP}
        self.write()

    def write(self, name=None, text=None):
        for n, t in {**self.texts, **({name: text} if name else {})}.items():
            (self.path / f"{n}.klo").write_text(t, encoding="utf-8", newline="\n")

    def says(self, remember: bool):
        """(what is printed, what each function does, how many were not looked at)"""
        seen, out, real = [], io.StringIO(), front.Checked.__init__

        def keeps(checked, *args):
            real(checked, *args)
            seen.append(checked.typed)
        ns = Namespace(file=str(self.path / "main.klo"), project_path=None, include_dirs=(), enable_exts=(), disable_exts=(), copies=None, json_mode=True)
        front.Checked.__init__ = keeps
        try:
            with contextlib.redirect_stdout(out):
                check.check(ns, remember=remember)
        except Refused as no:
            return str(no.args), {}, 0
        finally:
            front.Checked.__init__ = real
        return out.getvalue(), effects(seen[-1]), sum(bool(tf.before) for tf in seen[0].functions.values())


class CommentsInCode(unittest.TestCase):
    def test_a_hash_in_a_character_is_not_a_comment(self):
        self.assertEqual(_code("fn f() { let h = '#' # note\n  h }\n"), [["fn", "f()", "{", "let", "h", "=", "'#'"], ["h", "}"]])


class MemoryTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        real, kept.cache_dir = kept.cache_dir, lambda: Path(folder.name)
        self.addCleanup(setattr, kept, "cache_dir", real)
        self.folder = Folder(folder.name)

    def same(self, what):
        said, does, _ = self.folder.says(True)
        want, all_do, _ = self.folder.says(False)
        self.assertEqual(want, said, what)
        self.assertEqual({name: all_do.get(name) for name in does}, does, what)

    def edits(self, some):
        self.assertIn('"ok": true', self.folder.says(False)[0])
        self.same("the first time")
        for what, name, old, new in some:
            text = self.folder.texts[name]
            self.assertEqual(1, text.count(old), f"{what}: {old}")
            self.folder.write(name, text.replace(old, new))
            self.same(what)
            self.same(f"{what}, and nothing else")
            self.folder.write()
            self.same(f"{what}, and back")

    def test_edits_1(self): self.edits(EDITS[::3])

    def test_edits_2(self): self.edits(EDITS[1::3])

    def test_edits_3(self): self.edits(EDITS[2::3])

    def test_little_is_looked_at(self):
        """An edit costs what it touches."""
        self.folder.says(True)
        every = self.folder.says(True)[2]
        self.assertGreater(every, 25)
        for more, name, old, new in ((1, "main", "return n *% 3 }", "return n *% 4 }"), (0, "main", "struct Held", "# about it\nstruct Held"),
                                     (1, "shop", "return WORDS.len", "return WORDS.len +% 1"), (0, "main", "fn main()", "@test fn tried() { }\nfn main()")):
            self.folder.write(name, self.folder.texts[name].replace(old, new))
            self.assertEqual(every - more, self.folder.says(True)[2], new)
            self.folder.write()
            self.folder.says(True)

    def test_what_goes_to_the_card(self):
        """The card gets the bodies of such functions and of all that they call, wherever they stand."""
        self.folder.texts["main"] = """
fn twice(n: int) -> int { return n *% 2 }
fn more(n: int) -> int { return twice(n) +% 1 }
fn alone(n: int) -> int { return n +% 1 }
struct Work { n: int
  @gpu
  fn go(mut v: [int]) { parallel for i in 0..v.len { v[i] = more(self.n) } }
}
@gpu
fn fill[T](mut v: [T], x: T) { parallel for i in 0..v.len { v[i] = x + twice(3) as T } }
@gpu
fn plain(mut v: [int]) { parallel for i in 0..v.len { v[i] = 7 } }
fn main() { var v = [0; 9]
  Work { n: alone(1) }.go(mut v)
  fill(mut v, 2)
  plain(mut v) }
"""
        self.folder.write()
        self.assertIn('"ok": true', self.folder.says(False)[0])
        for what in ("the first time", "again", "and again"):
            self.same(what)
        self.assertEqual(1, self.folder.says(True)[2], "only alone")
        self.folder.write("main", self.folder.texts["main"].replace("fill(mut v, 2)", "fill(mut v, 3)"))
        self.same("an edit elsewhere")

    def test_the_card_asks_for_what_was_not_looked_at(self):
        """A template is made for the card by an edit elsewhere: the bodies behind it were left out before, and now they are needed."""
        self.folder.texts["main"] = '''fn helper(x: int) -> int {
  let v = [1, 2, 3]
  return v[0] + x
}
fn wrap[T](x: T) -> int { return helper(1) }
@gpu fn g(mut a: [int]) { parallel for i in 0..a.len { a[i] = 1 } }
fn main() {
  var a = [1, 2]
  g(mut a)
  print(a, helper(2), wrap(3))
}
'''
        self.folder.write()
        self.same("the first time")
        self.folder.write("main", self.folder.texts["main"].replace("a[i] = 1 }", "a[i] = wrap(i) }"))
        self.same("the card needs more")

    def test_what_is_kept_may_be_broken(self):
        """Whatever stands in those files, the answer is the same."""
        prelude._program.cache_clear()
        want = self.folder.says(True)[0]
        kept_files = [f for f in self.folder.path.iterdir() if f.suffix in (".tree", ".bin")]
        self.assertEqual(3, len(kept_files))  # the library, the larger file, and what was found
        for change in (lambda b: b[:len(b) // 2], lambda b: b[:16], lambda b: b"", lambda b: b[:16] + b"c" * 40, lambda b: b[:40] + bytes(len(b))):
            for f in kept_files:
                f.write_bytes(change(f.read_bytes()))
            prelude._program.cache_clear()
            self.assertEqual(want, self.folder.says(True)[0])

    def test_indirect_fn_ref_require_cache_parity(self):
        """Warm cache matches cold check when a function with `require` becomes referenced for an indirect call."""
        good = """fn need(n: int) -> int require n > 0 { n }
fn good(n: int) -> int { n }
fn apply(f: fn(int) -> int) -> int { f(0) }
fn main() { print(apply(good)) }
"""
        self.folder.texts["main"] = good
        self.folder.write()
        self.same("initial indirect good")
        self.folder.write("main", good.replace("apply(good)", "apply(need)"))
        warm, _, _ = self.folder.says(True)
        cold, _, _ = self.folder.says(False)
        self.assertEqual(warm, cold)
        self.assertIn('"broken": true', warm)
        # Second warm run must still fail identically
        warm2, _, _ = self.folder.says(True)
        self.assertEqual(warm2, cold)
        # Reverse case: cached helper holds fn_ref to `need`, while `apply` changes
        rev = """fn need(n: int) -> int require n > 0 { n }
fn passer() -> fn(int) -> int { need }
fn apply(f: fn(int) -> int) -> int { f(1) }
fn main() { print(apply(passer())) }
"""
        self.folder.texts["main"] = rev
        self.folder.write()
        self.same("reverse initial")
        self.folder.write("main", rev.replace("f(1)", "f(0)"))
        self.same("reverse broken")

    def test_old_things_go_away(self):
        old, new = self.folder.path / "a.obj", self.folder.path / "b.obj"
        for f, age in ((old, start.KEPT + 60), (new, start.KEPT - 60)):
            f.write_text("x")
            os.utime(f, (time.time() - age,) * 2)
        start.sweep(str(self.folder.path))
        self.assertEqual((False, True), (old.exists(), new.exists()))
        old.write_text("x")
        os.utime(old, (time.time() - start.KEPT - 60,) * 2)
        start.sweep(str(self.folder.path))
        self.assertTrue(old.exists(), "once a day is enough")
        stopped, running = self.folder.path / "tmpstopped", self.folder.path / "tmprunning"
        stopped.mkdir()
        running.mkdir()
        os.utime(stopped, (time.time() - start.STALE_TMP - 60,) * 2)
        start.sweep(str(self.folder.path))
        self.assertEqual((False, True), (stopped.exists(), running.exists()), "a temp folder left by a stopped command goes after an hour")

    def test_live_temp_lease_survives_sweep(self):
        """A temp folder whose `.kaelo-active` names a live process is not deleted; a dead lease does not protect it."""
        busy, stale = self.folder.path / "tmpbusy", self.folder.path / "tmpstalelease"
        for folder, owner in ((busy, os.getpid()), (stale, 0)):
            folder.mkdir()
            (folder / ".kaelo-active").write_text(str(owner), encoding="ascii")
            os.utime(folder, (time.time() - start.STALE_TMP - 60,) * 2)
        start.sweep(str(self.folder.path))
        self.assertTrue(busy.exists(), "a live owner keeps its temp folder")
        self.assertFalse(stale.exists(), "an invalid or dead lease is still cleaned after an hour")

    def test_workdir_prefix_and_daily_lease(self):
        """The one-hour sweep covers kaelo-work-* as well as tmp*, and the daily sweep respects live leases."""
        path = self.folder.path
        live, dead = path / "kaelo-work-live", path / "kaelo-work-dead"
        for folder, owner in ((live, os.getpid()), (dead, 0)):
            folder.mkdir()
            (folder / ".kaelo-active").write_text(str(owner), encoding="ascii")
            os.utime(folder, (time.time() - start.STALE_TMP - 60,) * 2)
        start.sweep(str(path))
        self.assertTrue(live.exists())
        self.assertFalse(dead.exists())
        long_live, long_dead = path / "cache-live", path / "cache-dead"
        for folder, owner in ((long_live, os.getpid()), (long_dead, 0)):
            folder.mkdir()
            (folder / ".kaelo-active").write_text(str(owner), encoding="ascii")
            os.utime(folder, (time.time() - start.KEPT - 60,) * 2)
        (path / "swept").unlink(missing_ok=True)
        start.sweep(str(path))
        self.assertTrue(long_live.exists(), "daily sweep must not delete a live lease")
        self.assertFalse(long_dead.exists(), "daily sweep removes old dead entries")


if __name__ == "__main__":
    unittest.main()
