"""tools/prove.py says "proven" only for what is true, and says it for the promises that people write."""
import itertools
import os
import random
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

from cases import check, kaelo
from interp.machine import ContractViolation, Interpreter
from tools import autotest
from tools.linear import Fuel, atom, both, either, eq, impossible, le, lt, negated, number, plus, solutions, times
from tools.prove import Prover
from tools.refute import refuted

PROVEN = """
fn total(xs: [int]) -> int
  require forall x in xs: x >= 0
  ensure result >= 0
{ var t = 0
  for x in xs { t += x }
  t }
fn index_of(xs: [int], want: int) -> usize?
  ensure result == None or (result ?? 0) < xs.len
{ for i, x in xs { if x == want { return i } }
  None }
fn gcd(a: int, b: int) -> int
  require a >= 0 and b >= 0
  ensure result >= 0
{ var x = a
  var y = b
  while y != 0 { let r = x % y
    x = y
    y = r }
  x }
fn fact(n: int) -> int
  require n >= 0
  ensure result >= 1
{ if n == 0 { 1 } else { n * fact(n - 1) } }
fn positive(xs: [int]) -> [int]
  ensure forall x in result: x > 0
  ensure result.len <= xs.len
{ var out: [int] = []
  for x in xs { if x > 0 { out.push(x) } }
  out }
fn doubled(xs: [int]) -> [int]
  ensure result.len == xs.len
{ xs.map(|x| x * 2) }
fn cut_out(v: [int]) -> int
  require v.len >= 3
  ensure v[1..3].len == 2
{ 0 }
fn small(xs: [int], top: int) -> [int]
  ensure forall x in result: x <= top
{ xs.filter(|x| x <= top) }
struct Stack { items: [int], most: usize
  mut fn push(x: int) -> bool
    require self.items.len <= self.most
    ensure self.items.len <= self.most
  { if self.items.len == self.most { return false }
    self.items.push(x)
    true } 
  fn free() -> usize
    require self.items.len <= self.most
    ensure result + self.items.len == self.most
  { self.most - self.items.len } }
fn find(xs: [int], want: int) -> usize?
  ensure result == None or (result ?? 0) < xs.len
{ var lo: usize = 0
  var hi = xs.len
  while lo < hi {
    let mid = lo + (hi - lo) / 2
    if xs[mid] == want { return mid }
    if xs[mid] < want { lo = mid + 1 } else { hi = mid }
  }
  None }
enum Level { Low, High }
fn level(x: int) -> Level
  ensure result == Level.High implies x > 10
{ if x > 10 { Level.High } else { Level.Low } }
fn pay(money: int, price: int) -> int or str
  require price > 0
  ensure result.is_err() or money >= price
{ if money < price { fail "not enough money" }
  money - price }
fn sort_two(mut a: int, mut b: int)
  ensure a <= b
  ensure a == old(a) and b == old(b) or a == old(b) and b == old(a)
{ if a > b { let t = a
    a = b
    b = t } }
fn twice_on_both_ways(v: [int], i: int, j: int, c: bool) -> int
  require i >= 0 and i < v.len as int and i == j
  ensure result == 0
{ if c { return v[i] - v[j] }
  v[i] - v[j] }
fn sort_small(mut a: i32, mut b: i32)
  require a > -1000 and a < 1000 and b > -1000 and b < 1000
  ensure a + b == old(a) + old(b)
{ if a > b { let t = a
    a = b
    b = t } }
fn zero(mut v: [int])
  ensure forall x in v: x == 0
  ensure v.len == old(v.len)
{ for i in 0..v.len { v[i] = 0 } }
fn search(v: [int], x: int) -> usize?
  require forall i in 1..v.len: v[i - 1] <= v[i]
  ensure match result { Some(i) => i < v.len and v[i] == x, None => forall y in v: y != x }
{ var lo: usize = 0
  var hi = v.len
  while lo < hi {
    let mid = lo + (hi - lo) / 2
    if v[mid] == x { return mid }
    if v[mid] < x { lo = mid + 1 } else { hi = mid }
  }
  None }
fn many_ways(a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int, i: int) -> int
  ensure result >= 0 and result <= 9
{ var n = 0
  if a > 0 { n += 1 }
  if b > 0 { n += 1 }
  if c > 0 { n += 1 }
  if d > 0 { n += 1 }
  if e > 0 { n += 1 }
  if f > 0 { n += 1 }
  if g > 0 { n += 1 }
  if h > 0 { n += 1 }
  if i > 0 { n += 1 }
  n }
fn few_rounds() -> int
  ensure result == 6
{ var s = 0
  for i in 0..4 { s += i }
  s }
fn swap(mut v: [int], i: usize, j: usize)
  require i < v.len and j < v.len
  ensure v[i] == old(v[j]) and v[j] == old(v[i])
{ let t = v[i]
  v[i] = v[j]
  v[j] = t }
fn climb(v: [int], k: usize) -> int
  require k > 0 and k < v.len
  require forall i in 1..v.len: v[i - 1] <= v[i]
  ensure result >= 0
{ v[k] - v[k - 1] }
fn guarded(v: [usize]) -> int
  ensure v.len > 3 implies v[3] >= 0
{ 0 }
"""

# Each of these is wrong for some input.
WRONG = """
fn half(x: int) -> int
  ensure result * 2 == x
{ x / 2 }
fn top(xs: [int]) -> int
  ensure forall x in xs: x <= result
{ var top = 0
  for x in xs { if x > top + 1 { top = x } }
  top }
fn count(n: int) -> int
  ensure result == n
{ var i = 0
  while i < n { i += 1 }
  i }
fn positive(xs: [int]) -> [int]
  ensure forall x in result: x > 0
{ xs.filter(|x| x >= 0) }
fn sides(xs: [int]) -> int
  ensure (forall x in xs: x > 0) or (forall x in xs: x <= 0)
{ 1 }
fn grows(xs: [int], mut ys: [int])
  ensure xs.len % 2 == 0
{ for x in xs {
    if ys.len > 0 { ys[0] = 5 }
    ys.push(1)
  } }
fn first(xs: [int]) -> int
  ensure xs[3] == xs[3]
{ 1 }
fn less(a: usize, b: usize) -> usize
  ensure a - b >= 0
{ a }
fn round(a: float) -> float
  ensure result == a
{ a }
fn small(x: int) -> int
  ensure result == x
{ x as i32 as int }
fn early(xs: [int]) -> int
  ensure result >= 0
{ for x in xs { if x < 5 { return x } }
  0 }
fn itself(n: int) -> int
  ensure result > 5
{ if n <= 0 { 0 } else { itself(n - 1) } }
fn uses(n: int) -> int
  ensure result > 5
{ itself(n) }
fn last(mut v: [int])
  ensure forall x in v: x == 0
{ for i in 0..v.len { if i > 0 { v[i] = 0 } } }
"""

# Reported after a review: each of them was once "proven", or could have been. `f` is the wrong one.
WRONG_ALONE = [
    """fn f(a: [int], v: [usize]) -> bool
  require a.len >= 3 and v.len >= 3
  require forall i in 0..v.len: v[i] < a.len
  require forall i in 1..v.len: a[v[i - 1]] <= a[v[i]]
  ensure v[0] <= v[2]
{ true }""",
    """fn f(x: int) -> int
  require forall i in 0..2: not (forall j in 0..2: j == 0)
  ensure forall k in 0..1: x == 42
{ x }""",
    """fn f(m: [[int]]) -> int
  require m.len > 0
  require forall row in m: not (forall x in row: x == 0)
  ensure m[0].len > 5
{ 0 }""",
    """fn f(a: [int], b: [int]) -> int
  require forall i in 0..2: not (a == b)
  ensure a.len != b.len
{ 0 }""",
    """fn f(a: [int], b: [int], m: [int]) -> int
  require m.len > 0
  require forall i in 0..m.len: m[i] > 0 implies not (a == b)
  ensure a.len != b.len
{ m[0] }""",
    """fn f(v: [int]) -> int
  ensure v[10..20].len >= 0
{ 0 }""",
    """fn f(x: float) -> int
  ensure (x as u8) >= 0
{ 0 }""",
    # What an `ensure` computes may leave its type, and then the program stops there.
    "fn f(x: u8) -> u8\n  ensure result + 1 > x\n{ x }",
    "fn f(x: int) -> int\n  ensure result + 1 > x\n{ x }",
    "fn f(x: int) -> int\n  ensure -result <= 9223372036854775807\n{ x }",
    "fn f(x: int) -> int\n  ensure result.abs() >= 0\n{ x }",
    "fn f(mut a: int, mut b: int)\n  ensure a + b == old(a) + old(b)\n{ let t = a\n  a = b\n  b = t }",
    """fn f()
  ensure forall i in -5..5: i >= 0
{ }""",
    """fn f(v: [int], mut k: int) -> int
  require v.len > 0 and k < 5
  require forall x in v: x > k
  ensure result > 50
{ k = 100
  v[0] }""",
    """fn f(v: [int]) -> int
  require v.len > 0
  require forall x in v: x >= v[0]
  ensure result > 50
{ v[0] }""",
    """fn f()
  ensure 1 / 0 == 0
{ }""",
    """fn f(y: int)
  require y == 0
  ensure 5 / y == 999
{ }""",
    """fn f(y: int)
  require y == 0
  ensure 5 % y == 999
{ }""",
    """fn f(v: [int])
  require v.len == 0
  ensure v[2] == 999
{ }""",
    """fn turn(mut n: int, c: int) -> bool { if c > 0 { n += 1
 return false }
 n += 10
 c > 5 }
fn f(x: int, c: int, mut n: int)
  ensure n == old(n) + 10
{ match x { 1 if turn(mut n, c) => {}, _ => {} } }""",
    """fn turn(mut n: int, c: int) -> bool
  ensure n == old(n) + 10
  ensure not result
{ n += 10
 false }
fn f(x: int, c: int, mut n: int)
  ensure n == old(n) + 10
{ match x { 1 if turn(mut n, c) => {}, _ => {} } }""",
    """fn next(mut n: int) -> int { n += 1
 n }
fn f(mut n: int)
  require n == 1
  ensure n == 4
{ n += next(mut n) }""",
    """fn next(mut n: usize) -> usize
  ensure n == old(n) + 1
{ n += 1
 n - 1 }
fn f(mut v: [int], mut n: usize)
  require n == 0 and v.len > 5
  ensure n == 2
{ v[next(mut n)] += 1 }""",
    """fn next(mut n: usize) -> usize
  ensure n == old(n) + 1 and result == old(n)
{ n += 1
 n - 1 }
fn f(mut v: [int], mut n: usize)
  require n == 0 and v.len > 5
  ensure n == 5
{ v[next(mut n)] = next(mut n) as int }""",
    """fn f() -> int
  ensure result == 0
{ var x = 0
 unsafe { x = 5 }
 x }""",
    """fn f(mut v: [int])
  require v.len == 2 and v[0] == 1
  ensure v[0] == 1
{ for mut x in v { x += 1 } }""",
    """fn f()
  ensure (if true { panic("a") } else { 1 }) == 2
{ }""",
    # an ensure that may stop the program itself, and elements that may be others
    'fn f(v: [usize]) -> int ensure v[100] >= 0 { 0 }',
    'fn f(v: [usize]) -> int ensure forall i in 0..10: v[i] >= 0 { 0 }',
    'fn f(y: int) -> int require y == 0 ensure 5 / y == 5 / y { 0 }',
    'fn f(y: usize) -> int require y == 0 ensure 1 / y >= 0 { 0 }',
    'fn f(s: str) -> int ensure s[5] >= 0 { 0 }',
    'fn f(s: str) -> int ensure s[3..5].len >= 0 { 0 }',
    'fn f(m: Map[str, usize]) -> int ensure m["x"] >= 0 { 0 }',
    'fn f(n: usize) -> int ensure (1 as usize) << n >= 0 { 0 }',
    'fn f(v: [usize]) -> int ensure v[7] > 0 or true { 0 }',
    'fn f(v: [usize]) -> int ensure (exists i in 0..9: v[i] > 0) or true { 0 }',
    'fn f(mut v: [int], i: usize, j: usize) require i < v.len and j < v.len ensure v[i] == old(v[i]) { v[j] = 5 }',
    'fn f(v: [int], i: usize, j: usize) -> int require i < v.len and j < v.len ensure result == 0 { v[i] - v[j] }',
    'fn f(v: [int], i: usize) -> int require i + 1 < v.len require forall k in 1..v.len - 1: v[k - 1] <= v[k] ensure result >= 0 { v[i + 1] - v[i] }',
    # conditional forall assumptions must not leak onto the unselected branch
    'fn f(a: [int], b: [int], flag: bool) -> int require a.len > 0 require forall x in (if flag { a } else { b }): x > 0 ensure result > 0 { a[0] }',
    'fn f(a: [int], b: [int], flag: bool) -> int require b.len > 0 require forall x in (if flag { a } else { b }): x > 0 ensure result > 0 { b[0] }',
    'fn f(a: [int], flag: bool) -> bool require a.len == 2 require forall i in 1..(if flag { a.len } else { 1 }): a[i - 1] <= a[i] ensure result { a[0] <= a[1] }',
    'fn f(a: [int], flag: bool) -> bool require a.len == 2 require forall i in (if flag { 1 } else { a.len })..a.len: a[i - 1] <= a[i] ensure result { a[0] <= a[1] }',
    'fn f(a: [int], b: [int], flag: bool) -> int require a.len == 2 and b.len == 2 require forall i in 0..2: (if flag { a } else { b })[i] > 0 ensure result > 0 { a[0] }',
    'fn f(a: [int], flag: bool) -> bool require a.len == 2 require forall i in 1..(if flag { a.len } else { 1 }): a[i - 1] <= a[i] ensure not flag { a[0] <= a[1] }',
]

BROKEN = """
struct Account { money: int
  mut fn withdraw(amount: int) -> bool
    require amount > 0
    ensure self.money >= 0
  { if amount > self.money + 1 { return false }
    self.money -= amount
    true } }
enum Shape { Circle(int), Rect(int, int), Empty }
fn area(s: Shape) -> int
  ensure result >= 0
{ match s { Circle(r) => 3 * r * r, Rect(w, h) => w * h, Empty => 0 } }
fn insert(mut v: [int], x: int)
  require forall i in 1..v.len: v[i - 1] <= v[i]
  ensure forall i in 1..v.len: v[i - 1] <= v[i]
{ v.push(x) }
fn first(v: [int]) -> int?
  ensure result == None or (result ?? 0) > 0
{ if v.is_empty() { None } else { v[0] } }
fn find(v: [int], x: int) -> usize
  require forall i in 1..v.len: v[i - 1] < v[i]
  ensure result == v.len or v[result] == x
{ var lo: usize = 0
  var hi = v.len
  while lo < hi { let mid = (lo + hi) / 2
    if v[mid] < x { lo = mid + 1 } else { hi = mid } }
  lo }
fn triangle(n: int) -> int
  require n >= 0 and n < 1000
  ensure result == n * (n + 1) / 2
{ var t = 0
  for i in 0..n { t += i }
  t }
fn length(s: str, n: usize) -> usize
  ensure result <= 10
{ if n > s.len { 0 } else { s.len } }
fn rare(x: int) -> int
  ensure result != 48213377
{ x + 1 }
fn short(x: int) -> int
  ensure result == x
{ x as i32 as int }
fn largest(x: int) -> int
  ensure result + 1 > x
{ x }
fn need(x: int) -> int
  require x != 77
{ x }
fn many(x: int) -> int { need(x * 7) }
"""
CALLS = """
fn root(x: int) -> int
  require x >= 0
{ x }
fn fine(x: int) -> int { if x > 3 { root(x) } else { root(3 - x) } }
fn wrong(x: int) -> int { root(x - 1) }
fn main() { print(fine(1), wrong(2)) }
"""


CALLING = """
struct Point { x: int, y: int }
fn even(x: int) -> bool { x % 2 == 0 }
fn high(a: int, b: int) -> int { if a > b { a } else { b } }
fn over(x: int) -> int { 10 / x }
fn slow(x: int) -> int
{ var i = x
  while i != 3 { i = i }
  7 }
fn never(x: int) -> int
  ensure false
{ while true { }
  0 }
fn need(a: [int], b: [int], x: int) -> int
  require a == b
{ x }
fn one_of(a: [int], b: [int], c: [int]) -> bool { a == b or a == c }

fn same(p: Point) -> Point
  ensure result == p
{ Point { x: p.x, y: p.y } }
fn twice(x: int) -> int
  require x > 0 and x < 1000
  ensure even(result)
{ x * 2 }
fn half(x: int) -> int
  require even(x)
  ensure result * 2 == x
{ x / 2 }
fn both(x: int) -> int
  require x > 0 and x < 1000
{ half(twice(x)) }
fn clamp(x: int, y: int) -> int
  ensure result == high(x, y)
{ if x < y { return y }
  x }
fn copy(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == a
{ for i in 0..a.len { out[i] = a[i] } }
fn copied(a: [int]) -> int
{ var b = [0; a.len]
  copy(a, mut b)
  need(b, a, 1) }
fn turned(a: [int], b: [int])
  require a == b
  ensure b == a and a.len == b.len
{ }

fn not_swapped(p: Point) -> Point
  ensure result == p
{ Point { x: p.y, y: p.x } }
fn not_without_a_stop(x: int) -> int
  ensure over(x) == over(x)
{ x }
fn not_without_an_end(x: int) -> int
  ensure slow(x) == 7
{ x }
fn not_after_never(x: int) -> int
  ensure never(x) == 1
{ x }
fn not_all(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == a
{ for i in 1..a.len { out[i] = a[i] } }
fn not_as_long(a: [int], b: [int])
  require forall i in 0..a.len: i < b.len and a[i] == b[i]
  ensure a == b
{ }
fn not_other(a: [int], b: [int])
  require a.len == b.len
  ensure a != b
{ }
fn not_beyond(a: [int], b: [int])
  require a.len == b.len
  require forall i in 0..3: i < a.len and a[i] == b[i]
  ensure forall i in 0..3: need(a, b, i) == i
{ }
fn not_mixed(a: [int], b: [int], c: [int])
  require a.len == b.len and a.len == c.len
  require forall i in 0..a.len: a[i] == b[i] or a[i] == c[i]
  ensure one_of(a, b, c)
{ }
"""


class Proofs(unittest.TestCase):
    def promises(self, source):
        typed, wrong = check(source)
        self.assertEqual([], [d.message for d in wrong])
        prover = Prover(typed)
        return {n: prover.promises(n) for n in typed.functions}

    def test_what_is_proven(self):
        found = [(n, p.text) for n, (own, _) in self.promises(PROVEN + "fn main() {}").items() for p in own if not p.proven]
        self.assertEqual([], found)

    def test_what_is_wrong_is_never_proven(self):
        found = [(n, p.text) for n, (own, _) in self.promises(WRONG + "fn main() {}").items() for p in own if p.proven]
        self.assertEqual([], found)

    def test_a_contract_that_calls_functions(self):
        """What such a function gives is read from its body, unless it may stop the program or never come to an end."""
        found = {n: [p.proven for p in (*own, *calls)] for n, (own, calls) in self.promises(CALLING + "fn main() {}").items() if own or calls}
        for name, proven in found.items():
            with self.subTest(name):
                self.assertEqual({not name.startswith("not_")}, set(proven))

    def test_short_functions_without_a_promise(self):
        """They are followed where they are called; what depends on more than their body says stays unproven."""
        found = self.promises("""fn clamp(x: int, low: int, high: int) -> int { if x < low { low } else if x > high { high } else { x } }
fn price(kind: int) -> int { match kind { 0 => 5, 1 => 9, _ => 12 } }
fn twice(kind: int) -> int { price(kind) * 2 }
fn at(v: [int], i: usize) -> int require i < v.len { v[i] }
fn last(v: [int]) -> int { v[v.len - 1] }
fn grow(mut v: [int]) -> int { v.push(1)
 1 }
fn down(n: int) -> int { if n <= 0 { 0 } else { down(n - 1) } }
fn a(x: int) -> int ensure 0 <= result and result <= 10 { clamp(x, 0, 10) }
fn b(kind: int) -> int ensure result >= 10 and result <= 24 { twice(kind) }
fn c(v: [int], x: int) -> int require v.len > 10 { at(v, clamp(x, 0, 10) as usize) }
fn d(v: [int]) -> int ensure v.len > 0 { last(v) }
fn not_a(x: int) -> int ensure result < 10 { clamp(x, 0, 10) }
fn not_b(kind: int) -> int ensure result != 18 { twice(kind) }
fn not_c(v: [int], x: int) -> int require v.len > 9 { at(v, clamp(x, 0, 10) as usize) }
fn not_d(v: [int]) -> int require v.len < 9 { var w = v.clone()
 let n = w.len
 grow(mut w)
 at(w, n + 1) }
fn not_e(n: int) -> int ensure result == 0 { down(n) }
fn main() {}
""")
        for name, (own, calls) in found.items():
            if own or calls:
                with self.subTest(name):
                    self.assertEqual({not name.startswith("not_")}, {p.proven for p in (*own, *calls)})

    def test_what_a_review_found(self):
        for source in WRONG_ALONE:
            with self.subTest(source):
                self.assertFalse(any(p.proven for p in self.promises(source + "\nfn main() {}")["f"][0]))

    def test_values_that_a_require_asks_for(self):
        """autotest.py has to find values that keep the `require`, and it stops in time."""
        source = PROVEN + """fn part(v: [int], lo: usize, hi: usize) -> int
  require lo <= hi and hi < v.len
{ 1 }
fn walk(next: Map[int, int]) -> int
{ var at = 0
  while next.contains(at) { at = next[at] }
  at }
fn main() {}"""
        typed, _ = check(source)
        for name in ("total", "search", "swap", "climb", "part"):
            with self.subTest(name):
                found = autotest.find(typed, typed.functions[name].ast.span.file, cases=50, only=lambda n: n == name)
                self.assertGreaterEqual(found.calls - found.refused, 50)
        start = time.perf_counter()
        autotest.find(typed, typed.functions["walk"].ast.span.file, cases=50, seconds=2, only=lambda n: n == "walk")
        self.assertLess(time.perf_counter() - start, 15)

    def broken(self, source):
        """{function: the calls that broke a promise of it}"""
        typed, wrong = check(source + "fn main() {}")
        self.assertEqual([], [d.message for d in wrong])
        prover = Prover(typed)
        own = [n for n in typed.functions if typed.functions[n].module_id != "$std"]
        return prover, {n: [f.call for _, f in found] for n, found in refuted(typed, typed.functions["main"].ast.span.file, prover, own).items()}

    def test_for_which_input_a_promise_is_broken(self):
        prover, found = self.broken(BROKEN)
        self.assertEqual({n for n, (own, calls) in prover.done.items() if not all(p.proven for p in (*own, *calls))} - {"need"}, {n for n in found if found[n]})
        self.assertEqual((["rare(48213376)"], ["many(11)"], ["area(Rect(1, -1))"], ["largest(9223372036854775807)"]),
                         (found["rare"], found["many"], found["area"], found["largest"]))

    def test_each_place_that_breaks_a_require(self):
        """The line that is named is the one whose call broke it."""
        prover, _ = self.broken("""
fn need(n: int) -> int
  require n > 0
{ n }
fn f(n: int) -> int { let x = need(5)
  let y = need(n)
  if n > 100 { return need(n - 1000) }
  x + y }
""")
        found = refuted(prover.typed, prover.typed.functions["main"].ast.span.file, prover, ["f"])["f"]
        self.assertEqual([(6, "f(0)"), (7, "f(101)")], [(promise.line, finding.call) for promise, finding in found])

    def test_no_input_is_blamed_without_a_reason(self):
        """Promises that hold, though the prover cannot say so."""
        prover, found = self.broken("""
fn product(a: int, b: int) -> int
  require a > 1 and b > 1 and a < 100 and b < 100
  ensure result != 11
{ a * b }
fn sum(n: int) -> int
  require n >= 0 and n < 100
  ensure result == n * (n + 1) / 2
{ var t = 0
  for i in 0..n + 1 { t += i }
  t }
fn wrong_inside(x: int) -> int
  ensure result == 5
{ x }
fn calls(x: int) -> int
  ensure result == 5
{ if x == 5 { wrong_inside(x) } else { wrong_inside(5) } }
""")
        self.assertEqual([False] * 3, [prover.done[n][0][0].proven for n in ("product", "sum", "calls")])
        self.assertEqual({"wrong_inside"}, {n for n in found if found[n]})

    def test_nothing_outside_is_touched(self):
        """autotest.py calls functions with values that nobody chose: none of them may write a file, wait or end the test."""
        typed, wrong = check("""fn save(n: int) -> int { if n >= 0 { fs.write_file(f"never_{n}.txt", "x") ?? 0 }
 5 / (n + 100) }
fn quit(n: int) -> int { if n > 5 { exit(3) }
 n }
fn main() {}""")
        self.assertEqual([], [d.message for d in wrong])
        there = Path.cwd()
        with tempfile.TemporaryDirectory() as folder:
            os.chdir(folder)
            try:
                found = autotest.find(typed, typed.functions["save"].ast.span.file, cases=50)
                self.assertEqual([], os.listdir())
            finally:
                os.chdir(there)
        self.assertEqual({"save", "quit"}, found.reaching)

    def test_a_call_keeps_the_require(self):
        found = self.promises(CALLS)
        self.assertEqual([True, True], [p.proven for p in found["fine"][1]])
        self.assertEqual([False], [p.proven for p in found["wrong"][1]])

    def test_conditional_forall_and_parallel_calls(self):
        """A conditional forall holds only when its condition is known; unfollowed bodies still report called requires."""
        forced = self.promises("""
fn pick_each(a: [int], b: [int], flag: bool) -> int
  require flag and a.len > 0
  require forall x in (if flag { a } else { b }): x > 0
  ensure result > 0
{ a[0] }
fn pick_order(a: [int], flag: bool) -> bool
  require flag and a.len == 2
  require forall i in 1..(if flag { a.len } else { 1 }): a[i - 1] <= a[i]
  ensure result
{ a[0] <= a[1] }
""")
        self.assertEqual([True], [p.proven for p in forced["pick_each"][0]])
        self.assertEqual([True], [p.proven for p in forced["pick_order"][0]])

        par = self.promises("""
fn pos(x: int) -> int
  require x > 0
{ x }
fn parallel_case() -> int {
  var a = [0; 1]
  parallel for i in 0..a.len { a[i] = pos(0) }
  a[0]
}
""")
        self.assertEqual([(False, "pos: require x > 0")], [(p.proven, p.text) for p in par["parallel_case"][1]])

    def test_guarded_conditional_forall(self):
        """Conditional forall facts apply on branches where their guard holds, and never leak across branches."""
        good = self.promises("""
fn select_pos(a: [int], b: [int], flag: bool) -> int
  require a.len > 0 and b.len > 0
  require forall x in (if flag { a } else { b }): x > 0
  ensure result > 0
{ if flag { a[0] } else { b[0] } }
fn select_pos_flip(a: [int], b: [int], flag: bool) -> int
  require a.len > 0 and b.len > 0
  require forall x in (if flag { a } else { b }): x > 0
  ensure result > 0
{ if not flag { b[0] } else { a[0] } }
fn guarded_order(a: [int], flag: bool) -> bool
  require a.len >= 2
  require forall i in 1..(if flag { a.len } else { 1 }): a[i - 1] <= a[i]
  ensure result
{ if flag { a[0] <= a[1] } else { true } }
""")
        for name in ("select_pos", "select_pos_flip", "guarded_order"):
            self.assertEqual([True], [p.proven for p in good[name][0]], name)

        prover, found = self.broken("""
fn pick_wrong(a: [int], b: [int], flag: bool) -> int
  require a.len > 0 and b.len > 0
  require forall x in (if flag { a } else { b }): x > 0
  ensure result > 0
{ a[0] }
fn leak_order(a: [int], flag: bool) -> bool
  require a.len >= 2
  require forall i in 1..(if flag { a.len } else { 1 }): a[i - 1] <= a[i]
  ensure result
{ if flag { let ok = a[0] <= a[1]
    ok } else { a[0] <= a[1] } }
""")
        for name in ("pick_wrong", "leak_order"):
            self.assertEqual([False], [p.proven for p in prover.done[name][0]], name)
            self.assertTrue(found.get(name), name)

    def test_pointwise_loop_equivalence(self):
        """Pure element-wise loops prove equivalence against a reference function, while buggy or partial ones fail."""
        good = self.promises("""
fn plain_blur(a: [int]) -> [int] {
  var out = [0; a.len]
  for i in 0..a.len {
    let left = if i > 0 { a[i - 1] } else { 0 }
    out[i] = left / 2 + a[i] / 2
  }
  out
}
@gpu
fn blur_gpu(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == plain_blur(a)
{
  parallel for i in 0..out.len {
    let left = if i > 0 { a[i - 1] } else { 0 }
    out[i] = left / 2 + a[i] / 2
  }
}
fn blur_seq(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == plain_blur(a)
{
  for i in 0..out.len {
    let left = if i > 0 { a[i - 1] } else { 0 }
    out[i] = left / 2 + a[i] / 2
  }
}
fn plain_two(a: [int]) -> [int] {
  var out = [0; a.len]
  for i in 0..a.len { out[i] = 2 }
  out
}
fn overwrite_ok(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == plain_two(a)
{
  parallel for i in 0..out.len {
    out[i] = 1
    out[i] = 2
  }
}
""")
        for name in ("blur_gpu", "blur_seq", "overwrite_ok"):
            self.assertEqual([True], [p.proven for p in good[name][0]], name)

        prover, found = self.broken("""
fn plain_blur(a: [int]) -> [int] {
  var out = [0; a.len]
  for i in 0..a.len {
    let left = if i > 0 { a[i - 1] } else { 0 }
    out[i] = left / 2 + a[i] / 2
  }
  out
}
@gpu
fn blur_buggy(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == plain_blur(a)
{
  parallel for i in 0..out.len {
    let left = if i > 1 { a[i - 1] } else { 0 }
    out[i] = left / 2 + a[i] / 2
  }
}
fn blur_partial(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == plain_blur(a)
{
  for i in 0..out.len {
    if i > 0 { out[i] = a[i - 1] / 2 + a[i] / 2 }
  }
}
fn plain_zero(a: [int]) -> [int] {
  var out = [0; a.len]
  for i in 0..a.len { out[i] = 0 }
  out
}
fn overwrite_bad(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == plain_zero(a)
{
  parallel for i in 0..out.len {
    out[i] = 1
    out[i] = 2
  }
}
fn bad_ref(a: [int]) -> [int] {
  var out = [0; a.len]
  for i in 0..a.len { out[i] = a[i + 10] }
  out
}
fn vs_oob_ref(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == bad_ref(a)
{
  parallel for i in 0..out.len { out[i] = a[i] }
}
fn ref_panics_at_1(a: [int]) -> [int] {
  var out = [0; a.len]
  for i in 0..a.len { out[i] = if i == 1 { a[100] } else { a[i] } }
  out
}
fn sneaky_forall(a: [int], mut out: [int])
  require a.len == out.len and a.len == 2
  ensure forall i in 0..1: out[i] == ref_panics_at_1(a)[i]
{
  parallel for i in 0..out.len { out[i] = a[i] }
}
fn slice_alias_for(mut a: [int])
  require forall x in a: x == 0
  ensure forall x in a: x == 0
{
  var s = a[0..a.len]
  for i in 0..s.len { s[i] = 77 }
}
fn slice_alias_par(mut a: [int])
  require forall x in a: x <= 0
  ensure forall x in a: x <= 0
{
  var s = a[0..a.len]
  parallel for i in 0..s.len { s[i] = 77 }
}
fn slice_alias_split(mut a: [int])
  require a.len >= 2
  require forall x in a: x <= 0
  ensure forall x in a: x <= 0
{
  let (l, r) = split_at(mut a, 1)
  for i in 0..l.len { l[i] = 77 }
  for i in 0..r.len { r[i] = 88 }
}
""")
        for name in ("blur_buggy", "blur_partial", "overwrite_bad", "vs_oob_ref", "sneaky_forall",
                     "slice_alias_for", "slice_alias_par", "slice_alias_split"):
            self.assertEqual([False], [p.proven for p in prover.done[name][0]], name)
            self.assertTrue(found.get(name), name)

    def test_pointwise_reduction_and_congruence(self):
        """Parallel reductions prove equivalence to sequential references when overflow-safe; pinned congruences prove."""
        good = self.promises("""
fn impossible_parity(x: int, y: int) -> int
  require x == 0
  require 3 * x - 2 * y == 1
  ensure result == 999
{ 0 }
fn plain_max(a: [int]) -> int {
  var best = 0
  for i in 0..a.len { best = best.max(a[i]) }
  best
}
fn fast_max(a: [int]) -> int
  ensure result == plain_max(a)
  ensure result >= 0
{
  var best = 0
  parallel for i in 0..a.len { best = best.max(a[i]) }
  best
}
fn plain_count(a: [int]) -> int {
  var c = 0
  for i in 0..a.len {
    if a[i] > 0 { c += 1 }
  }
  c
}
fn fast_count(a: [int]) -> int
  ensure result == plain_count(a)
  ensure result >= 0
{
  var c = 0
  parallel for i in 0..a.len { c += (a[i] > 0) as int }
  c
}
fn plain_sum2(a: [int]) -> int {
  var s = 0
  for i in 0..a.len { s += a[i] + a[i] }
  s
}
fn fast_sum2(a: [int]) -> int
  require a.len <= 1000
  require forall x in a: x >= -1000 and x <= 1000
  ensure result == plain_sum2(a)
{
  var s = 0
  parallel for i in 0..a.len { s += a[i] * 2 }
  s
}
""")
        self.assertEqual([True], [p.proven for p in good["impossible_parity"][0]])
        self.assertEqual([True, True], [p.proven for p in good["fast_max"][0]])
        self.assertEqual([True, True], [p.proven for p in good["fast_count"][0]])
        self.assertEqual([True], [p.proven for p in good["fast_sum2"][0]])

        prover, found = self.broken("""
fn plain_max(a: [int]) -> int {
  var best = 0
  for i in 0..a.len { best = best.max(a[i]) }
  best
}
fn fast_max_bug(a: [int]) -> int
  ensure result == plain_max(a)
{
  var best = 1
  parallel for i in 0..a.len { best = best.max(a[i]) }
  best
}
fn plain_count(a: [int]) -> int {
  var c = 0
  for i in 0..a.len {
    if a[i] > 0 { c += 1 }
  }
  c
}
fn fast_count_bug(a: [int]) -> int
  ensure result == plain_count(a)
{
  var c = 0
  parallel for i in 0..a.len {
    if a[i] >= 0 { c += 1 }
  }
  c
}
fn sneaky_mut(mut a: [int]) -> int
  require a.len > 0
  ensure result == plain_max(a)
{
  var best = 0
  parallel for i in 0..a.len { best = best.max(a[i]) }
  a[0] = 9999
  best
}
fn sneaky_branch(a: [int], flag: bool) -> int
  ensure result == plain_max(a)
{
  if flag {
    var best = 0
    parallel for i in 0..a.len { best = best.max(a[i]) }
    best
  } else {
    999
  }
}
fn plain_sum(a: [int]) -> int {
  var s = 0
  for i in 0..a.len { s += a[i] }
  s
}
fn fast_sum_unbounded(a: [int]) -> int
  ensure result == plain_sum(a)
{
  var s = 0
  parallel for i in 0..a.len { s += a[i] }
  s
}
""")
        for name in ("fast_max_bug", "fast_count_bug", "sneaky_mut", "sneaky_branch"):
            self.assertEqual([False], [p.proven for p in prover.done[name][0]], name)
            self.assertTrue(found.get(name), name)
        self.assertEqual([False], [p.proven for p in prover.done["fast_sum_unbounded"][0]])

        par_req = self.promises("""
fn pos(x: int) -> int
  require x > 0
{ x }
fn reduce_bad_call(a: [int]) -> int {
  var best = 0
  parallel for i in 0..a.len { best = best.max(pos(0)) }
  best
}
""")
        self.assertEqual([(False, "pos: require x > 0")], [(p.proven, p.text) for p in par_req["reduce_bad_call"][1]])

    def test_dbm_loop_invariants_and_advanced_maps(self):
        """R2 DBM/parity, R4 stronger while invariants, and R5 fused/interleaved/2D map equivalences prove soundly."""
        good = self.promises("""
fn dbm_chain(a: int, b: int, c: int, d: int, e: int) -> int
  require a < b and b < c and c < d and d < e and e <= a
  ensure result == 999
{ 0 }
fn dbm_eq_parity(a: int, b: int, c: int) -> int
  require a <= b and b <= a
  require a + b - 4 * c == 1
  ensure result == 999
{ 0 }
fn meet_in_middle(v: [int], target: int) -> usize
  ensure result <= v.len
{
  var lo: usize = 0
  var hi = v.len
  while lo < hi {
    if v[lo] < target { lo = lo + 1 } else { hi = hi - 1 }
  }
  lo
}
fn transfer(mut a: int, mut b: int) -> int
  require a >= 0 and b >= 0 and a < 1000 and b < 1000
  ensure result == old(a) + old(b)
{
  while b > 0 {
    let step = if b >= 3 { 3 } else { 1 }
    a = a + step
    b = b - step
  }
  a
}
fn zero_backwards(mut v: [int])
  ensure forall x in v: x == 0
  ensure v.len == old(v.len)
{
  var i = v.len
  while i > 0 {
    i = i - 1
    v[i] = 0
  }
}
fn plain_pipe(a: [int]) -> [int] {
  var tmp = [0; a.len]
  for i in 0..a.len { tmp[i] = a[i] / 2 + 1 }
  var out = [0; a.len]
  for i in 0..a.len { out[i] = tmp[i] * 2 }
  out
}
@gpu
fn fused_pipe(a: [int], mut out: [int])
  require a.len == out.len
  require forall x in a: x >= -1000 and x <= 1000
  ensure out == plain_pipe(a)
{
  parallel for i in 0..out.len { out[i] = (a[i] / 2 + 1) * 2 }
}
fn plain_interleave(a: [int], b: [int]) -> [int]
  require a.len == b.len
{
  var out = [0; a.len * 2]
  for i in 0..a.len {
    out[2 * i] = a[i]
    out[2 * i + 1] = b[i]
  }
  out
}
fn par_interleave(a: [int], b: [int], mut out: [int])
  require a.len == b.len and out.len == a.len * 2
  ensure out == plain_interleave(a, b)
{
  parallel for i in 0..a.len {
    out[2 * i] = a[i]
    out[2 * i + 1] = b[i]
  }
}
fn plain_mat(a: [int], rows: usize, cols: usize) -> [int]
  require rows > 0 and cols > 0 and a.len == rows * cols
{
  var out = [0; rows * cols]
  for i in 0..rows {
    for j in 0..cols {
      let left = if j > 0 { a[i * cols + j - 1] } else { 0 }
      out[i * cols + j] = left / 2 + a[i * cols + j] / 2
    }
  }
  out
}
fn par_mat(a: [int], mut out: [int], rows: usize, cols: usize)
  require rows > 0 and cols > 0 and a.len == rows * cols and out.len == rows * cols
  ensure out == plain_mat(a, rows, cols)
{
  parallel for i in 0..rows {
    for j in 0..cols {
      let left = if j > 0 { a[i * cols + j - 1] } else { 0 }
      out[i * cols + j] = left / 2 + a[i * cols + j] / 2
    }
  }
}
""")
        for name in ("dbm_chain", "dbm_eq_parity", "meet_in_middle", "transfer", "fused_pipe", "par_interleave", "par_mat"):
            self.assertEqual([True], [p.proven for p in good[name][0]], name)
        self.assertEqual([True, True], [p.proven for p in good["zero_backwards"][0]])

        prover, found = self.broken("""
fn plain_interleave(a: [int], b: [int]) -> [int]
  require a.len == b.len
{
  var out = [0; a.len * 2]
  for i in 0..a.len {
    out[2 * i] = a[i]
    out[2 * i + 1] = b[i]
  }
  out
}
fn par_interleave_bug(a: [int], b: [int], mut out: [int])
  require a.len == b.len and out.len == a.len * 2
  ensure out == plain_interleave(a, b)
{
  parallel for i in 0..a.len {
    out[2 * i] = b[i]
    out[2 * i + 1] = a[i]
  }
}
fn plain_mat(a: [int], rows: usize, cols: usize) -> [int]
  require rows > 0 and cols > 0 and a.len == rows * cols
{
  var out = [0; rows * cols]
  for i in 0..rows {
    for j in 0..cols {
      let left = if j > 0 { a[i * cols + j - 1] } else { 0 }
      out[i * cols + j] = left / 2 + a[i * cols + j] / 2
    }
  }
  out
}
fn par_mat_bug(a: [int], mut out: [int], rows: usize, cols: usize)
  require rows > 0 and cols > 0 and a.len == rows * cols and out.len == rows * cols
  ensure out == plain_mat(a, rows, cols)
{
  parallel for i in 0..rows {
    for j in 0..cols {
      let left = if j > 1 { a[i * cols + j - 1] } else { 0 }
      out[i * cols + j] = left / 2 + a[i * cols + j] / 2
    }
  }
}
""")
        for name in ("par_interleave_bug", "par_mat_bug"):
            self.assertEqual([False], [p.proven for p in prover.done[name][0]], name)
            self.assertTrue(found.get(name), name)

        # Transitive equal_lengths from `if` marks bounds_proven in sema for c[i] when a.len == b.len and b.len == c.len.
        typed, wrong = check("""
fn copy3(a: Slice[int], b: Slice[int], mut c: Slice[int]) {
  if a.len == b.len and b.len == c.len {
    for i in 0..a.len { c[i] = b[i] }
  }
}
fn main() {}
""")
        self.assertEqual([], wrong)
        self.assertGreaterEqual(len(typed.functions["copy3"].bounds_proven), 2)

    def test_float_interval_and_equivalence(self):
        """IEEE 754 directed-rounding float intervals and structural float map equivalences prove soundly."""
        good = self.promises("""
fn relu(x: float) -> float
  ensure result >= 0.0
  ensure not result.is_nan()
{ if x > 0.0 { x } else { 0.0 } }
fn clamp01(x: float) -> float
  ensure result >= 0.0 and result <= 1.0
  ensure result.is_finite()
{ x.max(0.0).min(1.0) }
fn safe_recip(x: float) -> float
  require x.is_finite()
  ensure result >= 0.0 and result <= 1.0
  ensure result.is_finite()
{ 1.0 / (x * x + 1.0) }
fn hypot1(x: float) -> float
  require x >= -1000.0 and x <= 1000.0
  ensure result >= 1.0
  ensure result.is_finite()
{ (x * x + 1.0).sqrt() }
fn clamp_f32(x: f32) -> f32
  ensure result >= 0.0 and result <= 1.0
{ if x < 0.0 { 0.0 } else if x > 1.0 { 1.0 } else if x.is_nan() { 0.0 } else { x } }
fn ok_sub(x: float) -> float
  require x.is_finite()
  ensure result == 0.0
{ x - x }
fn plain_blur_f(a: [float]) -> [float] {
  var out = [0.0; a.len]
  for i in 0..a.len {
    let left = if i > 0 { a[i - 1] } else { 0.0 }
    out[i] = left * 0.5 + a[i] * 0.5
  }
  out
}
@gpu
fn blur_f(a: [float], mut out: [float])
  require a.len == out.len
  require forall x in a: x.is_finite()
  ensure out == plain_blur_f(a)
{
  parallel for i in 0..out.len {
    let left = if i > 0 { a[i - 1] } else { 0.0 }
    out[i] = left * 0.5 + a[i] * 0.5
  }
}
fn relu_all(a: [float], mut out: [float])
  require a.len == out.len
  ensure forall x in out: x >= 0.0
{
  parallel for i in 0..out.len { out[i] = if a[i] > 0.0 { a[i] } else { 0.0 } }
}
""")
        for name in ("relu", "clamp01", "safe_recip", "hypot1"):
            self.assertEqual([True, True], [p.proven for p in good[name][0]], name)
        for name in ("clamp_f32", "ok_sub", "blur_f", "relu_all"):
            self.assertEqual([True], [p.proven for p in good[name][0]], name)

        prover, found = self.broken("""
fn bad_clamp(x: float) -> float
  ensure result >= 0.0 and result <= 1.0
{ if x < 0.0 { 0.0 } else if x > 1.0 { 1.0 } else { x } }
fn bad_sub(x: float) -> float
  require not x.is_nan()
  ensure result == 0.0
{ x - x }
fn plain_blur_f(a: [float]) -> [float] {
  var out = [0.0; a.len]
  for i in 0..a.len {
    let left = if i > 0 { a[i - 1] } else { 0.0 }
    out[i] = left * 0.5 + a[i] * 0.5
  }
  out
}
@gpu
fn blur_f_nan(a: [float], mut out: [float])
  require a.len == out.len
  ensure out == plain_blur_f(a)
{
  parallel for i in 0..out.len {
    let left = if i > 0 { a[i - 1] } else { 0.0 }
    out[i] = left * 0.5 + a[i] * 0.5
  }
}
@gpu
fn blur_f_bug(a: [float], mut out: [float])
  require a.len == out.len
  require forall x in a: x.is_finite()
  ensure out == plain_blur_f(a)
{
  parallel for i in 0..out.len {
    let left = if i > 1 { a[i - 1] } else { 0.0 }
    out[i] = left * 0.5 + a[i] * 0.5
  }
}
fn plain_sin(a: [float]) -> [float] {
  var out = [0.0; a.len]
  for i in 0..a.len { out[i] = a[i].sin() }
  out
}
@gpu
fn gpu_sin(a: [float], mut out: [float])
  require a.len == out.len
  require forall x in a: x.is_finite()
  ensure out == plain_sin(a)
{
  parallel for i in 0..out.len { out[i] = a[i].sin() }
}
""")
        for name in ("bad_clamp", "bad_sub", "blur_f_nan", "blur_f_bug", "gpu_sin"):
            self.assertEqual([False], [p.proven for p in prover.done[name][0]], name)
        self.assertTrue(found.get("blur_f_bug"))

    def test_float_reduction_bounds_and_nan_assign_safety(self):
        """Higham IEEE 754 float reduction error bounds, fbounds preservation, 2D int dims, and NaN assign safety."""
        import struct
        from tools import floats as fl

        good = self.promises("""
fn clamp01(x: float) -> float
  ensure result >= 0.0 and result <= 1.0 and result.is_finite()
{ x.max(0.0).min(1.0) }
fn fbounds_across_assign_and_call(x: float) -> float
  require x.is_finite()
  ensure result >= 0.0 and result <= 2.0 and result.is_finite()
{
  var k = 0
  k = 1
  let z = x - x
  z + clamp01(x) + clamp01(x)
}
fn seq_sum(a: [float]) -> float {
  var s = 0.0
  for i in 0..a.len { s += a[i] }
  s
}
fn par_sum_f64_ok(a: [float]) -> float
  require a.len <= 1000
  require forall x in a: x >= -10.0 and x <= 10.0
  ensure (result - seq_sum(a)).abs() <= 0.000001
{
  var s = 0.0
  parallel for i in 0..a.len { s += a[i] }
  s
}
fn seq_dot(a: [float], b: [float]) -> float {
  var s = 0.0
  for i in 0..a.len { s += a[i] * b[i] }
  s
}
fn par_dot_f64_ok(a: [float], b: [float]) -> float
  require a.len == b.len and a.len <= 1000
  require forall x in a: x >= -10.0 and x <= 10.0
  require forall y in b: y >= -10.0 and y <= 10.0
  ensure (result - seq_dot(a, b)).abs() <= 0.000001
{
  var s = 0.0
  parallel for i in 0..a.len { s += a[i] * b[i] }
  s
}
fn seq_sum_f32(a: [f32]) -> f32 {
  var s: f32 = 0.0
  for i in 0..a.len { s += a[i] }
  s
}
fn par_sum_f32_ok(a: [f32]) -> f32
  require a.len <= 100
  require forall x in a: x >= -1.0 and x <= 1.0
  ensure (result - seq_sum_f32(a)).abs() <= 0.002
{
  var s: f32 = 0.0
  parallel for i in 0..a.len { s += a[i] }
  s
}
fn seq_max(a: [float]) -> float {
  var m = 0.0
  for i in 0..a.len { m = m.max(a[i]) }
  m
}
fn par_max_f64_ok(a: [float]) -> float
  ensure result == seq_max(a)
{
  var m = 0.0
  parallel for i in 0..a.len { m = m.max(a[i]) }
  m
}
fn ref_2d_i64(a: [int], rows: int, cols: int) -> [int] {
  var out = [0; a.len]
  for r in 0..rows {
    for c in 0..cols { out[r * cols + c] = a[r * cols + c] + 1 }
  }
  out
}
fn loop_2d_i64_ok(a: [int], mut out: [int], rows: int, cols: int)
  require rows >= 0 and cols >= 0 and rows <= 8 and cols <= 8
  require a.len == rows * cols and out.len == rows * cols
  ensure out == ref_2d_i64(a, rows, cols)
{
  parallel for r in 0..rows {
    for c in 0..cols { out[r * cols + c] = a[r * cols + c] + 1 }
  }
}
fn ref_zero_f(a: [float]) -> [float] {
  var out = [0.0; a.len]
  for i in 0..a.len { out[i] = a[i] - a[i] }
  out
}
fn float_sub_self_finite_ok(a: [float], mut out: [float])
  require a.len == out.len and forall x in a: x.is_finite()
  ensure out == ref_zero_f(a)
{
  parallel for i in 0..out.len { out[i] = 0.0 }
}
""")
        for name in ("fbounds_across_assign_and_call", "par_sum_f64_ok", "par_dot_f64_ok",
                     "par_sum_f32_ok", "par_max_f64_ok", "loop_2d_i64_ok", "float_sub_self_finite_ok"):
            self.assertEqual([True], [p.proven for p in good[name][0]], name)

        bad = self.promises("""
fn nan_array_assign_no_false() -> bool
  ensure false
{
  let nan = (-1.0).sqrt()
  var a: [float; 2] = [nan; 2]
  var b: [float; 2] = [nan; 2]
  a[0] = 1.0
  b[1] = 1.0
  true
}
fn seq_sum(a: [float]) -> float {
  var s = 0.0
  for i in 0..a.len { s += a[i] }
  s
}
fn seq_sum_f32(a: [f32]) -> f32 {
  var s: f32 = 0.0
  for i in 0..a.len { s += a[i] }
  s
}
fn par_sum_f32_too_tight(a: [f32]) -> f32
  require a.len <= 100
  require forall x in a: x >= -1.0 and x <= 1.0
  ensure (result - seq_sum_f32(a)).abs() <= 0.000001
{
  var s: f32 = 0.0
  parallel for i in 0..a.len { s += a[i] }
  s
}
fn par_sum_unbounded_len(a: [float]) -> float
  require forall x in a: x >= -10.0 and x <= 10.0
  ensure (result - seq_sum(a)).abs() <= 0.000001
{
  var s = 0.0
  parallel for i in 0..a.len { s += a[i] }
  s
}
fn par_sum_overflow_risk(a: [float]) -> float
  require a.len <= 1000
  require forall x in a: x >= -1.0e307 and x <= 1.0e307
  ensure (result - seq_sum(a)).abs() <= 0.000001
{
  var s = 0.0
  parallel for i in 0..a.len { s += a[i] }
  s
}
fn par_sum_exact_eq_bad(a: [float]) -> float
  require a.len <= 1000
  require forall x in a: x >= -10.0 and x <= 10.0
  ensure result == seq_sum(a)
{
  var s = 0.0
  parallel for i in 0..a.len { s += a[i] }
  s
}
fn seq_max_pos0(a: [float]) -> float {
  var m = 0.0
  for i in 0..a.len { m = m.max(a[i]) }
  m
}
fn par_max_neg0_bug(a: [float]) -> float
  require a.len == 0
  ensure (1.0 / result) == (1.0 / seq_max_pos0(a))
{
  var m = -0.0
  for i in 0..a.len { m = m.max(a[i]) }
  m
}
fn par_sum_nan_possible(a: [float]) -> float
  require a.len <= 1000
  ensure (result - seq_sum(a)).abs() <= 0.000001
{
  var s = 0.0
  parallel for i in 0..a.len { s += a[i] }
  s
}
""")
        for name in ("nan_array_assign_no_false", "par_sum_f32_too_tight", "par_sum_unbounded_len",
                     "par_sum_overflow_risk", "par_sum_exact_eq_bad", "par_max_neg0_bug", "par_sum_nan_possible"):
            self.assertEqual([False], [p.proven for p in bad[name][0]], name)

        # Numerical verification of Higham bound across cancellation-heavy summation orders in f32 and f64
        def f32(x):
            return struct.unpack("<f", struct.pack("<f", x))[0]

        def add_t(x, y, typ):
            return f32(x + y) if typ == "f32" else (x + y)

        rnd = random.Random(2002)
        for typ in ("f32", "f64"):
            for _ in range(100):
                n = rnd.randint(1, 64)
                m = rnd.choice((1.0, 10.0, 1000.0))
                init = f32(rnd.uniform(-m, m)) if typ == "f32" else rnd.uniform(-m, m)
                xs = [f32(rnd.uniform(-m, m)) if typ == "f32" else rnd.uniform(-m, m) for _ in range(n)]
                eps, val_b = fl.sum_error_bound(typ, n, abs(init), m)
                seq = init
                for v in xs:
                    seq = add_t(seq, v, typ)
                # Chunked parallel-like order with 4 chunks
                chunks = []
                step = max(1, (n + 3) // 4)
                for k in range(0, n, step):
                    c = 0.0
                    for v in xs[k:k + step]:
                        c = add_t(c, v, typ)
                    chunks.append(c)
                tot = 0.0
                for c in chunks:
                    tot = add_t(tot, c, typ)
                par = add_t(init, tot, typ)
                diff = abs(f32(par - seq) if typ == "f32" else (par - seq))
                self.assertLessEqual(abs(seq), val_b)
                self.assertLessEqual(abs(par), val_b)
                self.assertLessEqual(diff, eps, (typ, n, m, seq, par, diff, eps))

    def check_execution(self, source, name, proven, fails_at=None):
        """Compare the proof with the same concrete call in the interpreter and native builds."""
        typed, wrong = check(source)
        self.assertEqual([], [d.message for d in wrong])
        own, _ = Prover(typed).promises(name)
        self.assertEqual(proven, [p.proven for p in own])
        vm = Interpreter(typed)
        if fails_at is None:
            vm.call_function("main", [])
        else:
            clause = typed.functions[name].ensures[fails_at]
            self.assertFalse(own[fails_at].proven)
            with self.assertRaises(ContractViolation) as stopped:
                vm.call_function("main", [])
            self.assertEqual(("ensure", clause), (stopped.exception.kind, stopped.exception.text))
        with tempfile.TemporaryDirectory() as tmp:
            file, exe = Path(tmp) / "example.klo", Path(tmp) / "example.exe"
            file.write_text(source, encoding="utf-8")
            for mode in ("--debug", "--keep-ensure"):
                built = kaelo("build", file, mode, "-o", exe)
                self.assertEqual(0, built.returncode, built.stdout + built.stderr)
                done = subprocess.run([exe], capture_output=True, text=True, timeout=20)
                if fails_at is None:
                    self.assertEqual(0, done.returncode, done.stdout + done.stderr)
                else:
                    self.assertNotEqual(0, done.returncode)
                    self.assertIn(f"'ensure {clause}' does not hold", done.stdout + done.stderr)

    def test_affine_map_matches_sequential_writes(self):
        source = """
fn plain(a: [int]) -> [int] {
  var out = [0; 2 * a.len]
  for i in 0..a.len {
    out[2 * i] = a[i]
    out[2 * i + 1] = 7
  }
  out
}
fn fill(a: [int], mut out: [int])
  require out.len == 2 * a.len
  ensure out == plain(a)
{
  parallel for i in 0..a.len {
    out[i + i] = a[i]
    out[1 + i * 2] = 7
  }
}
fn main() {
  var out = [0; 6]
  fill([4, -2, 9], mut out)
}
"""
        self.check_execution(source, "fill", [True])
        wrong = source.replace("out[1 + i * 2] = 7", "out[1 + i * 2] = 8")
        self.check_execution(wrong, "fill", [False], fails_at=0)

    def test_pointwise_loop_cannot_ignore_a_mutation(self):
        self.check_execution("""
fn trunc(mut a: [int], mut out: [int])
  require a.len == 2 and out.len == 2
  ensure forall x in out: x == 2
{
  for i in 0..out.len {
    out[i] = a.len as int
    a.truncate(0)
  }
}
fn main() {
  var a = [7, 8]
  var out = [0, 0]
  trunc(mut a, mut out)
}
""", "trunc", [False], fails_at=0)

    def test_rounding_facts_do_not_cross_precisions(self):
        self.check_execution("""
fn mixed() -> float
  ensure result <= 16777216.0
{
  let a: f32 = 16777216.0
  let b: float = 16777216.0
  if a + 1.0 == 16777216.0 { b + 1.0 } else { 0.0 }
}
fn main() { print(mixed()) }
""", "mixed", [False], fails_at=0)

    def test_equal_infinite_reductions_can_subtract_to_nan(self):
        for op, value in (("max", "1.0 / 0.0"), ("min", "-1.0 / 0.0")):
            source = """
fn seq(a: [float]) -> float {
  var m = 0.0
  for i in 0..a.len { m = m.max(a[i]) }
  m
}
fn par(a: [float]) -> float
  ensure result == seq(a)
  ensure (result - seq(a)).is_finite()
  ensure (result - seq(a)).abs() <= 0.0
{
  var m = 0.0
  parallel for i in 0..a.len { m = m.max(a[i]) }
  m
}
fn main() { print(par([INF])) }
""".replace(".max(", f".{op}(").replace("INF", value)
            self.check_execution(source, "par", [True, False, False], fails_at=1)

    def test_float_arithmetic_soundness(self):
        """tools/floats.py bounds every IEEE 754 f32/f64 corner case (NaN, -0.0, +/-inf, subnormals, max)."""
        import math
        import struct
        from tools import floats as fl

        def f32(x):
            if math.isnan(x):
                return math.nan
            try:
                return struct.unpack("<f", struct.pack("<f", x))[0]
            except OverflowError:
                return math.inf if x > 0 else -math.inf

        def has(iv, x):
            return iv.may_nan if math.isnan(x) else (iv.lo <= x <= iv.hi)

        def real_op(op, a, b, typ):
            if op == "+":
                r = a + b
            elif op == "-":
                r = a - b
            elif op == "*":
                r = a * b
            else:
                if b == 0.0:
                    r = math.nan if (a == 0.0 or math.isnan(a)) else math.copysign(math.inf, a) * (1.0 if math.copysign(1.0, b) > 0 else -1.0)
                else:
                    r = a / b
            return f32(r) if typ == "f32" else r

        # Signed zero must not alias structurally in division: 1.0 / (-0.0) != 1.0 / (+0.0)
        d_neg = fl.binary("/", fl.const(1.0, "f64"), fl.const(-0.0, "f64"))
        d_pos = fl.binary("/", fl.const(1.0, "f64"), fl.const(0.0, "f64"))
        self.assertIsNot(fl.compare("==", d_neg, d_pos), True)

        corners_f64 = [math.nan, -math.inf, -1e308, -3.5, -1.0, -5e-324, -0.0, 0.0, 5e-324, 0.1, 0.2, 0.5, 1.0, 3.5, 1e308, math.inf]
        corners_f32 = [f32(x) for x in [math.nan, -math.inf, -3.4e38, -3.5, -1.0, -1e-40, -0.0, 0.0, 1e-40, 0.1, 0.2, 0.5, 1.0, 3.5, 3.4e38, math.inf]]
        rnd = random.Random(754)
        for typ, pool in (("f64", corners_f64), ("f32", corners_f32)):
            for _ in range(400):
                xs, ys = [rnd.choice(pool) for _ in range(3)], [rnd.choice(pool) for _ in range(3)]
                a, b = fl.hull([fl.const(x, typ) for x in xs], 1), fl.hull([fl.const(y, typ) for y in ys], 2)
                for op in ("+", "-", "*", "/"):
                    iv = fl.binary(op, a, b)
                    for x in xs:
                        for y in ys:
                            self.assertTrue(has(iv, real_op(op, x, y, typ)), (typ, op, a, b, x, y, iv))
                sq, diff = fl.binary("*", a, a), fl.binary("-", a, a)
                for x in xs:
                    self.assertTrue(has(sq, real_op("*", x, x, typ)))
                    self.assertTrue(has(diff, real_op("-", x, x, typ)))
                for m in ("abs", "sqrt", "sin", "cos", "exp"):
                    iv = fl.method(m, a)
                    for x in xs:
                        if m == "abs":
                            r = abs(x)
                        elif m == "sqrt":
                            r = math.sqrt(x) if x >= 0.0 else math.nan
                        elif m in ("sin", "cos"):
                            r = getattr(math, m)(x) if math.isfinite(x) else math.nan
                        else:
                            try:
                                r = math.exp(x)
                            except OverflowError:
                                r = math.inf
                        self.assertTrue(has(iv, f32(r) if typ == "f32" else r), (typ, m, a, x, iv))
                for op in ("<", "<=", ">", ">=", "==", "!="):
                    dec = fl.compare(op, a, b)
                    for x in xs:
                        for y in ys:
                            actual = {"<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y, "==": x == y, "!=": x != y}[op]
                            if dec is not None:
                                self.assertEqual(dec, actual, (typ, op, a, b, x, y))
                            ref = fl.refine_compare(op, a, b, actual)
                            self.assertIsNotNone(ref)
                            self.assertTrue(has(ref[0], x) and has(ref[1], y))

    def test_prover_soundness_fuzzer(self):
        """Nothing marked proven by the prover may fail an ensure in the interpreter across seeded random programs."""
        rnd = random.Random(202612)
        proven = 0
        for idx in range(150):
            kind = idx % 5
            if kind == 0:
                op = rnd.choice(("max", "min"))
                i1, i2 = rnd.choice(("0", "1", "-5")), rnd.choice(("0", "1", "-5"))
                loop = rnd.choice(("for", "parallel for"))
                e1, e2 = rnd.choice(("a[i]", "a[i] + 1")), rnd.choice(("a[i]", "a[i] + 1"))
                src = f"fn r(a: [int]) -> int {{ var b = {i2}\n for i in 0..a.len {{ b = b.{op}({e2}) }}\n b }}\n" \
                      f"fn f(a: [int]) -> int ensure result == r(a) {{ var b = {i1}\n {loop} i in 0..a.len {{ b = b.{op}({e1}) }}\n b }}\nfn main() {{}}"
            elif kind == 1:
                loop = rnd.choice(("for", "parallel for"))
                b1 = rnd.choice(("if a[i] > 0 { s += 1 }", "s += (a[i] > 0) as int", "if a[i] >= 0 { s += 1 }"))
                b2 = rnd.choice(("if a[i] > 0 { s += 1 }", "s += 1"))
                src = f"fn r(a: [int]) -> int {{ var s = 0\n for i in 0..a.len {{ {b2} }}\n s }}\n" \
                      f"fn f(a: [int]) -> int ensure result == r(a) {{ var s = 0\n {loop} i in 0..a.len {{ {b1} }}\n s }}\nfn main() {{}}"
            elif kind == 2:
                loop = rnd.choice(("for", "parallel for"))
                val = rnd.choice(("0", "77"))
                src = f"fn f(mut a: [int]) require forall x in a: x == 0 ensure forall x in a: x == 0 {{ var s = a[0..a.len]\n {loop} i in 0..s.len {{ s[i] = {val} }} }}\nfn main() {{}}"
            elif kind == 3:
                cond = rnd.choice(("flag", "not flag"))
                ret = rnd.choice(("if flag { a[0] } else { b[0] }", "a[0]", "b[0]"))
                src = f"fn f(a: [int], b: [int], flag: bool) -> int require a.len > 0 and b.len > 0 require forall x in (if {cond} {{ a }} else {{ b }}): x > 0 ensure result > 0 {{ {ret} }}\nfn main() {{}}"
            else:
                k1, k2 = rnd.choice((1, 2, 3, -2)), rnd.choice((1, 2, -2))
                c1, c2 = rnd.randint(-3, 3), rnd.randint(-3, 3)
                lo = rnd.randint(-2, 2)
                hi = lo + rnd.randint(0, 3)
                op = rnd.choice(("==", "<=", ">=", "!="))
                v = rnd.randint(-4, 4)
                src = f"fn f(x: int, y: int) -> int require x >= {lo} and x <= {hi} and y >= -4 and y <= 4 and {k1} * x + {k2} * y <= {c1} and {k1} * x + {k2} * y >= {c2} ensure result {op} {v} {{ x + y }}\nfn main() {{}}"
            typed, wrong = check(src)
            self.assertEqual([], [d.message for d in wrong], src)
            own, _ = Prover(typed).promises("f")
            self.assertEqual(1, len(own), src)
            if own[0].proven:
                proven += 1
                got = autotest.find(typed, typed.functions["f"].ast.span.file, cases=40, only=lambda n: n == "f")
                bad = [x for x in got.findings if x.certain or x.clause.startswith("ensure")]
                self.assertEqual([], bad, src)
        self.assertGreater(proven, 20)

    def test_mir_reports_strengthened_normalized_row(self):
        from tools.linear import _mir_cuts

        # 3x + 3y + z <= 4 with x,y,z >= 0 cuts x + y <= 2 down to x + y <= 1.
        xy = ((1, 1), (2, 1))
        rows = {((1, 3), (2, 3), (3, 1)): -4, xy: -2}
        lo = {1: 0, 2: 0, 3: 0}
        self.assertEqual(_mir_cuts(rows, lo, {}, Fuel(100)), (True, False))
        self.assertEqual(rows[xy], -1)
        self.assertEqual(_mir_cuts(rows, lo, {}, Fuel(100)), (False, False))

    def test_farkas_mir_cdcl_and_mccormick(self):
        """Farkas integer dual certificates, exact MIR cuts, CDCL backjumping, and McCormick bilinear bounds."""
        good = self.promises("""
fn mir_no_one(x: int, y: int) -> int
  require x >= 0 and y >= 0 and 2 * x + 3 * y == 1
  ensure result > 0
{ -1 }
fn mir_no_seven(x: int, y: int) -> int
  require x >= 0 and y >= 0 and 3 * x + 5 * y == 7
  ensure result > 0
{ -1 }
fn farkas_budget(a: int, b: int, c: int, d: int, e: int) -> int
  require a >= 0 and b >= 0 and c >= 0 and d >= 0 and e >= 0
  require 2 * a + 3 * b + c <= 20
  require a + 2 * c + 3 * d <= 18
  require 2 * b + d + 2 * e <= 16
  require a + b + c + d + e <= 25
  ensure result <= 54
{ 3 * a + 5 * b + 3 * c + 4 * d + 2 * e }
fn area_box(w: int, h: int) -> int
  require 2 <= w and w <= 10 and 3 <= h and h <= 20
  ensure result >= 6 and result <= 200 and result >= 2 * h + 3 * w - 6 and result <= 20 * w + 2 * h - 40
{ w * h }
fn safe_mul_i32(w: i32, h: i32) -> i32
  require 0 <= w and w <= 1000 and 0 <= h and h <= 1000
  ensure result >= 0 and result <= 1000000
{ w * h }
fn sq_bounds(x: int) -> int
  require -100 <= x and x <= 100
  ensure result >= 0 and result >= x and result >= -x and result <= 10000
{ x * x }
fn product_not_seven(a: int, b: int) -> int
  require a > 1 and b > 1 and a < 100 and b < 100
  ensure result != 7
{ a * b }
""")
        for name in ("mir_no_one", "mir_no_seven", "farkas_budget", "area_box", "safe_mul_i32", "sq_bounds", "product_not_seven"):
            self.assertEqual([True], [p.proven for p in good[name][0]], name)

        prover, found = self.broken("""
fn mir_has_five(x: int, y: int) -> int
  require x >= 0 and y >= 0 and 2 * x + 3 * y == 5
  ensure result > 0
{ -1 }
fn area_wrong(w: int, h: int) -> int
  require 2 <= w and w <= 10 and 3 <= h and h <= 20
  ensure result >= 7
{ w * h }
fn farkas_slack(a: int, b: int, c: int) -> int
  require a >= 0 and b >= 0 and c >= 0
  require 2 * a + 3 * b + c <= 20
  ensure result <= 19
{ 2 * a + 3 * b + c }
""")
        for name in ("mir_has_five", "area_wrong", "farkas_slack"):
            self.assertEqual([False], [p.proven for p in prover.done[name][0]], name)
            self.assertTrue(found.get(name), name)

        # Dense 8-variable cyclic LP proved UNSAT by exact integer Farkas dual certification (<5 ms)
        xs = [atom(i) for i in range(1, 9)]
        cyc = [le(number(0), x) for x in xs]
        for i in range(8):
            cyc.append(le(plus(plus(times(xs[i], 2), xs[(i + 1) % 8]), xs[(i + 2) % 8]), number(49)))
        tot = number(0)
        for x in xs:
            tot = plus(tot, x)
        self.assertTrue(impossible([*cyc, le(number(99), tot)], Fuel(40_000)))
        self.assertTrue(impossible([*cyc, le(number(98), tot)], Fuel(40_000)))
        self.assertFalse(impossible([*cyc, le(number(96), tot)], Fuel(40_000)))

        # CDCL backjumping: 10 irrelevant disjunctions around a 2-variable conflict must finish with tiny fuel
        a, b = atom(1), atom(2)
        base = [le(number(0), a), le(number(0), b), le(a, number(5)), le(b, number(5))]
        irrelevant = [either(le(atom(k), number(0)), le(number(1), atom(k))) for k in range(3, 13)]
        conflict = [
            either(le(a, number(1)), le(b, number(1))),
            either(le(number(2), a), le(b, number(1))),
            either(le(number(2), b), le(a, number(1))),
            either(le(number(2), a), le(number(2), b)),
        ]
        # Construct an unsat core where all 4 combinations of (a <= 1 / a >= 2) x (b <= 1 / b >= 2) fail
        core_clauses = [
            either(le(a, number(1)), le(b, number(1))),
            either(le(a, number(1)), le(number(2), b)),
            either(le(number(2), a), le(b, number(1))),
            either(le(number(2), a), le(number(2), b)),
        ]
        fuel = Fuel(5_000)
        self.assertTrue(impossible([*base, *irrelevant, *core_clauses], fuel))
        self.assertGreater(fuel.left, 0)
        # Satisfiable variant with only 3 of the 4 clauses must NOT be marked impossible
        self.assertFalse(impossible([*base, *irrelevant, *conflict[:3]], Fuel(50_000)))

        # Direct Farkas + MIR + CDCL soundness fuzzer against brute force over [-2..2]^4
        rnd = random.Random(202630)
        def eval_f(f, at):
            if f[0] == "le":
                return sum(k * at[v] for v, k in f[1][0]) + f[1][1] <= 0
            return (all if f[0] == "and" else any)(eval_f(p, at) for p in f[1])
        def lit_4():
            s = number(rnd.randint(-4, 4))
            for v in (1, 2, 3, 4):
                if rnd.random() < 0.7:
                    s = plus(s, times(atom(v), rnd.randint(-3, 3)))
            return le(s, number(0))
        box4 = [le(number(-2), atom(v)) for v in (1, 2, 3, 4)] + [le(atom(v), number(2)) for v in (1, 2, 3, 4)]
        unsat_hits = sat_hits = 0
        for _ in range(250):
            clauses = [either(lit_4(), lit_4()) for _ in range(rnd.randint(3, 5))]
            extra = [lit_4() for _ in range(rnd.randint(1, 3))]
            all_f = [*box4, *extra, *clauses]
            exists = any(all(eval_f(f, dict(zip((1, 2, 3, 4), pt))) for f in all_f)
                         for pt in itertools.product(range(-2, 3), repeat=4))
            never = impossible(all_f, Fuel(50_000))
            self.assertFalse(never and exists, all_f)
            unsat_hits += never
            sat_hits += exists
        self.assertGreater(unsat_hits, 40)
        self.assertGreater(sat_hits, 40)

    def test_structured_reasons_vacuous_and_mutual_recursion(self):
        """Prover reports structured reasons (`proven`, `vacuous_require`, `unreachable_return`, `unsupported`, `not_proven`) and rejects circular mutual recursion."""
        found = self.promises("""
fn normal_ok(x: int) -> int
  require x > 0
  ensure result > 0
{ x }
fn vacuous_req(x: int) -> int
  require x > 0 and x < 0
  ensure result == 999
{ 0 }
fn always_stops(x: int) -> int
  ensure result == 999
{ panic("boom") }
fn unfollowed_defer(x: int) -> int
  ensure result == x
{
  defer { let _ = x }
  x
}
fn mut_a(n: int) -> int
  ensure result > 0
{ if n <= 0 { mut_b(n) } else { 1 } }
fn mut_b(n: int) -> int
  ensure result > 0
{ if n < -10 { -5 } else { mut_a(n - 1) } }
""")
        self.assertEqual((True, "proven"), (found["normal_ok"][0][0].proven, found["normal_ok"][0][0].reason))
        self.assertEqual((True, "vacuous_require"), (found["vacuous_req"][0][0].proven, found["vacuous_req"][0][0].reason))
        self.assertEqual((True, "unreachable_return"), (found["always_stops"][0][0].proven, found["always_stops"][0][0].reason))
        self.assertEqual((False, "unsupported"), (found["unfollowed_defer"][0][0].proven, found["unfollowed_defer"][0][0].reason))
        self.assertEqual((False, "not_proven"), (found["mut_a"][0][0].proven, found["mut_a"][0][0].reason))
        self.assertEqual((False, "not_proven"), (found["mut_b"][0][0].proven, found["mut_b"][0][0].reason))

    def test_multi_update_and_trapping_ref_reduction_soundness(self):
        """Multiple updates per iteration and trapping reference branches never produce false reduction proofs."""
        found = self.promises("""
fn zero() -> int { 0 }
fn par_multi_i8(flag: bool) -> int
  ensure result == 0
{
  if flag {
    var s: i8 = -1
    parallel for i in 0..1 {
      s += 127
      s += 1
    }
    return s as int
  }
  0
}
fn seq_multi_i8(flag: bool) -> int
  ensure result == zero()
{
  if flag {
    var s: i8 = -1
    for i in 0..1 {
      s += 127
      s += 1
    }
    return s as int
  }
  0
}
fn ref_neg1() -> i8 {
  var t: i8 = -1
  for i in 0..2 { t += 0 }
  t
}
fn partial_multi_i8() -> i8
  ensure result == ref_neg1()
{
  var s: i8 = -1
  for i in 0..2 {
    if i == 0 {
      s += 127
      s += 1
    } else { s += 0 }
  }
  s
}
fn ref_prefix_overflow() -> i8 {
  var t: i8 = 100
  for i in 0..1 {
    t += 50
    t += -50
  }
  t
}
fn prefix_overflow_calc() -> i8
  ensure result == ref_prefix_overflow()
{
  var s: i8 = 100
  for i in 0..1 { s += 0 }
  s
}
fn ref_trap_branch(a: [int]) -> int {
  var s = 0
  for i in 0..a.len {
    if a[i] == 0 { let _ = 1 / 0 }
    s += 1
  }
  s
}
fn fast_vs_trap_ref(a: [int]) -> int
  require a.len <= 100
  ensure result == ref_trap_branch(a)
{
  var s = 0
  parallel for i in 0..a.len { s += 1 }
  s
}
fn ref_trap_float(a: [float]) -> float {
  var s = 0.0
  for i in 0..a.len {
    if a[i] == 0.0 { let _ = 1 / 0 }
    s += 1.0
  }
  s
}
fn fast_vs_trap_float(a: [float]) -> float
  require a.len <= 100
  ensure (result - ref_trap_float(a)).abs() <= 1.0
{
  var s = 0.0
  parallel for i in 0..a.len { s += 1.0 }
  s
}
fn ref_cond_count(a: [int]) -> int {
  var s = 0
  for i in 0..a.len { s += (a[i] > 0) as int }
  s
}
fn par_cond_count(a: [int]) -> int
  require a.len <= 1000
  ensure result == ref_cond_count(a)
{
  var s = 0
  parallel for i in 0..a.len { if a[i] > 0 { s += 1 } }
  s
}
""")
        for bad in ("par_multi_i8", "seq_multi_i8", "partial_multi_i8", "prefix_overflow_calc", "fast_vs_trap_ref", "fast_vs_trap_float"):
            self.assertFalse(found[bad][0][0].proven, bad)
        self.assertTrue(found["par_cond_count"][0][0].proven)

    def test_the_arithmetic_against_trying_all_numbers(self):
        rnd = random.Random(7)
        def formula(depth):
            if depth and rnd.random() < .4:
                return rnd.choice((both, either))(formula(depth - 1), formula(depth - 1))
            x = number(rnd.randint(-4, 4))
            for a in (1, 2, 3):
                x = plus(x, times(atom(a), rnd.randint(-3, 3)))
            return rnd.choice((le, lt, eq))(x, number(0))
        def true(f, at):
            if f[0] == "le":
                return sum(k * at[a] for a, k in f[1][0]) + f[1][1] <= 0
            return (all if f[0] == "and" else any)(true(p, at) for p in f[1])
        box = [le(number(-4), atom(a)) for a in (1, 2, 3)] + [le(atom(a), number(4)) for a in (1, 2, 3)]
        told = solved = there = 0
        for _ in range(400):
            some = [formula(2) for _ in range(3)]
            exists = any(all(true(f, dict(zip((1, 2, 3), at))) for f in some) for at in itertools.product(range(-4, 5), repeat=3))
            never = impossible([*box, *some], Fuel(10 ** 7))
            self.assertFalse(never and exists, some)
            told += never
            found = list(itertools.islice(solutions([*box, *some], Fuel(10 ** 7)), 20))
            self.assertFalse(found and not exists, some)
            for at in found:
                self.assertTrue(all(true(f, {1: 0, 2: 0, 3: 0, **at}) for f in some), (some, at))
            solved += bool(found)
            there += exists
            f = some[0]
            self.assertTrue(impossible([f, negated(f)], Fuel(10 ** 7)), f)
        self.assertGreater(told, 50)
        self.assertGreater(solved, there * 9 // 10)

    def test_loop_coverage_rejection_and_zero_diff_ordering(self):
        """A loop summary needs coverage of start, and zero float difference still orders < and > as false."""
        from tools import floats as fl
        from tools.loops import LoopProofs
        from tools.prove import State, _Walk
        from tools.linear import FALSE, TRUE, le, number, atom

        fact = le(atom(1), number(1))

        class ProofsStub(LoopProofs):
            def __init__(self, possible=True, prove=False):
                self.possible_answer, self.prove_answer = possible, prove
                self.proven_calls = 0

            def possible(self, state, *more):
                return self.possible_answer

            def proven(self, state, formula, wide=False):
                self.proven_calls += 1
                return self.prove_answer

        start = State({}, facts=())
        ran_fact = State({}, facts=(fact,))
        # Non-empty delta: coverage depends on the solver; a non-covering branch must be rejected.
        stub = ProofsStub(prove=False)
        self.assertFalse(stub._covers_start(start, [ran_fact], 0))
        self.assertEqual(stub.proven_calls, 1)
        self.assertTrue(ProofsStub(prove=True)._covers_start(start, [ran_fact], 0))
        # No surviving state: covered only when start is impossible.
        self.assertFalse(ProofsStub(possible=True)._covers_start(start, [], 0))
        self.assertTrue(ProofsStub(possible=False)._covers_start(start, [], 0))
        # Any surviving state with an empty fact delta but changed fbounds must not claim coverage,
        # even when other states survived (the old len(ran)==1 guard missed this).
        fb = {("atom", 1): fl.unknown("f64", 1)}
        start_fb = State({}, facts=(fact,), fbounds={})
        self.assertFalse(ProofsStub(prove=True)._covers_start(
            start_fb, [State({}, facts=(fact,), fbounds=fb)], 1))
        self.assertFalse(ProofsStub(prove=True)._covers_start(
            start_fb, [State({}, facts=(fact,), fbounds=fb), State({}, facts=(fact, fact), fbounds={})], 1))
        # Empty delta with unchanged fbounds still covers.
        self.assertTrue(ProofsStub(prove=True)._covers_start(
            start_fb, [State({}, facts=(fact,)), State({}, facts=(fact, fact))], 1))

        # _f_compare with certified |a-b| == 0 and non-trivial intervals: only ==, <=, >= are true.
        a = fl.FVal("f64", ("atom", 1), 0.0, 2.0, False)
        b = fl.FVal("f64", ("atom", 2), 0.0, 2.0, False)
        from tools.proof.phase import FloatFacts, WalkPhase
        walk = object.__new__(_Walk)
        walk.phase = WalkPhase()
        walk.float_facts = FloatFacts(diffs={(a.expr, b.expr): 0.0})
        walk.ranges = {}
        walk.numbers = itertools.count(1)
        for op in ("==", "<=", ">=", "!=", "<", ">"):
            expected = TRUE if op in ("==", "<=", ">=") else FALSE
            self.assertIs(walk._f_compare(op, a, b, None), expected, op)
        # Without the zero-difference certificate, overlapping intervals are unknown, not decided.
        walk.float_facts.diffs = {}
        self.assertNotIn(walk._f_compare("<", a, b, None), (TRUE, FALSE))

    def test_gpu_helper_contract_does_not_leak_cpu_identity(self):
        """A CPU-proven helper range may be reused in @gpu, but its exact CPU sin identity must not be assumed."""
        result = self.promises("""
fn helper(x: float) -> float
  require x.is_finite()
  ensure result == x.sin()
{ x.sin() }
@gpu
fn caller_range(x: float) -> float
  require x.is_finite()
  ensure result >= -1.0 and result <= 1.0
{ helper(x) }
@gpu
fn caller_exact(x: float) -> float
  require x.is_finite()
  ensure result == x.sin()
{ helper(x) }
@gpu
fn direct(x: float) -> float
  require x.is_finite()
  ensure result == x.sin()
{ x.sin() }
fn main() {}
""")
        self.assertEqual([True], [p.proven for p in result["helper"][0]])
        self.assertEqual([True], [p.proven for p in result["caller_range"][0]])
        self.assertEqual([False], [p.proven for p in result["caller_exact"][0]])
        self.assertEqual([False], [p.proven for p in result["direct"][0]])

    def test_sum_error_bound_boundaries(self):
        """Higham bound: n=0, n=1, half-roundoff cutoff, non-finite/negative inputs and F_MAX overflow guard."""
        import math
        from tools import floats as fl

        self.assertEqual((0.0, 1.5), fl.sum_error_bound("f64", 0, 1.5, 2.0))
        self.assertEqual((0.0, 0.0), fl.sum_error_bound("f64", 1, 0.0, 0.0))
        eps, val = fl.sum_error_bound("f64", 1, 1.0, 1.0)
        self.assertGreater(eps, 0.0)
        self.assertLess(eps, 1e-12)
        self.assertGreaterEqual(val, 2.0)
        self.assertIsNone(fl.sum_error_bound("f64", -1, 1.0, 1.0))
        self.assertIsNone(fl.sum_error_bound("f64", 1, -1.0, 1.0))
        self.assertIsNone(fl.sum_error_bound("f64", 1, 1.0, -1.0))
        self.assertIsNone(fl.sum_error_bound("f64", 1, math.inf, 1.0))
        self.assertIsNone(fl.sum_error_bound("f64", 1, 1.0, math.nan))
        # n*u >= 1/2 for f64: u = 2^-53, so 2^52 additions are refused; 2^51 still satisfies n*u=1/4.
        self.assertIsNone(fl.sum_error_bound("f64", 1 << 52, 0.0, 1.0))
        self.assertIsNotNone(fl.sum_error_bound("f64", 1 << 51, 0.0, 1.0))
        # 2*s_max > F_MAX must refuse instead of returning infinity.
        self.assertIsNone(fl.sum_error_bound("f64", 1, 1e308, 1e308))
        self.assertIsNone(fl.sum_error_bound("f32", 1, 3.0e38, 3.0e38))
        self.assertIsNone(fl.sum_error_bound("f64", 1, fl._MAX["f64"], 0.0))
        # 2*s_max > F_MAX while s_max itself is still finite: the difference of two sums may overflow,
        # so the explicit 2*s_max guard (not merely isfinite(val_bound)) must refuse.
        self.assertIsNone(fl.sum_error_bound("f64", 1, 1e308, 0.0))
        self.assertIsNone(fl.sum_error_bound("f32", 1, 2.5e38, 0.0))
