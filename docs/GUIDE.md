# Writing Kaelo: one page is enough

There is one way to write each thing. The compiler works out the types, gives memory back by itself, and refuses what easily goes wrong before the program runs.

Every piece of code on this page is run by the tests.

```powershell
python -B kaelo.py run first.klo        # run it
python -B kaelo.py test first.klo       # run its tests, and call every function to look for mistakes
python -B kaelo.py build first.klo      # make first.exe
```

## The first program

```kaelo
fn main() {
  var count: Map[str, int] = {}
  for word in "cat dog cat".split(" ") { count[word] += 1 }
  for (word, n) in count { print(f"{word}: {n}") }
}
```
```text
cat: 2
dog: 1
```

No `;`, and no parentheses around a condition. A comment begins with `#`. Conditions use `and`, `or`, `not` and `implies`: `a implies b` means `not a or b`.

## Variables and types

```kaelo
const TAX = 0.08

fn main() {
  let name = "Ann"  # cannot change
  var total = 0     # can change
  total += 5
  let price: float = 12
  let id: u8 = 200
  print(name, total, price * (1 + TAX), id as int + 100)
}
```
```text
Ann 5 12.96 300
```

| Type | Meaning |
|---|---|
| `int` `float` `bool` `str` | a whole number of 64 bits, a number with a fraction of 64 bits, true or false, text |
| `u8` `i32` `u64` `usize` `f32`... | numbers of another size, for when you really need one |
| `[T]` | a list |
| `[T; 16]` | a list that always has exactly 16 items |
| `Map[K, V]`, `Set[T]` | a table and a set; a key is a whole number, a `bool`, text, a tuple of these, or an enum that holds nothing |
| `T?` | may be missing |
| `T or E` | may fail, and `E` says why |
| `(A, B)` | several values that go together |
| `fn(A) -> B` | a function |

A plain number such as `var n = 0` is always an `int`, and one with a point such as `0.0` is a `float`; no later line changes that. If you need another type, say so where the variable begins: `var h: u64 = 5`, `var v: [float] = [0; 10]`.

A value's name begins with a small letter, as in `price`; `ALL_CAPS` is for constant-like names. A name such as `Price` is refused where it is declared, because `Price[0]` would read as a type. Names are kept exactly as written: `chiều_rộng` written with its accents as whole characters works, while a separate combining accent is refused. `implies` is a word of the language; `lock` and `unsafe` are still ordinary variable names when used as values, and the compiler tells a block by its form (`lock m = shared { ... }`, `unsafe { ... }`).

`x as float` turns a number into another type. If a result is too large for its type, the program stops and names the line. It never goes on with a wrong number.

## Functions

The value at the end of a function is its result. `return` is for leaving early.

```kaelo
fn area(width: float, height: float = 1) -> float { width * height }

fn rank(points: int) -> str {
  if points < 0 { return "not valid" }
  if points >= 100 { "gold" } else if points >= 50 { "silver" } else { "bronze" }
}

fn main() {
  print(area(3, 4), area(3), area(width: 2, height: 5))
  print(rank(70))
}
```
```text
12 3 10
silver
```

A function that changes something of its caller says `mut`, and so does the call. Whoever reads the call sees what will change.

```kaelo
fn add_bonus(mut scores: [int], bonus: int) {
  for mut s in scores { s += bonus }
}

fn main() {
  var scores = [5, 7]
  add_bonus(mut scores, 1)
  print(scores)
}
```
```text
[6, 8]
```

Within a line, what stands on the left is read first: `n == add(mut n)` compares the old `n` with the result. Text and lists are not copied silently as numbers are, so a line that both reads `t` and changes it, such as `t == next(mut t)`, is refused: write `let new = next(mut t)` on the line above, and compare then.

## Loops

```kaelo
fn main() {
  for i in 0..3 { write(f"{i} ") }   # 0 1 2
  for i in 1..=3 { write(f"{i} ") }  # 1 2 3
  for i in (0..10).step_by(4) { write(f"{i} ") }
  print("")
  for i, name in ["Ann", "Ben"] { print(i, name) }

  var n = 10
  while n > 1 {
    n /= 2
    if n == 2 { continue }
    print("left", n)
  }
}
```
```text
0 1 2 1 2 3 0 4 8 
0 Ann
1 Ben
left 5
left 1
```

To loop for ever, write `while true { ... }` and leave with `break`. With one loop inside another, give the outer one a name: `rows: for ...`, then `break rows`.

## Text

`f"..."` puts values into text. What follows `:` says how they are laid out.

```kaelo
fn main() {
  let name = "Café"
  let price = 25.5
  print(f"{name:<10}|{price:>8.2}|{7:03}")
  print(name.upper(), name.len, name.chars().len)
  print("a, b, c".split(", "), " x ".trim(), "aXb".replace("X", "-"))
  print("42".to_int() ?? 0, "abc".to_int() ?? 0, name.starts_with("Ca"))
  print(["a", "b"].join("+"), f"{1250000:,}", "hello there".capitalize())
}
```
```text
Café      |   25.50|007
CAFÉ 5 4
["a", "b", "c"] x a-b
42 0 true
a+b 1,250,000 Hello there
```

Text is UTF-8, so every language works, in text and in comments. `.len` (and `.byte_len`) counts UTF-8 bytes; `.char_count()` counts Unicode characters without allocating a list, and `.chars()` gives the characters as a list. `s.as_bytes()` gives the bytes of a text; `bytes.decode()` turns them back, and gives `None` if they are not text.

## Lists

```kaelo
fn main() {
  var v = [5, 2, 9]
  v.push(1)
  v.sort()
  print(v, v.len, v[0], v[1..3])
  print(v.sum(), v.max() ?? 0, v.contains(9), v.index_of(5) ?? 99)
  let big = v.filter(|x| x > 1).map(|x| x * 10)  # one loop, without a list in between
  print(big)

  var people = [("Ann", 30), ("Ben", 25)]
  people.sort_by_key(|p| p.1)
  print(people[0].0)

  var grid = [[0; 3]; 2]  # 2 rows, 3 columns
  grid[1][2] = 7
  print(grid)
}
```
```text
[1, 2, 5, 9] 4 1 [2, 5]
17 9 true 2
[20, 50, 90]
Ben
[[0, 0, 0], [0, 0, 7]]
```

Without duplicates, counted, grouped, joined:

```kaelo
struct Sale { shop: str, money: int }

fn main() {
  let sales = [Sale { shop: "Oslo", money: 50 }, Sale { shop: "Rome", money: 8 }, Sale { shop: "Oslo", money: 20 }]
  let shops = sales.map(|s| s.shop)
  print(shops.unique(), shops.counts())
  for (shop, them) in sales.group_by(|s| s.shop) { print(shop, them.map(|s| s.money).sum()) }
  let (large, small) = sales.partition(|s| s.money > 10)
  print(large.len, small.len, sales.map(|s| s.money).average() ?? 0.0)
  print([[1, 2], [], [3]].flatten(), [1, 4, 9].binary_search(4))
}
```
```text
["Oslo", "Rome"] {"Oslo": 2, "Rome": 1}
Oslo 70
Rome 8
2 1 26
[1, 2, 3] 1
```

`v.shuffle()` mixes a list in place. `binary_search` needs a list that is sorted.

`|x| x * 10` is a small function, written where it is used. Asking for an item that is not there stops the program; `v.get(i)`, `v.first()` and `v.pop()` give a `T?`.

If the length is known and never changes, put it into the type. The items then lie in the variable or the struct itself, and no memory has to be asked for:

```kaelo
const SIDE = 3
struct Board { cells: [int; 9], turn: int }

fn main() {
  var b = Board { cells: [0; 9], turn: 1 }
  let empty = b
  b.cells[1 * SIDE + 2] = 7
  for i, mut c in b.cells { c += i as int }
  print(b.cells, b.cells.len, b.cells.sum())
  print(empty.cells == [0; 9])
}
```
```text
[0, 1, 2, 3, 4, 12, 6, 7, 8] 9 43
true
```

Use it like any other list, except for `push`, `pop` and whatever else changes the length. `let x = b.cells` copies the whole list. `b.cells[20]` is refused by the compiler. The length is a number or the name of a `const`; for a large list (more than 64 KB) use `[T]`.

## Tables and sets

```kaelo
fn main() {
  var age = {"Ann": 30, "Ben": 25}
  age["Cleo"] = 41
  print(age.get("Ann") ?? 0, age.get("Dan") ?? 0, age.contains("Cleo"))
  age.remove("Ann")
  print(age.keys(), age.len)

  var groups: Map[str, [str]] = {}
  groups["a"].push("apple")  # what is not there yet is made
  print(groups)

  var seen: Set[int] = {}
  seen.insert(3)
  seen.insert(3)
  print(seen.len, seen.contains(3))

  let (a, b) = ([1, 2, 3].to_set(), [3, 4].to_set())
  print(a.union(b), a.intersection(b), a.difference(b))
}
```
```text
30 0 true
["Ben", "Cleo"] 2
{"a": ["apple"]}
1 true
{1, 2, 3, 4} {3} {1, 2}
```

A table keeps the order in which things were added. `for (key, value) in age { ... }` goes through all pairs. `age.extend(other)` adds everything of another table, and `a.is_subset(b)` asks whether all of `a` is in `b`.

To always take out the smallest first, use a `MinHeap`; for the largest first, a `MaxHeap`:

```kaelo
fn main() {
  var todo = MinHeap {}
  todo.push(3, "wash up")
  todo.push(1, "cook")
  todo.push(2, "eat")
  while let (_, job) = todo.pop() { print(job) }
}
```
```text
cook
eat
wash up
```

## Structs

Data and its functions stand together. A function that changes the data is a `mut fn`.

```kaelo
struct Account {
  owner: str
  money: int = 0
  note: str?

  fn text() -> str { f"{self.owner}: {self.money}" }

  mut fn add(amount: int)
    require amount > 0
  {
    self.money += amount
  }
}

fn main() {
  var a = Account { owner: "Ann" }
  a.add(50)
  var b = a  # one of its own: changing b leaves a alone
  b.owner = "Ben"
  print(a.text(), "|", b.text(), "|", a.note ?? "no note")
}
```
```text
Ann: 50 | Ben: 50 | no note
```

If a struct or an enum has `fn text() -> str`, that is what `print` and `f"{a}"` show. Otherwise they show its name and every field.

A field with a default value may be left out. To build one in another way, write an ordinary function: `fn new_account(...) -> Account`.

A struct that holds something that must be given back (a file, a connection, a lock) has a `mut fn drop()`. It is called for you, exactly once, when the value is no longer needed:

```kaelo
struct Door {
  name: str

  mut fn drop() { print("close", self.name) }
}

fn open(name: str) -> Door { Door { name } }

fn check(n: int) -> int or str {
  let d = open("front door")
  if n < 0 { fail "negative" }  # leaving early closes it too
  n * 2
}

fn main() {
  print(check(-1) ?? 0)
  let a = open("kitchen door")
  let b = open("window")
  print("done")
}
```
```text
close front door
0
done
close window
close kitchen door
```

- What was made last is closed first. For a struct within a struct, `drop` of the outer one runs first, and then its parts.
- A value with a `drop` cannot be copied, because two of them would close twice: `let b = a` moves it to `b`.
- Never call `a.drop()` yourself. To close something early, put it into a block `{ ... }` of its own.
- If the program stops because of a mistake (`panic`) or calls `exit()`, `drop` does not run.

## Enums and match

```kaelo
enum Shape {
  Dot
  Circle(float)
  Box { width: float, height: float }
}

fn area(s: Shape) -> float {
  match s {
    Dot => 0
    Circle(r) => r * r * math.PI
    Box { width, height } => width * height
  }
}

fn size_name(n: int) -> str {
  match n {
    0 => "none"
    1..=9 => "few"
    x if x < 0 => "negative"
    _ => "many"
  }
}

fn main() {
  print(area(Box { width: 2, height: 3 }), f"{area(Circle(1)):.2}", area(Dot))
  print(size_name(0), size_name(5), size_name(-1), size_name(50))
}
```
```text
6 3.14 0
none few negative many
```

A `match` that misses a case does not compile. So when you add a new case, the compiler shows every place that has to know about it.

## What may be missing, what may fail

`T?` is a value or `None`. `T or E` is a value or an error. Neither can be used before you say what happens otherwise.

```kaelo
fn find(names: [str], start: str) -> str? {
  for n in names { if n.starts_with(start) { return n } }
  None
}

fn read_age(text: str) -> int or str {
  let age = text.to_int() ?? fail f"'{text}' is not a number"
  if age < 0 { fail "an age cannot be negative" }
  age
}

fn next_year(text: str) -> int or str { read_age(text)? + 1 }

fn main() {
  let names = ["Ann", "Ben"]
  print(find(names, "B") ?? "not found")
  if let n = find(names, "C") { print("found", n) } else { print("no name begins with C") }

  for text in ["41", "abc", "-3"] {
    match next_year(text) {
      age => print(age)
      fail why => print("error:", why)
    }
  }

  let first = find(names, "A") else { return }
  print(first)
}
```
```text
Ben
no name begins with C
42
error: 'abc' is not a number
error: an age cannot be negative
Ann
```

| Write | Meaning |
|---|---|
| `x ?? 0` | if it is missing or failed, 0 |
| `x ?? return`, `x ?? continue`, `x ?? fail "..."` | if it is missing or failed, leave from here |
| `x?` | if it is missing or failed, hand that to the caller |
| `if let y = x { ... }` | if it is there, do this |
| `let y = x else { return }` | if it is not there, leave |
| `match x { y => ..., fail e => ... }` | deal with both |

The right side of `??` is only worked out if it is needed. A function that may fail and has no result is written `fn save() or str`. To forget a result that may have failed is a mistake that the compiler reports. Next to another operator, `??` needs parentheses: `(x ?? 0) + 1`.

As a rule of thumb: prefer `?` to pass an error up, `??` for a default value, `let ... else` to leave early when a value is missing, `if let` when only the present case matters, and `match` to handle each failure case explicitly.

## What has to be true

`require` is what the caller must keep, `ensure` is what the function promises. `result` is the result, and `old(x)` is the value at the start. To speak about a whole list, write `ensure forall x in result: x > 0`.

```kaelo
fn withdraw(mut money: int, amount: int) -> int
  require amount > 0 and amount <= money
  ensure money == old(money) - amount
{
  money -= amount
  money
}

fn main() {
  var money = 100
  print(withdraw(mut money, 30))
}
```
```text
70
```

`run`, `test` and `build --debug` check all contracts. A release build normally leaves them out, except for entry checks on `@export_c`. Use `assert(x > 0)` for a check that must always run.

- `kaelo build` warns about unproven promises and direct calls whose preconditions are unproven and unchecked. In `--json`, see `not_proven` and `unproven_calls`. The `checked` field tells you whether the program will check that condition.
- `--keep-ensure` keeps unproven postconditions. It does not enable internal precondition checks.
- `--keep-contracts` includes `--keep-ensure` and keeps each `require` unless all direct callers satisfy it. Checks stay on functions passed as values, exported functions and public library entry points. With `--fast`, these options retain all the corresponding user checks because arithmetic can wrap.

For a direct call with an unproven `require`, `kaelo check` can try a bounded run from `main()`, including calls through helpers. It stops before external I/O. A violation reproduced from `main()` gives exit code 1. A generated input that violates a helper's callee precondition alone is a warning.

`kaelo check` also reads the function and tries to prove each `ensure`. There are three answers:

- `proven, whenever the function ends`: each time the function ends, the promise holds, for every input that `require` allows. It is not proven that the function ends: a loop without end, or a stop because of a mistake, is another matter.
- `wrong for clamp(1, 0, 0)`: the promise is wrong, and this is a call that shows it. The compiler works out the values, makes that call, and only reports what really went wrong. The command ends with code 1.
- `not proven`: the compiler is not sure. That does not mean it is wrong. `kaelo test` will try it with many more values.

If the `ensure` itself stops the program (it reads outside of a list, divides by 0, or a number gets too large), the promise is wrong too, and you see the call. Whole numbers, the length and items of lists, structs, enums and loops can be proven, even a binary search in a sorted list. The compiler reads short helper functions by itself, so they need no `ensure` of their own. It cannot prove anything about numbers with a fraction yet, nor about what a text says.

`kaelo safety` answers a different diagnostic question: can a function stop with an error at all (panic, integer overflow, division by zero, bad shift, checked cast, out-of-bounds index or slice)? It is separate from `ensure`: a function can prove every postcondition and still stop at `x = 0` or at the largest `int`. Each function gets one status: `counterexample` with a concrete input that stops, `safe` when every path in the supported scope was followed without one, or `unknown` when a callee, FFI, GPU code, unsupported construct or solver limit leaves part of it unchecked. `unknown` is never reported as `safe`. `kaelo safety --json` prints the structured result. This is only a diagnostic signal: it is not a termination proof and no compiler mode currently preserves it.

### Fast, and still right

A condition may call functions of the program. So to write a fast function, first write one that is easy to read, and then promise that both give the same:

```kaelo
fn plain_blur(a: [int]) -> [int] {
  var out = [0; a.len]
  for i in 0..a.len {
    let left = if i > 0 { a[i - 1] } else { 0 }
    out[i] = left / 2 + a[i] / 2
  }
  out
}

@gpu
fn blur(a: [int], mut out: [int])
  require a.len == out.len
  ensure out == plain_blur(a)
{
  parallel for i in 0..out.len {
    let left = if i > 1 { a[i - 1] } else { 0 }
    out[i] = left / 2 + a[i] / 2
  }
}
```
```text
a.klo:13: wrong for blur([2, 0], mut [0, 0]): 'ensure out == plain_blur(a)' does not hold
a.klo: a promise does not hold
```

This is the answer of `kaelo check`: the fast one has a small mistake (`i > 1` instead of `i > 0`), and this input shows it.

A finished program never runs `plain_blur`, so the promise costs no time. A function that a condition calls may only compute: it does not print, touches no file, changes nothing, and does not call the function that is being checked. You pass lists to it as usual; a function that keeps one gets a copy.

## One function for many types

```kaelo
interface Priced {
  fn price() -> int
}

struct Tea: Priced {
  fn price() -> int { 7 }
}

struct Cake: Priced {
  slices: int
  fn price() -> int { self.slices * 5 }
}

fn largest[T: Ord](items: [T]) -> T? {
  var best = items.first()?
  for x in items { if x > best { best = x } }
  best
}

fn main() {
  let order: [Priced] = [Tea {}, Cake { slices: 3 }]
  print(order.map(|x| x.price()).sum())
  print(largest([3, 9, 2]) ?? 0, largest(["b", "a"]) ?? "")
}
```
```text
22
9 b
```

## Files, keyboard, time, chance

The compiler knows by itself what a function does besides computing. A `pub` function, which other files may use, has to say so with `uses`.
The names are `io`, `fs`, `env`, `proc`, `clock`, `rand`, and `ffi` for functions of C. If you pass a function or a `|x| ...` to somebody else, the place where it is written says it, not the one that calls it.

```kaelo
pub fn count_lines(path: str) -> usize or str uses fs {
  fs.read_file(path)?.lines().len
}

fn main() {
  match fs.write_file("notes.txt", "one\ntwo\n") {
    _ => print("written")
    fail why => print(why)
  }
  print(count_lines("notes.txt") ?? 0)
  let dice = random(1..=6)
  print(dice >= 1 and dice <= 6)
}
```
```text
written
2
true
```

Folders and other programs:

```kaelo
fn main() {
  fs.make_folder("photos/old")
  fs.write_file("photos/a.txt", "one\n")
  fs.append_file("photos/a.txt", "two\n")
  fs.move("photos/a.txt", "photos/old/b.txt")
  print(fs.list("photos") ?? [], fs.is_folder("photos/old"))
  match fs.remove("photos") { _ => print("removed"), fail why => print(why) }
  for path in ["photos/old/b.txt", "photos/old", "photos"] { fs.remove(path) }

  let done = proc.run("python", ["-c", "print(6 * 7)"]) ?? panic("there is no python")
  print(done.code, done.text.trim(), done.errors.is_empty())
}
```
```text
["old"] true
'photos' cannot be removed: the folder is not empty
0 42 true
```

`fs` also joins names of files and takes them apart; `/` works on every system:

```kaelo
fn main() {
  let path = fs.join("photos/2026", "sea.jpg")
  print(path, fs.file_name(path), fs.stem(path), fs.extension(path), fs.parent(path))

  fs.make_folder("store/old")
  fs.write_file("store/a.txt", "three")
  fs.copy("store/a.txt", "store/old/b.txt")
  print(fs.walk("store"), fs.size("store/a.txt"), fs.modified("store/a.txt").date == clock.today())
  for old in ["store/old/b.txt", "store/a.txt", "store/old", "store"] { fs.remove(old) }
}
```
```text
photos/2026/sea.jpg sea.jpg sea jpg photos/2026
["store/a.txt", "store/old/b.txt"] 5 true
```

`fs.walk` gives every file of a folder and of the folders in it. `fs.move` and `fs.copy` never write over what is there. `fs.remove` removes one file, or an empty folder. `fs.list` gives the names in alphabetical order, without the folder.
`proc.run` hands each word to the program itself, not to a command line, so text from a stranger cannot become a command. It waits until that program ends; a `code` other than 0 means that it failed.

There are also `fs.exists(path)`, `io.read_line()`, `input("Name? ")`, `env.args()`, `env.var("HOME")`, `now()` and `sleep(0.5)`. If somebody else chooses the name of a file, join it with `fs.safe_path(folder, name)`: it refuses names such as `../../secret`.

## Dates

```kaelo
fn main() {
  let born = "2026-12-30".to_date() ?? panic("write a day like 2026-12-30")
  print(born, born.weekday(), born.add_days(7), born.add_months(2))
  print(f"{born.day:02}/{born.month:02}/{born.year}", born.days_until(Date { year: 2027, month: 1, day: 30 }))
  let start = born.at(23, 59)
  print(start, start.add_seconds(90), start.seconds_until(born.add_days(1).at(0, 0)))
  print("30/12/2026".to_date(), "2026-02-29".to_date(), clock.today() > born.add_days(-9999))
}
```
```text
2026-12-30 3 2027-01-06 2027-02-28
30/12/2026 31
2026-12-30 23:59:00 2026-12-31 00:00:30 60
None None true
```

- A `Date` is a day, and a `DateTime` is a day and a time of that day (`t.date`, `t.hour`, `t.minute`, `t.second`). Both can be compared, sorted, written to JSON and read from it.
- `clock.today()` is today, and `clock.date_time()` is this moment, by the clock of this computer. `clock.unix()` is the number of seconds since 1970, for talking to other programs. `now()` is only for measuring how long something takes.
- `weekday()` is 1 for Monday and 7 for Sunday. `add_months` goes back to the last day of the month if that month is shorter.
- Only `2026-12-30` is read, because `1/2/2026` means another day in another country. `"2026-12-30 14:05".to_date_time()` gives the time too.
- There are no time zones yet. To use a day as the key of a table, take its text: `count[d.text()] += 1`.

## JSON

Declare the struct, and that is all: `json.write` writes it and `json.read` reads it. The type of what receives it says what has to be read.

```kaelo
struct Item { name: str, price: int }
enum Status { New, Sent(str) }
struct Order { id: int, items: [Item], status: Status, note: str?, vip: bool = false }

fn load(text: str) -> Order or str {
  let order: Order = json.read(text)?
  order
}

fn main() {
  let order = Order { id: 7, items: [Item { name: "pen", price: 5 }], status: Status.Sent("Oslo"), note: None }
  print(json.write(order))
  print(load("{\"id\": 8, \"items\": [], \"status\": \"New\"}"))
  match load("{\"id\": 8,\n \"items\": [{\"name\": \"ink\", \"price\": \"low\"}]}") {
    order => print(order)
    fail why => print(why)
  }
}
```
```text
{"id":7,"items":[{"name":"pen","price":5}],"status":{"Sent":"Oslo"},"note":null,"vip":false}
Order { id: 8, items: [], status: New, note: None, vip: false }
line 2, column 37: a whole number belongs here, and there is '"'
```

- A missing field is an error, unless it has a default value or may be missing (`str?`). A field that nobody knows is skipped. A number that does not fit, two fields with one name, and text left over at the end are reported with line and column.
- To take something else if it fails: `let n: int = json.read(text) ?? 0`.
- `json.pretty(x)` writes it over several lines, for people.
- If you do not know the shape yet, read a `Json`: `let any: Json = json.read(text)?`, and then `match` it with `Null`, `Bool`, `Int`, `Float`, `Text`, `List` and `Object`.
- Bytes to text: `bytes.to_base64()`, `bytes.to_hex()`. And back: `text.from_base64()`, `text.from_hex()`, which give `None` if the text is not of that form.

## Several files

```kaelo store.klo
pub struct Item { name: str, count: int }

pub fn total(items: [Item]) -> int { items.map(|x| x.count).sum() }
```
```kaelo
import "store.klo"

fn main() {
  let items = [store.Item { name: "pen", count: 3 }, store.Item { name: "ink", count: 4 }]
  print(store.total(items))
}
```
```text
7
```

Without `pub`, other files do not see it. For another name: `import "store.klo" as s`. You can also `import` a library of C through its `.h` file: see [ADVANCED.md](ADVANCED.md).

## Tests

```kaelo
fn half(x: int) -> int
  ensure result * 2 == x
{
  x / 2
}

@test
fn four() { assert_eq(half(4), 2) }

@test
fn sorting_keeps_the_length(v: [int]) {
  var w = v.clone()
  w.sort()
  assert_eq(w.len, v.len)
}

@test(stops = "out of bounds")
fn no_third_element() { print([1, 2][2]) }
```
```text
a.klo:2: wrong for half(1): 'ensure result * 2 == x' does not hold (result * 2 = 0, x = 1)
a.klo: a promise does not hold
```

This is the answer of `kaelo check`: `half` is wrong for odd numbers.

`kaelo test` does three things:

1. It runs every `@test`. If a test takes something, the values are made up.
2. It calls every other function with 0, negative numbers, empty text, empty lists and so on. If a function has a `require`, it looks for values that keep it. Above, it also reports `FAIL half(1)`, though nobody wrote a test for odd numbers. Such a call ends right before the function touches a file, waits, or ends the program, so nothing is left behind on your computer.
3. It reports each test that forgets to give memory back.

In a test:

- `sleep(3600)` does not wait: the clock jumps ahead, and `now()` with it.
- `random(...)` gives the same numbers each time, so what failed once fails again in the same way. `--seed 5` takes other numbers.
- For files, ask for a folder of its own that is still empty: `let folder = fs.temp_folder("name")`. It goes away after the test. In an ordinary program it stays until you remove it.
- If a file has not changed, nor any that it imports, `kaelo test` gives the results of the last time. Tests that read files, look at the clock, or call other programs or functions of C run every time.

`@test(fuzz = 100)` takes a `mut rng: Rng` and runs 100 times. `--filter name` runs some of them, and `--seed` repeats exactly what failed.

## Step by step

Where you do not know yet what to write, write `???`. `kaelo check` says what belongs there, and what you have for it:

```kaelo
struct Item { name: str, price: int }

fn to_pay(items: [Item], percent: int) -> int
  require percent >= 0 and percent <= 100
{
  let sum = items.map(|x| x.price).sum()
  ???
}
```
```text
a.klo:7: '???' has to be int
  there is sum: int, percent: int, items: [Item]
  this fits: sum, percent
  require percent >= 0 and percent <= 100
a.klo: one part is not written yet
```

A program with a `???` still runs, and stops when it gets there. `kaelo build` does not make a finished program out of it.

- `kaelo fmt folder` lays out all files in the one way there is; there is nothing to choose. Statements written next to each other on one line become separate lines, and a line you break inside an expression stays one step deeper. A comment takes the place of the code it explains.
- `kaelo diff old.klo new.klo` says which function of the new version does something else, and for which input: `cut(1, 1): the old one gives 1; the new one gives 0`. Run it after you have made something shorter or faster.
- `kaelo replace-fn file.klo Item.total < new.txt` replaces exactly one function. If the new one is wrong (including breaking a contract of an imported function), the file stays as it was. With `--strict`, it also refuses to lose any previously proven obligation or to introduce new `???` holes; without `--strict`, a `???` draft may still be written.

Every command answers in JSON if you add `--json`.

## What the compiler takes care of

- No variable without a value, no `null`, no reading outside of a list, no number that silently gets wrong.
- Nothing is used after it is given back, or given back twice. Memory goes back as soon as it is no longer needed, and there is no garbage collector that makes the program wait.
- Two threads never write to the same place: the compiler refuses it.
- No error is forgotten, and no `match` misses a case.
- Invisible letters and letters that turn the direction of the text are refused in a source file.
- Where `+ - *` should wrap around, say so: `+% -% *%`.

If you write something as in another language, the error has a line `fix:` that says how to write it here.

Threads, speed, the graphics card, calling Kaelo from Python and C#: [ADVANCED.md](ADVANCED.md). One program with everything in it: [SYNTAX.klo](SYNTAX.klo).
