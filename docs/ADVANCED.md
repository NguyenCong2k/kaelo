# Advanced Kaelo

Read [GUIDE.md](GUIDE.md) first. An ordinary program needs nothing of this page.

## Threads

To share a list among threads, let each round write to its own item:

```kaelo
fn double_all(v: Slice[float], mut out: Slice[float])
  require v.len == out.len
{
  parallel for i in 0..v.len { out[i] = v[i] * 2 }
}

fn main() {
  let v = [1.0, 2.5, 4]
  var out = [0.0; 3]
  double_all(v, mut out)
  print(out)
}
```
```text
[2, 5, 8]
```

A `Slice[T]` looks into a list without copying it. A function may take one, but not return it or keep it.

What several threads use goes into a `Mutex`, and changes only within a `lock`:

```kaelo
fn main() {
  let hits = AtomicI64.new(0)
  let squares: Mutex[[int]] = Mutex.new([])
  parallel for id in 0..4 threads 4 {
    for _ in 0..100 { hits.fetch_add(1) }
    lock list = squares { list.push(id as int * id as int) }
  }
  print(hits.load(), squares.into_inner().sorted())
}
```
```text
400 [0, 1, 4, 9]
```

If you need two at a time, lock them in the same order everywhere. Two threads that lock them in opposite orders would wait for each other for ever: the program notices, stops, and names the line.

Two different things at the same time:

```kaelo
fn main() {
  var left = 0
  var right = 0
  parallel {
    spawn { for i in 0..100 { left += i } }
    spawn { for i in 100..200 { right += i } }
  }
  print(left, right)
}
```
```text
4950 14950
```

To add things up, or to find the largest or smallest, write it as in an ordinary `for`:

```kaelo
fn main() {
  let v = (0..1_000_000).map(|i| (i % 1000) as int)
  var total = 0
  var most = 0
  parallel for i in 0..v.len {
    total += v[i]
    most = most.max(v[i])
  }
  print(total, most)
}
```
```text
499500000 999
```

- You can use `+=`, `-=`, `+%=`, `x = x.max(...)` and `x = x.min(...)`, one of them for each variable. The variable is a number from outside of the loop. The loop cannot read it, because nobody knows yet what it is.
- The result does not depend on the number of threads. For whole numbers only the final sum has to fit in its type; if it does not, the program stops. Numbers with a fraction are added in one fixed order, so every run gives the same digits, on the processor and on the card. That order is not the one of an ordinary `for`, so the last digits may differ from those of a `for`.

If two threads write to the same place, the program does not compile, so there is nothing to hunt for while it runs.

You may write `parallel` within a branch or a round of another `parallel`. Whichever thread is free takes some of the work that is left, in any of the loops, so you need not work out how many parts there should be.

To hand things from one branch to another while both run, use a `Channel`. The number in parentheses says how many things may wait in it: when it is full, the sender waits, and when it is empty, the receiver does.

```kaelo
fn main() {
  let jobs: Channel[int] = Channel.new(16)
  let done: Channel[str] = Channel.new(16)
  var total = 0
  parallel {
    spawn {
      for i in 0..1000 { jobs.send(i) }
      jobs.close()  # there will be no more
    }
    spawn {
      parallel for worker in 0..4 threads 4 {
        for job in jobs { done.send(f"job {job}") }  # until it is closed and empty
      }
      done.close()
    }
    spawn { for text in done { total += text.chars().len as int } }
  }
  print(total)
}
```
```text
6890
```

What was sent belongs to the receiver. `jobs.receive()` takes one thing, and gives `None` when the channel is closed and empty. If a forgotten `close()` makes all threads wait for each other, the program stops and names the line that waits. It does not hang.

## Memory to use again

```kaelo
fn main() {
  var work = Arena.with_capacity(4096)
  for round in 0..3 {
    let mark = work.mark()
    var row = work.alloc[int](100)
    row[5] = round
    print(row[5] + row.len as int)
    work.rewind(mark)
  }
}
```
```text
100
101
102
```

An `Arena` asks for memory once, and uses it again in each round. You need it only if you have measured that asking for memory makes the program slow.

A loop that reads a few fields of very many items is faster if each field is a list: `struct Boxes { w: [float], h: [float] }`. See [columns.klo](../examples/columns.klo).

## Libraries of C

`import` the `.h` file. Nothing has to be declared again: functions, structs, constants and `#define` keep the names they have in C.

```kaelo
import "stdio.h" as c

# Closes itself when it is no longer needed.
struct File {
  p: CMutPtr[c.FILE]
  mut fn drop() { unsafe { c.fclose(self.p) } }
}

fn open(path: str) -> File or str {
  let p = unsafe { c.fopen(path, "rb") }
  if p == None { fail f"cannot open {path}" }
  File { p }
}

fn first_bytes(path: str) -> [u8] or str {
  let file = open(path)?
  var room: [u8] = [0; 16]
  let n = unsafe { c.fread(mut room, 1, room.len, file.p) }
  room.truncate(n)
  room
}
```

- The `.h` file is looked for next to the file that imports it, then in each `-I folder` (or `include_dirs` under `[link]` in `kaelo.toml`), then in the system. A `.c` file of the same name next to it is built too. For a library that is built already, add `-l name`.
- What you give to C: text as it is; a list as `v` if C only reads it, and as `mut v` if C writes to it; `mut x` if C returns something through `x`; `None` for an empty pointer; for a callback, the name of a function.
- What you get from C: `p[0].x` reads and `p[0].x = 5` writes what the pointer points to; `p == None` asks whether it is empty; `String.from_cstr(p)` takes the text out, which may fail, so add `?? ""`; `p as CPtr[int]` treats a `void*` as another type.
- Whatever uses a pointer stands in `unsafe { }`, because nobody can check what C does. A `pub` function that calls C says `uses ffi`.
- What C hands out (`fopen`, `sqlite3_open`...) belongs into a struct with a `drop`, as above, so that it is always given back.
- A variable of C, and a `#define` that only has a value while the program runs, is read with a call: `c.stderr()`, `errno.errno()`. A field called like a word of Kaelo gets a `_`: `e.in_`. A struct called like a function gets `struct_`: `struct_stat`.
- If a program that calls C behaves strangely, build it with `kaelo build --sanitize=address`: the code of Kaelo and the `.c` files next to it stop at the line that uses memory wrongly. If the C code starts threads itself, also build with `--sanitize=thread`: when two threads use the same memory without a lock, the program stops and shows both places, even if it happened to work that time.
- Not possible yet: a `#define` with parameters, functions that take a `va_list`, the parts of a `union` and of a bit field. Write a small C function for them. Without a `.h` file, declare the function yourself: `extern "C" { fn name(x: i32) -> i32 }`.

## Calling Kaelo from Python

Put `@export_c` before the functions that others may call:

```kaelo fast.klo
@export_c
pub fn dot(a: Slice[f32], b: Slice[f32]) -> f32
  require a.len == b.len
{
  var sum: f32 = 0
  for i in 0..a.len { sum += a[i] * b[i] }
  sum
}
```

Then import the file as if it were Python:

```python
import kaelo.importer
import fast

print(fast.dot([1, 2, 3], [4, 5, 6]))
```
```text
32.0
```

- The first import builds the library, which takes a second or two. After that it is only loaded, until the file, or one that it imports, changes.
- Only files of your own project are built: those in the current folder or in that of the program that runs, or in the folder around them that has a `kaelo.toml`. What is built lies there in `.kaelo-cache/`.
- A list of Python is copied. An `array.array`, a `bytearray`, an array of NumPy or of `ctypes` is used where it is, without a copy, if its numbers have the right type. What a function changes (`mut out: Slice[int]`) is there after the call, in a list too.
- A number that does not fit is an `OverflowError`, not another number.
- When the function stops because of a mistake (it divides by 0, reads outside of a list, breaks a `require`, calls `panic`), Python gets a `kaelo.KaeloError` with the message, the file and the line. That holds for mistakes in a `parallel for` and on the graphics card too. You can go on calling it. Two things to know: what the function was holding is not given back (`defer` and `drop` do not run), and a list that it was changing may be half changed.
- The whole program still ends if there is no more memory or stack, if threads wait for each other for ever, or if the mistake happens while other threads may be waiting for this one (through a `Channel` or a `Mutex`).

## Libraries for Python, C# and C

`python -B kaelo.py build fast.klo -o fast.dll --bindgen=py,cs` makes a DLL and the files that call it from Python and C#, to hand to somebody who has no Kaelo.

- C# gets a `KaeloException` where Python gets a `KaeloError`.
- For C, a mistake ends the program, as it does in C. To take care of it yourself, call `KaeloTakeStops(1)` once, and after each call ask `KaeloStopText()`: it is `NULL` if all went well.
- The `require` of an `@export_c` function is always checked, in a finished library too, because Kaelo cannot see who calls it. If you trust the caller, add `--unchecked-entry`.
- An `f32` takes half the memory of a `float`, and one instruction works on more of them, but only about 7 digits are right.
- A struct of Kaelo that goes to C and back needs `@repr_c`. `char name[64]` in C is `name: [u8; 64]`; take the text out with `r.name[..r.name.index_of(0) ?? 64].decode()`.
- A library that also calls C itself: [engine.klo](../examples/engine/engine.klo).

If you hand a library to others, add `--cert`. Next to `fast.dll` there will be a `fast.dll.cert.json`, which says:

- what the library uses: files (`fs`), other programs (`proc`), C (`ffi`)... If it lists nothing, the library only computes;
- what each function requires, which `ensure` is proven and which is not, and which calls may break the `require` of the function they call;
- from which files it was built and how, and where there is an `unsafe`.

Nobody has to believe that note. `python -B kaelo.py cert fast.dll` builds the library again from its source and compares every byte, because the same source always gives the same file. Without the source, it can only say whether this is the file that the note speaks of. It runs nothing of somebody else: a project cannot bring extensions of its own. A note speaks only of what lies beside it or inside its project: `--cert` refuses a build whose note would point anywhere else. `--cert` does not go together with `--debug` or `--sanitize`.

## Projects

Put a `kaelo.toml` into the top folder, as in [examples/project](../examples/project). Then `kaelo build` and `kaelo test` need no file name.

```toml
[project]
name = "billing"
entry = "src/billing.klo"
emit = "dll"

[build]
test_before_release = true
```

## More about tests

- `kaelo test --parity` runs the tests in the debug build and in the finished one.
- `kaelo test --strict` counts everything that looks doubtful as a failure.
- `kaelo contract file.klo` breaks each function on purpose, and looks whether its `ensure` notices. It prints a number; `--expect NUMBER` fails if somebody has quietly changed the contracts.
- `kaelo check --copies` shows where a whole list or text is copied.

## An AI that asks the compiler

`kaelo mcp` waits for questions in the [Model Context Protocol](https://modelcontextprotocol.io), so Claude, Cursor and any other tool that speaks it can use it. For Claude Code:

```powershell
claude mcp add kaelo -- python -B C:\path\to\kaelo\kaelo.py mcp
```

The AI then has these commands: `guide` reads how to write Kaelo, one part at a time; `check`, `outline`, `replace_fn`, `fmt`, `diff`, `test`, `run`, `trace` and `build`. The compiler stays in memory, so to `check` a small file takes about 10 milliseconds. A command that runs a program does so in a process of its own, which is stopped when it takes too long (60 seconds, or `seconds`). It has the rights of the user who started it: a program that it runs can read and write that user's files.

To follow a function without writing `main`, ask `trace` with these arguments after saving the README example as `blur.klo`. At `i = 1`, compare `left` in `blur` (0) with `plain_blur` (2). The final `ensure` fails.

```json
{"file":"blur.klo","fn":"blur","args":"[2,4,6], [0,0,0]","watch":["i","left","out"],"limit":50}
```

The same call from a terminal is `kaelo trace blur.klo --fn blur --args "[2,4,6], [0,0,0]" --watch i --watch left --watch out --limit 50`. Arguments work as in `run --fn`. The JSON steps record function calls and returns, loop entries, which way an `if` went and writes. Each has a source line. Calls and returns point at the function declaration. A call at depth 2 with `rounds: [1, 3]` is two calls down, in the second outer and fourth inner iteration. Both counts start at zero. Calls made by contracts count too. On a runtime error, read `failed_at` and `diagnostics` even if the error came after this page.

`watch` selects variables. Leave it out to see them all. Values are previews (up to six items per list). An indexed write also gives the index and value. A page has at most `limit` steps (default 100, maximum 500) and may be shorter to fit. For more, repeat the same request with `skip` set to `next_skip` until it is null. Each page runs the whole call again, so use repeatable inputs and code. The interpreter suppresses `print` and advances a simulated clock for `sleep`. The interpreter refuses external operations such as file writes and reading input. Parallel loops follow the interpreter's order, which cannot tell you the scheduling on a CPU or GPU.

### Stop where a value changes

For a long loop, add `until` instead of paging. This example keeps up to eight steps ending at the first write of zero to `out[1]` in `blur`.

```json
{"file":"blur.klo","fn":"blur","args":"[2,0], [0,0]","until":"blur::out[1] == 0","limit":8}
```

From a terminal, use `kaelo trace blur.klo --fn blur --args "[2,0], [0,0]" --until "blur::out[1] == 0" --limit 8`. Leave off `blur::` to watch the name in any function. A condition like `i >= 50000` checks a parameter, loop variable, binding or write when its value becomes available. An indexed condition checks a direct write to that index, even outside the preview. The matching variable is shown even if absent from `watch`. Compare with a finite JSON number using `==`, `!=`, `<`, `<=`, `>` or `>=`, or with `true` or `false` using `==` or `!=`. The tool never executes code in a condition.

With `until`, omit `skip`. The last steps stay in a bounded buffer. Read `stopped` to tell how far the interpreter got.

- `condition` means it stopped immediately at a match. There is no final result and later code may still fail.
- `return` means it finished without a match.
- `error` means it failed before a match. To keep the last steps leading to a runtime error without choosing a variable, use `"until":"error"`. The process timeout still applies.

At a stop or a failure, `callers` gives up to 16 recent call sites, outermost first. An unequal list comparison produces a `difference` event with both lengths or the first differing index and both values. This also applies to intentional `!=` comparisons. In the README example, `"until":"error"` ends with index 1, left 0 and right 1.

## In an editor

`kaelo lsp` talks to editors in the [Language Server Protocol](https://microsoft.github.io/language-server-protocol/). For VS Code, and editors of its family that take a `.vsix` file, such as Cursor, pack the extension and install it:

```powershell
python editors\vscode\pack.py
```

```powershell
code --install-extension editors\vscode\kaelo.vsix
```

A `.klo` file then has colours, and while you type, before you save it:

- mistakes are underlined, with the way to correct them; a wrong `ensure` shows the call that breaks it; a `???` shows what would fit there;
- the mouse on a name shows its type, and on a function its first line with every `require` and `ensure`;
- after a dot you see what there is; F12 goes to the declaration; saving lays the file out as `kaelo fmt` does.

## Secrets

- `same_secret(a, b)` looks at every byte, so nobody can guess a secret by measuring the time; only its length may show. `wipe(mut key)` writes zeros over it before the memory goes back.
- Text that grew may have moved, and left an old copy behind, so give a secret key its full length from the start. A copy has to be wiped by itself.
- `random` comes from ChaCha20, with a seed from the operating system.
- `fs.safe_path` only looks at the name. If a stranger can make links (symlinks) in that folder, you have to stop them yourself.

## The graphics card

Write `@gpu` before a function, and its `parallel for` loops run on the graphics card. An NVIDIA card and its driver are all it needs. On a computer without a card, the threads of the processor do the work. Both give the same result, and stop at the same mistakes: a number too large, a division by 0, an index outside of the list. If several rounds make a mistake, the one with the smallest number is reported.

```kaelo
@gpu
fn blur(from: [float], mut to: [float]) {
  parallel for i in 0..from.len {
    to[i] = if i == 0 or i + 1 == from.len { from[i] } else { (from[i - 1] + from[i] + from[i + 1]) / 3.0 }
  }
}
fn main() {
  var a = [9.0, 0.0, 0.0, 0.0, 9.0]
  var b = a.clone()
  for _ in 0..10 {
    blur(a, mut b)
    blur(b, mut a)
  }
  print(a[2] > 8.0)
}
```
```text
true
```

- Lists go to the card and come home by themselves. In the `for` above they stay on the card until the processor has to read them, so they are not copied 20 times.
- If round `i` only uses item `i` of each list, as in `out[i] = a[i] * 2`, a large list goes through the card in pieces. So a list may be larger than the memory of the card. A list that every round writes over is not copied to the card.
- A loop on the card works with numbers, structs, enums, tuples, lists of a fixed length, and lists that are there already. It does not print, makes no lists or text, and calls no function that calls itself. The rest of the function runs on the processor, and has no such limits.
- `sin`, `cos`, `exp`, `ln` and `pow` are as exact on the card as on the processor, but the last digit may differ; everything else gives exactly the same. A card for games computes an `f32` many times faster than a `float`: if that is exact enough, use `f32` in a `@gpu` loop.
- A loop that does very little for each item, such as one addition, is often slower than on the processor, because of the copying.
- Adding up in a `parallel for` works on the card too, and gives exactly what the processor gives.
- Call a `@gpu` function in a `spawn`, and the processor and the card work at the same time.
- If the lists of a loop do not fit in the memory of the card, the processor does that loop, and the others still run on the card.
- `KAELO_GPU=say` prints the name of the card, and each loop that had to go back to the processor; `KAELO_GPU=off` uses the processor; `KAELO_GPU=opencl` goes through OpenCL. `--gpu-backend=cpu` builds a program without code for the card; `--gpu-backend=wgsl` also writes a `.wgsl` file for WebGPU, which does not check numbers or indexes.
- `kaelo run` and `kaelo test` always use the processor.

Another example: [kernels.klo](../examples/gpu/src/kernels.klo).

## As fast as possible

`python -B kaelo.py build --fast file.klo` leaves out the check whether a number is too large. You rarely need it: a finished program asks before the loop, or once at its end, instead of in each round. Tables such as `best[i] = best[i].max(best[i - n] + x)` are no exception: the program remembers the largest number in `best`, so the whole loop asks one question, and is as fast as with `--fast`. For that, `best` has to be made in the function itself, and no other function may change it (`mut best`). It still stops where it should, with one difference: if several operations in a loop that writes to a list get too large, it may only say `a number in this loop does not fit in its type`, and not which one. Use `--fast` only for what is well tested, and if you have measured that it helps. To compare with C++ and Rust on your own computer, run `python -B bench/versus/run.py`; the column `checked` is with these checks.
