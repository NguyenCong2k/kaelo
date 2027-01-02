# Kaelo

A programming language that reads like Python, runs as fast as C++, and says where a fast version differs from the plain one, before you run it.

Write the function the obvious way. Write it again for the graphics card, and promise that both give the same:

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

That is what `kaelo check a.klo` answers, without a test: somebody wrote `i > 1` instead of `i > 0`, and `[2, 0]` shows it. A finished program never runs `plain_blur`, so the promise costs no time.

Kaelo has no garbage collector and no `null`. It does not read outside of a list, and a number that gets too large stops the program instead of silently becoming wrong.

## Install

You need Windows 11, Python 3.12 or later, LLVM 22 or later, and the C++ libraries of Visual Studio (Build Tools are enough). For `@gpu`, an NVIDIA card with its driver; without one, the threads of the processor do that work.

```powershell
winget install LLVM.LLVM
```

```powershell
pip install .
```

`pip` downloads nothing: Kaelo needs no other package. Without installing, write `python -B kaelo.py` where this page says `kaelo`.

## Use

```powershell
kaelo run file.klo        # run it
kaelo check file.klo      # look for mistakes and wrong promises, without building
kaelo safety file.klo     # diagnose possible error stops separately from contracts
kaelo trace a.klo --fn blur --args "[2,0], [0,0]"  # follow the example above, step by step
kaelo test                # run the tests, and call every function with made-up values
kaelo build file.klo      # make a program (.exe), or a library (.dll) if there is no main
kaelo fmt .               # lay out the files in the one way there is
```

`--json` makes every command answer in JSON. `kaelo build --help` lists the options.

Python can import a Kaelo file as if it were Python ([more](docs/ADVANCED.md#calling-kaelo-from-python)):

```python
import kaelo.importer
import fast          # fast.klo, built on the first import
```

An AI can ask the compiler while it writes: `kaelo mcp` ([more](docs/ADVANCED.md#an-ai-that-asks-the-compiler)).

| Read | To |
|---|---|
| [GUIDE.md](docs/GUIDE.md) | learn to write Kaelo; one page is enough, for people and for an AI |
| [SYNTAX.klo](docs/SYNTAX.klo) | see everything there is in one program |
| [ADVANCED.md](docs/ADVANCED.md) | use threads, the graphics card, Python, C# and C |
| [KNOWN_ISSUES.md](docs/KNOWN_ISSUES.md) | know what Kaelo does not do, before you rely on it |
| [ARCHITECTURE.md](ARCHITECTURE.md) | change the compiler |

## How fast

Milliseconds, the best of 27 runs on an i7-12700KF. C++ is `clang++ -O3 -mavx2`; Rust is `rustc -Copt-level=3 -Ctarget-feature=+avx2`; Kaelo is what `kaelo build` makes by default, with its checks of numbers and indexes.

### One core

Sources: [kernels.cpp](bench/versus/kernels.cpp), [kernels.rs](bench/versus/kernels.rs), [kernels.klo](bench/versus/kernels.klo).

| The same loop | C++ | Rust | Kaelo |
|---|---:|---:|---:|
| `sieve` | 9.33 | 9.31 | 8.84 |
| `matmul` | 5.39 | 6.19 | 5.10 |
| `nbody` | 11.80 | 10.24 | 8.66 |
| `max_f64` | 84.55 | 84.25 | 84.43 |
| `collatz` | 29.24 | 30.89 | 30.07 |

In plain loops Kaelo is about as fast as C++ and Rust. The other nine measure the library more than the compiler, and there Kaelo is ahead, by up to 6 times, because its own sort, tables and memory are made for this, and those of C++ have to keep promises that Kaelo does not make. `python -B bench/versus/run.py` measures all fourteen on your computer.

### All cores (20 threads)

The same four loops using a thread pool in C++ and Rust (with Windows EcoQoS disabled on worker threads to match Kaelo's runtime) and `parallel for` in Kaelo. Sources: [parallel.cpp](bench/versus/parallel.cpp), [parallel.rs](bench/versus/parallel.rs), [parallel.klo](bench/versus/parallel.klo).

| The same loop | C++ | Rust | Kaelo |
|---|---:|---:|---:|
| `matmul` | 2.83 | 2.37 | 2.65 |
| `nbody` | 9.16 | 9.08 | 8.72 |
| `primes` | 31.64 | 31.69 | 31.28 |
| `blur` | 20.02 | 17.29 | 20.40 |

`python -B bench/versus/run_parallel.py` measures all four on your computer.

## Work on the compiler

```powershell
python -B tests/run_tests.py                       # everything, in parallel
python -B tests/run_tests.py -k borrow             # only the tests with this name
python -B tests/run_tests.py --sanitize address    # look at every use of memory, in the runtime too
python -B tests/run_tests.py --sanitize thread     # find two threads that touch the same place
```

What was done once is remembered in `.kaelo-cache/`, right here: the built runtime, the tree of each file, the functions that were checked. What nobody used for 7 days goes away by itself, Git ignores the folder, and you can remove it at any time. An installed Kaelo keeps it in your user folder instead.

## License

MIT. See [LICENSE](LICENSE).
