# A map of the source

A program goes through four layers, each in its own folder. A later layer uses the earlier ones, never the other way round. MIR instruction contracts and the boundary between verified rules and assumptions are in `docs/MIR_SEMANTICS.md`.

```text
file.klo -> syntax/ -> sema/ -> interp/   runs at once, checks every contract
                           -> codegen/  -> LLVM -> .exe .dll .so .o
                           -> mir/      -> verified typed CFG (incremental parallel path)
```

| Folder | What it does | Which file to open |
|---|---|---|
| `core/` | what every layer uses | `tree.py` the tree of a program and the only way to walk through it (`children`, `walk`, `operands`), `config.py` frozen `BuildConfig` and per-build `ContractPlan` passed separately from `TypedProgram`, `decisions.py` stable check identities, structural slots and per-build decision records/comparison (never stored on sema data), `evidence.py` canonical evidence/certificate record (`rule`/`rule_version`, `assumptions`, `dependencies`, `source_span`, `scope`), `ops.py` single contract for builtin operation kinds (`OpSpec`, `BUILTIN_OPS`, `MUTATING_KINDS`), enforced against the interpreter and codegen dispatch registries, `cache_policy.py` shared `.kaelo-cache/` PID lease, sweep, and atomic write policy, `constants.py` the type of a constant, `flow.py` whether anything runs after a statement, `templates.py` declarations with type parameters, `types.py` how a type is written and read, `layout.py` the size of a type and where its parts lie, `c_abi.py` how a struct goes through C, `diagnostics.py` the error codes, `clang.py` calls clang and keeps the results in `.kaelo-cache/`, `child.py` programs that end together with Kaelo, `kept.py` keeps a result with the mark of everything it was made from, `start.py` puts the compiled Python code of all files into one file there, so that every command starts fast, and delegates daily/stale cleanup to `cache_policy.py` |
| `syntax/` | text into a tree | `lexer.py`, `parser.py` declarations, `statements.py`, `expressions.py`, `patterns.py`, `types.py`; `old_words.py` advice for what is written as in another language; `modules.py` reads the files that are imported, `kept_tree.py` takes the tree of a file that has not changed (nearly ten times as fast as reading it again); `c_header.py` reads `.h` files; `display.py` puts errors into the words of the program |
| `sema/` | checks | five folders, see the table below; `common.py` is what all five use |
| `mir/` | incremental typed-CFG lowering for scalar, text, composite and collection values, kept as a verified parallel path | `ir.py` immutable locals/blocks/instructions/terminators (`Trap`, `TrapText`, `Intrinsic`, `Builtin`, `Alias` storage sharing, `FnRef`/`Invoke`, inout copy-out calls, aggregate constructor/extractor/move/drop instructions), `aggregates.py` struct/enum/container type table plus runtime `StructValue`/`EnumValue` values and ownership/drop analysis, `collections.py` mutable runtime wrappers for text, vectors, maps, sets, arrays, slices, `Mutex` and `Atomic` cells plus shallow-copy, deep-clone, value-copy and key-normalization rules, `builtins.py` reference semantics for the generic `Builtin` instruction (`SUPPORTED_KINDS`: vectors, slices, maps, sets, shared cells, text, formatting, I/O, closure callbacks, constant sequences), `lower.py` typed AST -> CFG including structs/enums/tuples/Option/Result, enum match/destructuring, fields/tuple indexes, text and collections, slices/arrays, closures and function pointers (with mutable captures boxed for `sort_by` callbacks), user methods with place copy-in/out, ownership moves/drops, scalar/collection contracts with deep `old()` snapshots, sequential lowering of `parallel for`/`parallel scope`, `Mutex`/`lock`, atomics, `defer`/`unsafe` and numeric methods (interfaces, channels, arenas, FFI pointers/extern calls and host libraries raise `MirUnsupported`), `bounds_proof.py` versioned certificate-rule registry and independent checkers for `loop_range_bounds` (bounds), `const_arith_safe` (overflow/div/shift), `fnref_nonnull` (null guard) and `const_slice_guard` (slice guard) evidence (re-derives each claim from the MIR CFG; rejects malformed or fake claims/versions, builds CFG analysis lazily only for `proven_sema`, proposes static guard certificates with `static_guard_evidence`, and lowering downgrades uncertified sema claims to unproven), `facts.py` immutable MIR facts (contract obligations with stable `obligation_id`, evidence counts, call edges), `verify.py` structural/type/ownership/single-assignment invariants and full `Builtin` signature checks (`validate_builtin`, `verify_program`), `interpret.py` reference semantics for differential tests, `scalars.py` shared scalar arithmetic/cast/coercion/numeric-method rules (integers, floats, bools) |
| `interp/` | runs without building | `machine.py` statements and operators, `builtins.py` dispatch for every builtin operation kind (`INTERP_BUILTIN_OPS`), `library.py` the library, `crew.py` the branches of a `parallel` that wait for each other through a `Channel`, `system.py` files, folders, other programs |
| `codegen/` | the tree into LLVM | `module.py` puts the whole program together, `base.py` the frame of a function, `builtins.py` dispatch for every builtin operation kind (`CODEGEN_BUILTIN_OPS`), `expressions.py`, `statements.py`, `mir_pilot.py` the default per-function MIR -> LLVM route for eligible functions over integer/bool scalars, function pointers, integer slices, read-only scalar `Vec[T]` parameters and non-owned structs/tuples/fixed arrays/enums (including scalar contracts `require`/`ensure`/`old`, scalar/fn-pointer/method internal calls, non-slice and slice `inout` parameters via the same ABI as AST codegen, slice views/`fill`/`swap`/`copy_from_slice` bulk methods, array iteration/`first`/`last`, fixed-array `sort` via shared `@sort_numbers`, match/enum tests, by-value and by-address aggregate ABI, and debug `!dbg` locations/lexical-block scopes/local variables (`DILocalVariable` + `llvm.dbg.declare`)) (reads `mir.ir`/`mir.lower`; everything else falls back to the AST path with a reason; tests may set `mir_pilot=False` as the independent AST oracle), `clear.py` loops that need no check in each round, `tops.py` remembers the largest number of a list so that not every addition has to ask, `containers.py`, `library.py`, `c_abi.py` calls C and is called by it, `heap.py` memory, `glue.py` copies values and ends them, `debug_info.py` what a debugger reads, `card.py` the `@gpu` loops, `opencl.py` writes LLVM as OpenCL C, `stay.py` when a list may stay on the card |
| `runtime/` | what goes with a program | `runtime.c`, `threads.c` threads, `Mutex`, `Channel`, and stops that somebody takes, `system.c` files, folders, other programs, `gpu.c` talks to the card, `opencl.c` does so without CUDA, `card_math.cpp` is `sin`, `exp`... for the card, `decimal.c` numbers with a fraction to text and back; `races.c` finds two threads at the same memory (only with `--sanitize=thread` on Windows); `cache.py` works out the table of powers for it, compiles once, and keeps the result |
| `std/` | the library, written in Kaelo | `lists.klo`, `texts.klo`, `tables.klo` tables and sets, `heaps.klo`, `numbers.klo`, `files.klo` files and paths, `dates.klo`, `json.klo`, `encoding.klo`. `sema/names/prelude.py` reads all files here as one; a program only gets the functions and types that it uses |
| `extensions/` | what `@test`, `@gpu` and any installed extension mean | each has a folder with a `plugin.py`; `registry.py` discovers them and loads their attributes, build options, and hooks |
| `python/kaelo/` | what a Python program imports | `importer.py` lets it import `.klo` files; it calls the compiler as another program, and loads nothing of it |
| `editors/vscode/` | the extension for editors | `extension.js` talks to `kaelo lsp`, `kaelo.tmLanguage.json` has the colours, `pack.py` packs it |
| `tools/` | the commands | `cli.py` lists them (the file of a command is only loaded when it runs), `check.py`, `diagnose.py` single-shot verification, counterexample shrinking, and causal slice replay, `safety.py` diagnoses possible error stops (panic, overflow, division by zero, shift, checked cast, bounds) separately from `ensure` proofs, `front.py` from a file to a checked program, `compile.py` LLVM compilation and release contract planning shared by `build`, `run`, and `tests`, `build.py`, `run.py`, `trace.py` records an interpreted call, `tests.py`, `autotest.py` makes up values to try, `contract.py`, `diff.py` for which input two versions differ, `fmt.py` lays files out and replaces a function, `obligations.py` gives each proof obligation a stable identity shared by `check`, `diagnose` and `replace-fn`, `prove.py` is the prover facade over the `proof/` package (`constants.py` shared limits and operator tables, `state.py` immutable State/Obj/Promise and exceptions, `float.py` float interval refinement facts, `integer.py` integer bounds/McCormick facts, `phase.py` explicit restorable walk phases, pointwise/reduction targets and float facts, `engine.py` symbolic execution and loop/trust engine, `contracts.py` Prover promise discovery/orchestration and hints) and proves each `ensure` (its integer arithmetic is in `linear.py`, its IEEE 754 float intervals in `floats.py`, its pointwise and reduction loop summaries in `loops.py`), `refute.py` looks for a call that breaks what could not be proven, `mcp.py` answers an AI, `lsp.py` answers an editor, `wire.py` is what both use to receive and send, `outline.py`, `bindgen.py`, `cert_note.py` writes `.cert.json` notes and lists source files, `cert.py` checks a `.cert.json` note against its source, `decisions.py` compares the check decisions recorded by two builds (kept, removed by proof, hoisted with fallback, removed by configuration, or unmatched), `project.py` reads `kaelo.toml`, `report.py` prints errors, `package.py` packs all this for `pip install .` |

## Inside sema/

People write the short form, and the core knows only one form. While `sema/` works out the types, it turns short forms into core forms, and only then checks who owns what. So a new convenient way to write something opens no new hole.

| Folder | Step | Files |
|---|---|---|
| `names/` | whose name it is, what the library has | `namespace.py`, `library.py`, `prelude.py`; `constants.py` the values of constants |
| | a version of its own for each generic function and type | `instances.py`, `interfaces.py` |
| `forms/` | short forms into core forms | `adapt.py`, `arguments.py`, `loops.py`, `patterns.py`, `closures.py`, `methods.py`, `functions.py`, `derived.py`, `keys.py`, `rewrite.py` |
| | JSON: a function is made for each type (what they share is in `std/json.klo`) | `json.py` |
| `types/` | checks types | `checker.py` puts all parts together; `decls.py`, `stmts.py`, `exprs.py`, `calls.py`, `parallel.py`, `contracts.py`; `fixed.py` only for `[T; N]`, `shared.py` only for `Mutex`, `Channel` and `AtomicI64`, `holes.py` for `???` |
| `owners/` | who holds a value, who borrows it, when it ends | `keeps.py` which parameters are only read; `ownership.py`, `loans.py`, `places.py`, `snapshots.py` which `old(...)` places a contract needs |
| `facts/` | what a function does besides computing | `effects.py` |
| | which functions need no new check after the last `check` | `memory.py` |
| | what is certain about numbers and their order, to leave out needless work | `analysis.py`, `natural.py`, `operations.py` |

`places.py` is the only place that takes `a[i].x.0` apart. Overlapping names, borrows, races between threads and closures all ask it.

`core/types.py` is the only place that knows how a type is written: `Vec[i64]`, `HashMap[String,i64]`. Others ask `args_of`, `is_a` and `list_elem`, and put types together with `made`.

`ownership.py` is the only place that decides who holds a value. It writes two tables into the `TypedFunction`: `given_away` (which use takes the value out of the variable) and `never_runs` (which statements are never reached). `codegen/` and `interp/` only read them, and never guess.

`keeps.py` decides which parameters a function only reads (`Param.mode` is `READ`), after all types are known and before anything is said about owners. No check of types may ask for it: what a call makes on the spot always gets a name there, which serves both.

A struct with a `drop` is a type that has to end, like every type that holds memory, so it needs no rule of its own. `syntax/parser.py` adds a hidden field `LIVE` = `true` at its end; a value that was taken away leaves only zeros behind, so that field becomes `false`, and `glue.py` knows not to call `drop`. `typed.ends` says which types have a `drop`, and `typed.ends_in(type)` which ones run when a value ends; `effects.py` asks it for `uses`. What came last always ends first: variables, fields, items, entries of a table.

`memory.py` only serves `kaelo check`. Each function has a key, made from everything that its check looks at: its own text, the first lines of the functions it names, and all that is not the body of a function. If the key is the same as before, the function comes into the program without its body (`TypedFunction.before`), and `effects.py` and `prove.py` find there what is known about it. It may only ever say "no mistake": as soon as there is something to report, the whole program is checked again. `build`, `run` and `test` do not ask it. If you make the check of one function look at something new of another, add that to the key, and a line to `EDITS` in `tests/test_memory.py`.

While a function is checked, everything lies in two places: `self.tf` is the result, for later layers to read, and `self.now` is only needed meanwhile, and thrown away after each function.

## How values lie in memory

- A type that contains itself (`left: Tree?`) lies in a box: one pointer, and an empty one is `None`. Only `in_box` and `is_pointer` in `core/layout.py` decide this.
- Everything up to 1 MB comes from cells of fixed sizes (`SIZE_OF` in `runtime.c`). Each thread keeps the cells that were given back for the next request, so it does not wait for other threads; if there are too many, they go to another thread or back to the system. What is larger has a range of addresses of its own, and grows where it is. On Linux and macOS only boxes and the heads of texts use these cells. `codegen/heap.py` is the only door.
- `[T; N]` (`Array[T,N]` in the core) lies in the variable itself. `codegen/` holds a value with one inside by its address, not in a register; `lies_in_memory` in `sema/common.py` says which ones. Only a few functions at the beginning of `codegen/base.py` know the difference: `get`, `put`, `part`, `whole`, `at`, `scratch`. Others call them, and need not ask.
- Nobody changes the memory that such an address points to any more. So `let b = a` copies, and passing `a` to a function does not. Whoever wants to change it copies it first.
- `for w in text.split(" ")` makes no list: `w` looks into the text itself.
- `text += f"..."` writes each part to the end of `text`.

## When a program stops

In a `parallel for`, several rounds may stop. The one with the smallest number is reported, as if the rounds ran one after the other; `--interp` really runs them so.

- On the card, `card_stop` puts the order of the launch, the number of the round and the place into one number of 64 bits, and the card keeps the smallest (`NOTED` in `gpu.c`, `PTX_START` in `card.py`). Through OpenCL, the card must have `cl_khr_int64_extended_atomics`; otherwise the processor does the loop. A round with a larger number does not run any more.
- On the processor, a thread that is about to stop waits for the parts before its own (`first_to_stop` in `threads.c`). It does not wait while it holds a `Mutex`, nor when the parts wait for each other through a `Channel`, and never longer than 2 seconds. A loop that does not stop pays nothing for this. A stop because there is no more stack or memory, or while the runtime holds a lock of its own, calls `stop_now`, which waits for nobody.
- One exception: a finished build often asks only at the end of a loop whether a number got too large (`clear.py`), so if two operations did, it may only name the loop. `kaelo run` always names the operation.

Functions of `std/` take a hidden parameter `%caller`: where the user called them. `place_of` in `codegen/base.py` uses that place if the statement that stops stands in the library (`of_library`), so a message always names a line of the user. In `interp/machine.py`, `_invoke` does this.

A library must not end the program that calls it. If it was built with `--bindgen`, each exported function is called through `kaelort_take` (`runtime.c`): it remembers where it was (`Take` in `threads.c`), and a stop jumps back there with its words, once somebody has called `KaeloTakeStops(1)`. In a `parallel`, each part has such a place of its own, and the thread that started the job stops again with the words of the first part, after all parts have left. `can_take` is the only place that says when this is possible. `card_back` in `gpu.c` forgets what lies on the card for functions that are over.

Functions of the runtime are called `kaelort_...`, and those of a program `kaelo_...`, so a program may call its functions as it likes.

## Threads

`threads.c` has a list of the `parallel`s that are open. A free thread helps with the oldest one, and the thread that opened one works on it too, so nested ones never get stuck, however deep.

- If a `parallel for` adds to a variable from outside, `sema/types/parallel.py` (`_in_runs`) rewrites it as a loop over runs: each run has a sum of its own, and `gathered_sum` in `std/numbers.klo` puts them together in a fixed order. Later layers, and the card, only see a loop in which each round writes to its own item.
- If the body of a `parallel` holds a `Channel`, its parts may wait for each other. `sema/types/parallel.py` writes that into `together`, and each part is promised a real thread.
- `crew` counts how many threads are in a `parallel`, and how many of them wait. If both numbers are the same, nobody is left to wake anybody: the program stops and names the line that waits. Whoever wakes a thread takes it off the count, not the one that is woken.
- A `Mutex` does not touch `crew` when it is locked or opened, and so it is fast. Only a thread that has waited for 0.1 seconds writes its name into `long_waiters`, and asks now and then (`mutex_look`) whether the one who holds the lock waits for it, and whether anybody can still run.
- With `--interp`, one branch runs at a time (`interp/crew.py`). One that holds a lock and wants a second one lets the others go first, so two branches that lock in opposite orders always meet there. It stops only if nobody can run any more.

## The order of reading

Left before right. If a temporary value needs a name, `_name_temporary` and `_named` put it in front of the whole statement, so what stands to its left could be read too late. Numbers are copied first (`_read_late`). What has memory of its own is never copied silently: `_out_of_turn` in `sema/owners/ownership.py` treats it as in use, and a statement that changes it is refused. These two places are all there is; a new short form only has to use `_named`. `tests/test_order.py` writes random programs to check it.

## Plain numbers and types that are not known yet

`var n = 0` is an `int` right there, and no later line changes that. Only a type with a `?` in it (`[]`, `{}`, `None`) learns from later lines, through `_learn` in `sema/forms/adapt.py`.

After that, the function is not checked from the start again. `self.told` keeps what was learned about each variable, and `_learn` raises `_Again`. `check_block` goes back to the last statement that began before anybody read the variable, and continues from there; `_settle` restores three things as they were then: the names in sight (`_Scopes.back_to`), the errors so far, and `unsure`. An error while a type still has its `?` is only provisional: the whole block has to be seen, because a later line may tell the type.

`_typed` remembers the result of each expression, as long as its names still mean the same variables (`_means_others`). For the time not to double with each layer, a short form may ask each of its parts only once, or ask again with the type that is known. A chain such as `v.map(f).filter(g).sum()` becomes one loop (`_pipeline`), and the lists in between are never checked by themselves.

A short form must not copy one of its parts to two places: a function in it would be called twice, and nested ones would double with each layer. Where `a[f()].b` is needed twice, it goes through `_fixed` in `sema/forms/rewrite.py`, which works out the index once. What stands to the right of `??` goes through `_otherwise` in `patterns.py`, because it only runs if it is needed. A key of `sorted_by_key` that has to be computed is computed first, into a list (`order_of` in `std/lists.klo`).

## How deep things may be nested

Every step after the parser calls itself along the tree, so only the parser keeps the limits: `deeper` for things inside each other (100 layers), and `not_too_tall` for things in a row, such as `a + b + c` or `else if` (500). New syntax that may contain itself reads its inside through `deeper`.

## The `.h` files of C

`c_header.py` does not read C itself: clang does, and prints its tree. `Header.table` is everything that the file declares, kept in `.kaelo-cache/` until a file that it uses changes. `Declarations` turns only the names that the program really writes (`names` of each `import`, noted by the parser) into a `Program` like that of a `.klo` file. So from `sema/` on nobody has to know about C, and a file with 20,000 names does not slow down a program that uses three.

- Clang works out sizes, the places of fields and the values of `#define` in a second run (`probe`). Nothing is guessed.
- A field that has no form in Kaelo (a union, a bit field) becomes a hidden field `__0`, `__1`..., so that the struct keeps its shape.
- What only C can call (an `inline` function, a variable, a macro that has a value while the program runs) goes through a small C file that `shims` in `codegen/c_abi.py` writes.
- Arguments are made to fit C in one place: `_pointer_for_c` in `sema/types/calls.py`.

## Rules for changes

1. Correct a mistake where it is made, not where it shows. If you have to add the same `if` in two places, an idea that both share is missing.
2. An earlier layer never calls a later one. The core knows no extension by name, except `@gpu`: `codegen/` itself writes the code for the card (`card.py`, `opencl.py`, `stay.py`). Extensions only come from `extensions/`: each folder with a `plugin.py` can declare attributes, `kaelo build` options, and AST/sema/IR/cert hooks without changing the core; a project brings no Python code of its own, so opening or checking the project of a stranger runs nothing of it. `tests/test_architecture.py` checks all this.
3. The interpreter and a build give the same result. Each case in `tests/cases/` runs in both, and in the debug build.
4. One meaning for each error code. A message speaks in the words and the syntax of the user, and says how to write it right if it can.
5. The options of a build live in frozen `CodegenResult` (`core/codegen_result.py`) for codegen outputs, and `BuildConfig` (`core/config.py`), constructed in one place in `tools/compile.py` and passed separately from `TypedProgram`.
6. Code in the guides has to run: `tests/test_guides.py`.
7. Some rules hold however a program runs. Do not write them again somewhere else:
   - The left side is worked out before the right: a place to write to (`a[f()]`) is held by `_fixed`, and then comes the value.
   - `max` and `min` of numbers with a fraction: of two equal ones the first is taken, and a number always beats `nan`. In a sorted list, `nan` comes after all numbers.
   - Whatever may contain itself (types, patterns, expressions, blocks) is read through `deeper` in `syntax/base.py`.
   - `kaelo check` only tries functions that touch nothing outside: looking at the project of a stranger runs nothing of it.

## To add...

| What | Where |
|---|---|
| a function for lists, text, tables or sets | write it in the file of that subject in `std/`: `pub fn list_...`, `pub fn text_...`, `pub fn map_...`, `pub fn set_...`. If it takes a small function, add a line to `_list_method` in `sema/forms/methods.py` |
| a function that is called by name, such as `fs.join(...)` | write it in `std/`, and add its name to the table `PRELUDE` in `sema/forms/functions.py` and to `PARTS` in `syntax/parser.py` |
| a struct that every file knows, such as `Date` | write it in `std/`, and add its name to `STD_TYPES` in `sema/names/namespace.py` |
| a name that people know from another language | the table in `syntax/hints.py` |
| an operation on numbers | the table `NUMBER_METHODS` in `sema/common.py`, then `codegen/numbers.py` and `interp/library.py` |
| a function that needs the operating system | `runtime/system.c` (if it fails, it returns a number, and `why_not` in `std/files.klo` has the words), the table in `sema/names/library.py`, `interp/system.py`, the name in `syntax/parser.py`; `codegen/library.py` needs no change if it follows that pattern |
| a shorter way to write something | `syntax/` to read it, and one file of `sema/forms/` to turn it into the core form; `codegen/` need not know |
| a type | how it is written in `core/types.py`, its size in `core/layout.py`, its syntax in `syntax/types.py`, its name in `sema/names/namespace.py`; what can be done with it in a file of its own in `sema/`, such as `fixed.py`; `interp/machine.py`, `codegen/containers.py`; then `tools/prove.py`, `autotest.py`, `bindgen.py` |
| something more that `check` says | `examined` and `remarks` in `tools/check.py`: the command, an AI and an editor all get it from there |
| a command or an option | `tools/cli.py`; if an AI needs it too, the table `TOOLS` in `tools/mcp.py` |
| a drop-in extension | create a folder under `extensions/` with a `plugin.py` exporting `EXTENSION` (see [Writing an extension](#writing-an-extension)) |

## Writing an extension

Drop a folder containing a `plugin.py` into `extensions/` and export a `KaeloExtension` named `EXTENSION`. `extensions/registry.py` discovers it automatically; remove the folder and the compiler behaves as if it were never there.

An extension may only import from `core/`, `syntax/`, `sema/`, `codegen/` (lazily inside hooks so `kaelo check` never loads LLVM), and `extensions/`. Never import `tools/` or `interp/`.

```python
from extensions.registry import ExtensionContext, KaeloExtension

def add_args(p):
    p.add_argument("--my-opt", metavar="TEXT", help="pass an option to the extension")

def prepare(ns, profile, project):
    # Return optional enable/disable lists and CLI values forwarded into ctx.cli_args.
    return {"options": {"my_opt": ns.my_opt}}

def on_ir(ir: str, ctx: ExtensionContext):
    opt = ctx.cli_args.get("my_opt") or ctx.ext_config("my_ext").get("opt")
    if not opt:
        return ir
    ctx.metadata.setdefault("build_info", {})["my_ext"] = {"opt": opt}
    return ir + f"\n; my_opt={opt}\n"

def report(ctx: ExtensionContext, made: dict) -> list[str]:
    info = made.get("my_ext")
    return [f"my_ext: {info['opt']}"] if info else []

def cert_how(ns, ctx: ExtensionContext, made: dict) -> dict:
    # Normalize non-deterministic options (e.g. a random seed) recorded in .cert.json.
    return {"my_opt": made["my_ext"]["opt"]} if ns.my_opt and "my_ext" in made else {}

EXTENSION = KaeloExtension(
    name="my_ext",
    attributes=("my_attr",),          # registers @my_attr on functions, methods, and structs
    priority=60,                      # lower runs earlier (test=10, gpu=30)
    default_modes=("release",),       # subset of: "check", "debug", "release", "test"
    on_ast=None,                      # (Program, ctx) -> Program | None
    on_sema=None,                     # (TypedProgram, ctx) -> TypedProgram | None
    on_ir=on_ir,                      # (ir: str, ctx) -> str | None
    add_build_args=add_args,          # adds options to `kaelo build`
    cert_options=("my_opt",),         # argparse dests recorded by `kaelo build --cert`
    prepare_build=prepare,            # runs before checking; validates/normalizes CLI flags
    report_build=report,              # extra lines printed after `wrote <out>`
    cert_how=cert_how,                # overrides recorded flag values in .cert.json
)
```

Useful conventions on `ExtensionContext`:
- **Errors**: append `Diagnostic(...)` to `ctx.diagnostics` and return `None` to stop the build cleanly.
- **Project config**: `ctx.ext_config(name)` reads `[extensions.<name>]` from `kaelo.toml` (`enabled` and `on = ["release", ...]` are handled by `registry.py`).
- **JSON output**: keys added to `ctx.metadata["build_info"]` are merged into `kaelo build --json`.
- **Bindings**: an `on_ir` hook that renames exported C symbols or wraps them in a session can set `ctx.metadata["abi_session"]` (see `tools/bindgen.py`).
- **Release test parity**: during `kaelo test --parity`, `ctx.cli_args["test_parity"]` is `True` so an extension knows not to hide internal test symbols.

## Enforced contracts

- **Sema result is read-only input.** `TypedProgram` has no codegen-output, build-option, or contract-plan fields; `core/codegen_result.py::CodegenResult` owns every mutable output (`glue`, `literals`, `constant_lists`, `symbol_uses`, `outlined`, `debug_info`, `card`, `runtime_object`), and every emitter receives it explicitly. At the end of sema, `TypedProgram.seal()` seals both dataclasses and replaces every metadata dict/set with read-only mappings/frozensets, so later layers cannot mutate checked data or stash caches on it.
- **Build options and contract decisions are frozen data.** `core/config.py::BuildConfig` and `ContractPlan` are frozen dataclasses passed as values, never flat fields or mutable state on `TypedProgram`/`TypedFunction`; release contract choices are computed per build by `tools/compile.py::plan_contracts` and consumed by codegen/stay analysis. The plan also carries per-require reason codes/evidence so codegen records what it did without re-running the prover.
- **Check decisions are recorded per build and compared conservatively.** `core/config.py::ContractPlan` also records `ensure_reasons` per postcondition (reason + proven/fast/keep evidence) consumed by `codegen/base.py`; `core/decisions.py` defines stable require/bounds identities (structural AST slots + text hashes), the per-build `DecisionLog`, and `compare_reports`; codegen records at the actual emission site (`codegen/base.py` for entry requires and `codegen/expressions.py::lower_index_ptr` for `Index` bounds checks, including debug profile, sema proof evidence, loop precheck fast path with fallback, and unproven kept). Reports are exposed as `made["check_decisions"]`, stored in `.cert.json` as `check_decisions`, and compared by `kaelo decisions`; unmatched identities are reported, never guessed as lost/gained, and an uncertain fast-path decision stays `conditional_fast_path` rather than `removed`. `sema/common.py::TypedFunction.bounds_evidence` records why sema marked an index (loop range, index expression, sequence and length relation), invalidated with `bounds_proven`; `mir/ir.py::MirFunction.check_evidence` holds a per-function evidence table, and `__getitem`/`__setitem` instructions carry only a `check_site` metadata link verified against that table. Evidence itself is untrusted input: `mir/bounds_proof.py::validate_evidence` requires a complete certificate and independently re-derives it from the MIR CFG (counter starts 0 and advances by +1, dominating `<` loop guard against a stable sequence length or a dominating equality branch for stable sequences, index expression bounded by the counter, no length-changing operations/calls for Vec). Lowering calls `filter_proven_evidence` to downgrade any sema claim the independent checker cannot certify; the pilot only omits a check when `certified_site` succeeds, never from a bare `proven_sema` flag. CFG facts and per-site certificate results are cached by unchanged `(locals, blocks, entry, params)` shape and shared by lowering, verifier and pilot; `validate_evidence` builds CFG analysis lazily only for a `proven_sema` certificate (unproven/empty evidence pays no analysis), changing the CFG builds a new analysis while changing only evidence metadata reuses it; `mir/bounds_proof.py` dispatches versioned certificate rules (`CERTIFICATE_RULES`). Each decision record keeps three separate axes: `sema_proof` (`proven`/`unproven`/`not_evaluated`), `mir_certificate` (`certified`/`not_certified`/`not_applicable`), `proof` (effective justification: `proven`, `sema_only`, `unproven`, `not_evaluated`) and `outcome`/`reason` (codegen decision). `compare_reports` compares proof state and evidence signature before declaring a check unchanged: policy-only changes between debug/release/`--keep-contracts` are `configuration_changed`, a proof that stops holding is `proof_lost` even in Debug→Debug where both checks stay kept, and MIR certification changes are reported as `mir_certification_lost`/`mir_certification_gained` only when both builds ran the MIR backend; switching AST fallback (`mir_certificate=not_applicable`) <-> MIR codegen is `backend_changed`, with `causes` separating backend/evidence/policy and never promoting an uncertified sema claim to `proven`.
- **Attributes have one authority.** Extensions register names, validators, and semantic flags into `AttributePolicy`; sema validates through that policy and never hardcodes `@test` or `@gpu`.
- **Builtin operations have one dispatch contract.** `core/ops.py::BUILTIN_OPS` lists every kind emitted by sema (`assert_builtin_kinds`). `interp/builtins.py::INTERP_BUILTIN_OPS` and `codegen/builtins.py::CODEGEN_BUILTIN_OPS` must match that set exactly (import-time guard, `KeyError` never a silent fallback); `INTERP_OPS`/`CODEGEN_OPS` remain the narrower 33-entry stdlib table derived from `APIS`.
- **Proof phases are explicit and restorable.** `tools/proof/phase.py::WalkPhase`/`FloatFacts` plus `phase_scope(...)` replace hidden walker attributes; pointwise targets are typed (`Pointwise1D/Strided/2D`), reduction targets are `ReductionTarget`, and phase fields restore on every exit.
- **MIR is a verified parallel path, not a third truth yet.** `mir/ir.py` defines immutable typed locals and basic blocks, including the generic `Builtin` instruction, `TrapText` dynamic stop, and `FnRef`/`Invoke` function pointers; `mir/lower.py` lowers scalars, text, structs, enums (including Option/Result), tuples, constructors, field/tuple index reads and mutation, enum matches (nested patterns are rewritten by sema), `??`/`?`, vectors, arrays, slices, maps, sets, user methods (receiver read/inout and place copy-in/out), closures (including `sort_by` callbacks lifted to synthetic MIR functions with boxed mutable captures), function pointers, `print`/formatting, constant slices/lists/arrays, local ownership moves and drops (including user struct `drop` methods and recursive container element drops), the Stage-1 scalar core (contracts with deep `old`/`result` snapshots, range and slice quantifiers, inout parameters, `defer`/`unsafe`, `panic`/`assert` messages, numeric methods, scalar match, loops), `parallel for` and `parallel scope` (executed sequentially by the reference interpreter because sema proves data-race freedom; thread counts are checked), `Mutex`/`lock` (write-back runs on normal and early exits, re-locking a held `Mutex` traps like the AST interpreter, `into_inner`), `AtomicI64`/`AtomicBool` operations, and `@gpu` functions with CPU semantics; it refuses everything else (interfaces, `Channel`, `Arena`, FFI `RawPtr`/`CPtr` and extern C calls, host clock/fs/random/secret libraries) via `MirUnsupported`; `mir/aggregates.py` holds the aggregate/container/shared-cell type table, runtime value shape and recursive drop analysis; `mir/collections.py` holds the mutable collection/text/shared wrappers and copy/clone/value-copy/hash-key rules; `mir/builtins.py` owns reference semantics for every `Builtin` kind listed in `SUPPORTED_KINDS` (including the native-comparison-count `introsort` for `sort_by` callbacks); `mir/verify.py` checks block/terminator/local/type/call/inout/`Intrinsic`/`Builtin`/`FnRef`/`Invoke`/aggregate/ownership invariants, validates every `Builtin` arity and operand/result signature through `mir/builtins.py::validate_builtin`, and enforces single assignment and definite assignment (including moves/drops, owned arguments consumed by calls, owned fields/items moved into aggregates, and moved builtin args) for locals; `mir/scalars.py` is the single reference for scalar arithmetic, casts, numeric methods and argument coercion shared by lowering helpers and `mir/interpret.py`; constants and literals round `f32` through `core/layout.py::round_float`, and implicit integer-to-float literals are accepted only when exactly representable; the CFG interpreter is differential-tested against the AST interpreter (`tests/test_mir.py`) and native debug/release builds (`tests/test_mir_parity.py`). Production prover/codegen still read the typed AST: MIR remains a verified parallel target with a reference interpreter, not the compiler's only source of truth, because production codegen/proving cover native parallel threads, channels, GPU kernels, FFI and host libraries that the MIR reference interpreter intentionally does not execute.
- **Cache has one policy.** `core/cache_policy.py` owns `.kaelo-cache/` paths, PID leases, atomic writes, and sweeps.
- **MIR -> LLVM is the default for eligible functions and falls back explicitly.** `codegen/mir_pilot.py` lowers eligible user functions (plain functions, methods and user generic monomorphizations; never `main`, synthetic `__*`, library/attributes/parallel) from verified MIR to LLVM with the same ABI, trap reasons/positions and per-build bounds decisions. Covered values are integer/bool scalars, function pointers, integer slices (read/mutable/inout), read-only scalar `Vec[T]` parameters, non-owned structs/tuples/fixed arrays/enums, scalar contracts (`require`/`ensure`/`old`), scalar/fn-pointer/method/slice internal calls, `inout` parameters, slice views/`fill`/`swap`/`copy_from_slice`, array iteration/`first`/`last`/`sort` via shared runtime helpers, and debug `!dbg` metadata (lexical-block scopes, `DILocalVariable`/`llvm.dbg.declare`, composite DITypes). `CodegenResult.pilot` / `made["mir_pilot"]` records `"mir"` or an explicit fallback reason for every function: owned locals and `Vec` mutation/ownership (`push`/`drop`/`clone`), non-scalar element types, text/`String`, floats, checked casts, attributes, library/generic library functions, `main`/synthetic functions, parallel/GPU code, closure captures, clear-plan loop hoists and any other AST node or MIR instruction outside the emitter. Because fallback functions may contain any construct, every AST codegen path remains reachable (Phase 10 audit via `bench/pilot_audit.py`), so AST codegen is kept; `mir_pilot=False` remains only as the test oracle override (never exposed on the command line). `mir/__init__.py` exports lazily so `mir.ir` stays light; codegen may import `mir/ir`/`mir.lower` (architecture test allowed), while `kaelo check` still imports neither codegen nor MIR. The gate is total: after it accepts a function there is no partial-emission fallback. The AST interpreter is still used by run/trace/autotest and as an oracle.
- **Layers are one-way.** `core <- syntax <- sema <- {interp, codegen} <- extensions/tools`, with the explicit codegen -> mir data-structure/pilot allowance and a lazy tools/prover -> `mir.facts`/lowering read for contract obligation facts (never loaded by `kaelo check`'s top-level imports); top-level imports form a DAG and no lower layer imports a higher one (`test_architecture.py`).

## Tests

- `tests/cases/*.txt`: small programs with a known result, or with a mistake that must be refused.
- `tests/samples/*.klo`, `tests/programs/*.klo`: longer functions and programs.
- `tests/test_tools.py`: the commands, libraries of C, other systems, the graphics card, and extensions.
- `tests/test_prove.py`: what can be proven, that nothing wrong is ever called proven, and that a call reported as wrong really goes wrong.
- `tests/test_order.py`, `tests/test_same_everywhere.py`: random programs do the same however they run.
- `tests/test_architecture.py`: who may import whom.
- `tests/test_prover_math.py`: independent mathematical oracles for prover arithmetic (IEEE float intervals, linear/DBM/MIR/Farkas, nested-OR/CDCL and negation) checked against brute-force integer models and exact-rational IEEE rounding.
- `tests/local.py`: focused local test runner by touched area (`python -B tests/local.py --changed`, area names, `--list`); full `run_tests.py` stays the merge gate.
- `tests/test_mir.py`: MIR verifier invariants and AST <-> MIR differential execution (integers, floats, bools, structs/enums/tuples, text and text methods, vectors/arrays/slices/maps/sets, Option/Result, closures and function pointers, user methods, print/format output, ownership moves/drops including container drops, scalar/collection contracts with deep old() snapshots, inout parameters and places, defer/unsafe, range/slice quantifiers, numeric methods, match, labelled/inclusive loops, `parallel for`/`parallel scope`, `Mutex`/`lock`, atomics, `@gpu` CPU semantics, control flow, calls, traps) plus explicit `MirUnsupported` rejection cases (channels, arenas, FFI).
- `tests/test_mir_pilot.py`: opt-in MIR -> LLVM pilot equivalence with AST codegen (values, slice memory writes, trap kind/message/location in debug and release), fallback reasons, and bounds decision recording.
- `tests/test_decisions.py`: per-build require/bounds decision reporting, evidence links and conservative comparison.
- `tests/test_mir_parity.py`: three-way AST interpreter -> MIR interpreter -> native debug/release semantic conformance harness (including aggregates, Option/Result, text and collections, closures/function pointers, ownership drops, scalar contracts, inout, defer, numeric methods, match/loops, parallel loops/scopes, Mutex/lock, atomics, slice quantifiers, inout places and old() snapshots) and verifier instruction/type/aggregate/inout/builtin/function-pointer/single-assignment matrix.
- `tests/test_mcp.py`, `tests/test_lsp.py`: what an AI and an editor ask, and what they hear.
- `tests/test_guides.py`: every piece of code in the guides.
- `tests/test_broken_text.py`: a program broken at random gives an error, and never breaks the compiler.
