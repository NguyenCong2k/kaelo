# MIR instruction semantics and verification

This page states the contract of the MIR instruction groups that are used most by the lowering,
the verifier and the reference interpreter.  It separates what `mir/verify.py` proves
structurally from what the reference interpreter performs at run time and from what remains an
assumption about the typed AST, lowering or native backend.  It is not a new IR or a preservation
mode; the executable rules live in the owning modules:

- `mir/verify.py` — structural, type, definite-assignment and ownership-shape checks;
- `core/ops.py` and `mir/builtins.py` — builtin roles, required moved arguments and signatures;
- `mir/bounds_proof.py` — independent checkers for per-site evidence certificates;
- `mir/scalars.py` — shared integer/float operator and cast rules;
- `mir/interpret.py` — reference run-time semantics (including traps);
- `tests/test_mir_semantics.py`, `tests/test_mir.py`, `tests/test_mir_parity.py` — boundary
  cases, deliberate corruption cases and AST/MIR/native comparisons.

## Move

| Aspect | Contract |
|---|---|
| Verifier | `dest` and `source` exist, have the same supported type, are different locals, and `source` is initialized on every path (definite-assignment analysis). Immutable locals are written at most once; owned locals declare an owned type. |
| Effect | `value = env.pop(source); env[dest] = value`. The source is empty afterwards; the destination's previous value is replaced without running a destructor. `Move` consumes an owned value when the source/destination type is owned. |
| Stops | A verified program cannot move an uninitialized source; the interpreter raises `MirTrap` if malformed MIR does. `Drop` of the emptied source is a no-op. |
| Tested | scalar and owned moves, self-move rejected, move-then-drop no-op, read after move rejected, loop/join ownership transfer. |
| Assumed | When `Move` overwrites an already occupied destination, lowering must already have extracted the destination's owned parts into the moved value (place-update pattern) or have dropped it. The verifier does not prove that the old destination value is consumed. |

## Copy, Alias and extractors

| Aspect | Contract |
|---|---|
| Verifier | `Copy` source/destination types match. For owned types, `Copy` may not have both source and destination owned (no double ownership). `Alias` destination is not owned. `GetField`, `GetTuple` and `GetVariantField` check struct/tuple/enum member indices and types; an extractor with `alias=True` must have an unowned destination. |
| Effect | `Copy` copies scalar values, tuples, arrays, structs and enums according to `mir/collections.py::copy_value`; mutable handles (`Vec`, `Map`, `Set`, `String` views) keep the same handle and are borrows. `Alias` shares the source's storage without copying. Extractors read a part; the source is not consumed; `alias=True` shares the part's storage instead of copying it. |
| Stops | Malformed types, indices, variants and alias ownership are rejected by the verifier; interpreter checks value shape/variant for hand-built MIR. |
| Tested | owned copy rejected, borrowed copy allowed, alias destination ownership rejected, field/tuple alias ownership rejected. |
| Assumed | Borrowed handles and aliases remain live only while the owner storage is unchanged; the verifier does not perform alias liveness through arbitrary block joins. Lowering keeps alias temporaries short-lived. Copying an unowned owned-typed view into an owned destination (`__take` place update) is assumed to move a value that was vacated by the place update. |

## Drop, Forget and ReleaseVariant

| Aspect | Contract |
|---|---|
| Verifier | `Drop` and `Forget` require an owned local whose type is owned. `ReleaseVariant` requires an owned enum local, a valid variant index and distinct payload indices in `keep`. All three kill the local in definite-assignment analysis, so later reads are rejected. |
| Effect | `Drop` destroys the value if present and clears the local: the type's `drop` runs first, then fields/elements in reverse order. Dropping an already empty/moved local is a no-op. `Forget` clears the local without running destructors (its parts were handled individually). `ReleaseVariant` consumes an enum and destroys every active-variant payload not listed in `keep`, in reverse index order. |
| Stops | Destructor bodies may trap (`panic` propagates); the interpreter traps if `ReleaseVariant` sees a different runtime variant than its static variant index. |
| Tested | destructor called on scope exit, read after drop rejected, drop of scalar/unowned rejected, moved-then-dropped no-op. |
| Assumed | `ReleaseVariant` matches the dynamic variant whenever it is not syntactically known (the interpreter checks and traps otherwise). Destructor side effects and termination are verified separately as ordinary functions. |

## Call and Invoke

| Aspect | Contract |
|---|---|
| Verifier | `Call` requires a known callee, exact arity, argument types equal to parameter types, and matching return type/void destination. Effective parameter modes are `mir/ir.py::param_modes_of`: explicit `param_modes`, or mutable parameters as `inout` for hand-built MIR. By-value owned parameters require owned arguments and consume them (the same local cannot be given away twice). Every `inout` parameter needs one copy-out pair whose target has the callee parameter type, is mutable, and is distinct per argument and per target. An owned return value needs an owned destination. `Invoke` checks the function-pointer signature, argument types, owned argument consumption and owned return destination; `FnRef` checks that the target function signature matches the pointer type. |
| Effect | Arguments are evaluated before the call. Owned by-value arguments are popped from the caller environment; read and inout arguments stay alive. The callee runs with its parameter modes, then each `inout` final value is written to its target; `Invoke` consumes every owned argument. A non-void result is stored in `dest`. |
| Stops | Contract traps, callee traps, missing/uninitialized arguments and malformed callee results propagate as `MirTrap`; the verifier rejects malformed calls before execution. |
| Tested | integer and inout calls at boundary values, inout copy-out order, owned argument consumption and read-does-not-consume, owned return destination, duplicate inout target/argument, missing/extra inout, wrong arity/type/return, implicit-mode consumption, function-pointer invocation. |
| Assumed | The callee itself is verified as a separate `MirFunction`. Lowering determines source evaluation order and places inout write-back temporaries. Aliasing through unrelated mutable locals is prevented by sema/lowering; the verifier checks duplicate inout locals and targets but does not track every transitive alias. |

## Array and sequence access (`__getitem`, `__setitem`)

| Aspect | Contract |
|---|---|
| Verifier | `validate_builtin` checks receiver/index/value types, result type, `moved` roles and arity. Sequence `__getitem`/`__setitem` instructions must carry exactly one provenance marker: `check_site=<int>` naming an entry in `check_evidence`, or `internal=True` for lowering-generated indexing. Both together, neither, non-bool `internal`/`alias`, duplicate metadata keys and a `check_site` missing from evidence are rejected. The evidence table is validated by `mir/bounds_proof.py`; a `proven_sema` claim is accepted only when the independent CFG certificate checker re-derives it. Map writes lower to `lib_insert` and need no bounds evidence; map reads use the map rule. |
| Effect | Indexing is zero-based. `__getitem` reads the element (text byte index returns an integer; map lookup traps if the key is absent); `__setitem` writes the element/slice view and returns the updated sequence or `None` for a slice view. Replacing an owned element relies on the lowered old-element drop and moved new value. |
| Stops | Runtime bounds check: out-of-range index or missing map key raises `MirTrap`; the MIR interpreter and the pilot always keep the runtime guard for `internal` indexes, and the pilot removes it only for an independently checked `check_site` evidence certificate. `const_slice_guard`/`vec_literal_guard` certificates are re-checked from the CFG; forged or stale evidence fails verification. |
| Tested | first/last/in-bounds/out-of-bounds reads, negative index, empty sequence, sequence writes, map write/read, missing/both/wrong-type provenance, forged evidence (in `test_decisions.py`/`test_mir.py`), internal metadata. |
| Assumed | Lowering emits the old-element drop before an owned `__setitem` and keeps slice views inside their backing storage lifetime. Map key hashing/equality follows the shared runtime rules. External code cannot mutate a borrowed view concurrently without the sema ownership rules. |

## Integer arithmetic, comparisons, casts and numeric methods

| Aspect | Contract |
|---|---|
| Verifier | `Binary` operands/destination and operator must belong to the same numeric family (`mir/scalars.py::INT_BINARY_OPS`/`FLOAT_BINARY_OPS`); `Unary` and `Compare` check operator/type rules; `Cast` requires numeric endpoints and restricts `checked` to integer-to-integer; `Const` values fit the exact type; `Intrinsic` validates the numeric method's argument types, arity and result type through `method_result`. |
| Effect | Checked `+ - *` trap on overflow for the exact integer width. `+% -% *%` wrap modulo the width; bitwise `& | ^ ~` wrap. `/` and `%` truncate toward zero, trap on zero and on signed minimum divided by `-1`. Shifts require a non-negative amount below the bit width; `<<` wraps to the width, `>>` is arithmetic for signed and logical for unsigned. Unary `-` is a checked subtraction from zero; `not` requires bool. Explicit `as` conversions wrap to the target integer width and float casts trap on non-finite/out-of-range values; `checked=True` conversions trap when wrapping changes the value. Numeric methods (`abs`, `min`, `max`, bit counts, float functions) follow `mir/scalars.py::number_method`. |
| Stops | Overflow, division/remainder by zero, signed `min / -1`, bad shift amount, checked-cast failure and invalid float-to-integer conversion raise `MirTrap`; trap cases must agree with the AST interpreter and both native builds in the conformance table. |
| Tested | width boundaries (`min`, `max`, `max+1`, wrapping forms, `min / -1`, shift widths/negative), casts, forged `const_arith_safe` certificate rejected, malformed operator/type/constant rejected, AST/MIR/native parity. |
| Assumed | Native LLVM lowering is expected to implement the same rules; the project tests it by differential/conformance cases rather than a machine-checked proof. Runtime trap exit codes are part of the runtime contract, not checked by the MIR verifier. |

## What is verified versus assumed

Verified on every `verify_program`:

1. block/local structure, types, operator families, call/return signatures and aggregate shapes;
2. definite assignment and consumption (`Move`, `Drop`, `Forget`, `ReleaseVariant`, moved/owned call args, owned builtin roles);
3. ownership-shape rules listed above (owned copy/alias/extractor destinations, owned return destinations, inout target/argument distinctness, mutating builtin receivers are mutable/temp/slice views, index metadata provenance);
4. independent re-derivation of every `proven_sema` evidence claim (`loop_range_bounds`, `const_arith_safe`, `fnref_nonnull`, `const_slice_guard`, `vec_literal_guard`).

Verified by the reference interpreter and tests:

- concrete evaluation order, cleared/moved locals, destructor order, inout copy-out, runtime traps and bounds checks;
- AST-versus-MIR result/trap equality on the boundary corpus and three-way parity with native debug/release builds.

Assumed, not proved by the MIR verifier:

- the typed AST and lowering produce MIR that respects the source-level ownership/liveness rules not represented locally in instruction shapes (alias liveness, old owner consumption in `Move`/place updates, old-element drop before owned `__setitem`, dynamic `ReleaseVariant` variant match);
- external/FFI/GPU/library behavior and memory layout for C calls;
- LLVM/native backend refinement from these MIR semantics.
