# What Kaelo does not do

Read this before you rely on it. What is not here, and does not work, is a bug: please report it.

## Where it runs

- It is made for Windows 11 on x86-64, and for graphics cards of NVIDIA. Only that is tested.
- The way through OpenCL (`KAELO_GPU=opencl`) was only tried on cards of NVIDIA. The `.wgsl` files for WebGPU do not check numbers or indexes.

## What `kaelo check` does not prove

- That a function ends. `proven` means: whenever it ends, the promise holds. A loop without end, or a stop because of a mistake, is not excluded.
- Nonlinear float identities, exact equality of parallel float sums (bounded finite sums prove an explicit Higham error bound `|par - seq| <= eps`, while unbounded or exact-equality claims remain `not proven`), or what a text says. The answer is then `not proven`, and `kaelo test` tries it with many values.
- `not proven` is not a proof that something is wrong, and `kaelo test` finding nothing is not a proof that it is right.
- The compiler that proves, and the one that builds, are programs too. Tests compare them with the interpreter on thousands of random programs, but nobody has proven them.

A default release can still run with an unmet internal precondition. Use `--keep-contracts` to retain unproven preconditions and postconditions. `--keep-ensure` covers postconditions only. A bounded check cannot follow every path or run through external I/O.

## When a Kaelo function stops inside Python or C#

- The caller gets an exception, but what the function was holding is not given back: `defer` and `drop` do not run, so memory and open files may stay until the process ends.
- A list that the function was changing may be half changed.
- The whole process still ends if there is no more memory or stack, if threads wait for each other for ever, or if other threads may be waiting for the one that made the mistake.

## Threads

- If several rounds of a `parallel for` make a mistake, the one with the smallest number is reported. To find it, the program waits for the earlier rounds, but 2 seconds at most. If one takes longer, another mistake of the same loop may be reported.
- The compiler refuses two threads that write to the same place. It does not refuse threads that wait for each other; the program sees that when all of them wait, and stops.

## Numbers

- `sin`, `cos`, `exp`, `ln` and `pow` may differ in the last digit between the graphics card and the processor.
- In a fast loop, a finished program may ask only once, after the loop, whether all numbers fit. It then says `a number in this loop does not fit in its type`, without naming the operation.
- `--fast` leaves that question out: `+ - *` then wrap around.

## Rights

- Kaelo builds and runs programs with the rights of whoever starts it, and nothing keeps such a program away from the files of that user. This includes `kaelo run`, `kaelo test` and `kaelo mcp`: an AI that is connected to `kaelo mcp` can run what it writes. Give it an account or a virtual machine of its own if you do not trust it with your files.
- `uses` and `--cert` show what a program touches. They inform; nothing holds a running program to them.

## The cache

- Kaelo trusts what lies in `.kaelo-cache/` (or in the user's cache folder when installed): trees, checked functions, the start-up file and the Python files of `kaelo.importer` are loaded from there without asking who wrote them. Whoever can write to that folder can run code with your rights, so do not share a cache folder with people you do not trust. Deleting the folder at any time is safe. Files nobody used for 7 days go away by themselves; temp folders left behind by a stopped command go after an hour.

## Not there

- Networking, time zones, and packages that others have published.
- A step-by-step debugger of its own. A `--debug` build carries what the debugger of Visual Studio needs.

Kaelo is young, and nobody has used it in a large product yet. The language may still change, and when it does, there is one way to write a thing, not an old one and a new one.
