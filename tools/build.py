"""kaelo build: a checked program becomes LLVM text, an object, a library or a program."""
from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from codegen import generate
from codegen.c_abi import shims
from core.diagnostics import Diagnostic, ErrorCode
from core.layout import TRIPLES
from core.tree import Var, walk
from core.clang import cache_dir, clang, digest, ensure_llvm_path, keep, run_clang
from runtime.cache import can_lto, linker_flags
from sema.names.prelude import of_library
from sema.types.holes import holes_of
from tools import tests
from tools.bindgen import abi_metadata_ir, generate_bindings
from tools.front import Checked, Front
from tools.project import link_args
from tools.prove import Prover
from tools.report import Refused, print_json, refuse

ensure_llvm_path()
KINDS = {".ll": "ll", ".o": "obj", ".obj": "obj", ".dll": "dll", ".so": "so", ".dylib": "dll", ".exe": "exe", ".out": "exe"}
RACES = ["-Xclang", "-fsanitize=thread"]  # clang refuses it for Windows, but only because it has no library for it: runtime/races.c is one
WATCHED = ("malloc", "calloc", "realloc", "free", "VirtualAlloc", "VirtualFree", "CreateThread", "WaitForSingleObject", "AcquireSRWLockExclusive", "ReleaseSRWLockExclusive", "SleepConditionVariableSRW")


def suffix(kind: str, target: str) -> str:
    library = {"win64": ".dll", "macos-arm64": ".dylib"}.get(target, ".so")
    return {"ll": ".ll", "obj": ".obj" if target == "win64" else ".o", "exe": ".exe" if target == "win64" else ".out"}.get(kind, library)


def c_objects(checked: Checked, flags, debug, target, files) -> list[str]:
    """What the program needs of C, compiled: `files`, a `.c` next to an imported `.h`, and what only C code can name in the headers."""
    beside = [Path(u.path).with_suffix(".c") for u in checked.typed.namespace.units if u.path.endswith(".h")]
    sources = list(dict.fromkeys(str(Path(f).resolve()) for f in (*files, *(f for f in beside if f.is_file()))))
    how = [*flags, *(["-O0", "-g", *["-gcodeview"] * (target == "win64")] if debug else ["-O2"]), *(f"-I{d}" for d in checked.front.include_dirs)]

    def compiled(source, name):
        text = run_clang(*how, "-E", source)
        if text.returncode:
            refuse(f"clang cannot read '{name}': {text.stderr.strip()[:2000]}", code=ErrorCode.E402_CODEGEN_ERROR)

        def write(path):
            done = run_clang(*how, "-w", "-c", source, "-o", path)
            if done.returncode:
                refuse(f"clang cannot compile '{name}': {done.stderr.strip()[:2000]}", code=ErrorCode.E402_CODEGEN_ERROR)
        return str(keep(cache_dir() / f"c_{digest(how, text.stdout)}{suffix('obj', target)}", write))
    out = [compiled(f, Path(f).name) for f in sources]
    for through in shims(checked.typed.externs):
        with tempfile.TemporaryDirectory(prefix="kaelo-c-") as tmp:
            source = Path(tmp) / "shim.c"
            source.write_text(through, encoding="utf-8")
            out.append(compiled(source, through.partition("\n")[0]))
    return out


def races_object() -> str:
    source = Path(__file__).resolve().parents[1] / "runtime" / "races.c"

    def write(path):
        done = run_clang("-O2", "-w", "-c", str(source), "-o", path)
        if done.returncode:
            refuse(f"clang cannot compile '{source.name}': {done.stderr.strip()[:2000]}", code=ErrorCode.E402_CODEGEN_ERROR)
    return str(keep(cache_dir() / f"races_{digest(source.read_text(encoding='utf-8'))}.obj", write))


def compile_program(checked: Checked, out: Path, kind: str, *, target: str, cpu: str | None = None, profile="release", quick=False, fast=False,
                    test_runner=False, heap_stats=True, check_entry=True, keep_contracts=False, debug_traps=False, with_bindings=False, sanitize=None,
                    link=((), (), ())) -> dict:
    """Write `out`; returns what there is to say about it."""
    typed, arm, debug = checked.typed, target.endswith("arm64"), profile == "debug"
    cpu = cpu or ("neon" if arm else "avx2")
    flags = [f"--target={TRIPLES[target]}", "-fPIC", "-fvisibility=hidden"] if target in TRIPLES else []
    flags.append(("-march=armv8-a" if cpu == "generic" else "-march=armv8-a+simd") if arm else "-mavx2" if cpu == "avx2" else "-march=x86-64")
    races = sanitize == "thread" and target == "win64"
    if races:  # it does not look at uses of more than 16 bytes
        flags += [*RACES, "-mllvm", "-tsan-instrument-func-entry-exit=0", "-g", "-fno-vectorize", "-fno-slp-vectorize", "-DDECLSPEC_IMPORT="]
    elif sanitize:
        flags += ["-fsanitize=" + {"address": "address,undefined"}.get(sanitize, sanitize), "-fno-sanitize-recover=all", "-g"]
    # Slightly below the default of 300: a loop that is unrolled as a whole runs out of registers.
    level = ["-O0"] if quick else ["-O0", "-g", *["-gcodeview"] * (target == "win64")] if debug else ["-O3", "-mllvm", "-unroll-threshold=250"]
    typed.target, typed.cpu, typed.profile, typed.clang_flags = target, cpu, profile, flags
    typed.takes_stops = with_bindings and not sanitize
    typed.checked, typed.debug_traps = debug or not fast, debug_traps or debug or kind == "exe" or typed.takes_stops
    typed.emit_exe, typed.emit_test_runner = kind == "exe" and not test_runner, test_runner
    typed.lto = kind in ("exe", "dll") and not debug and not test_runner and not sanitize and can_lto(target)
    typed.sanitize = sanitize
    typed.heap_stats, typed.check_entry_contracts, typed.keep_contracts = heap_stats, check_entry, keep_contracts
    text, wrong = generate(typed)
    checked.stop_for(wrong)
    text = checked.stage("on_ir", text)
    abi_session = checked.context.metadata.get("abi_session") or {"enabled": False}
    if with_bindings:
        text += abi_metadata_ir(typed, abi_session)
    out.parent.mkdir(parents=True, exist_ok=True)
    made = {"clang_flags": flags, "runtime_object": typed.runtime_object, **(checked.context.metadata.get("build_info") or {})}
    if kind == "ll":
        out.write_text(text, encoding="utf-8", newline="\n")
        return made
    with tempfile.TemporaryDirectory(prefix="kaelo-build-") as tmp:
        source = Path(tmp) / f"{out.stem}.ll"
        source.write_text(text, encoding="utf-8", newline="\n")
        command = [clang(), *flags, *level, str(source), "-o", str(out)]
        if kind == "obj":
            command.append("-c")
            made["c_objects"] = c_objects(checked, flags, debug and not quick, target, [])
        else:
            if typed.lto and typed.runtime_object:
                command += ["-flto", "-Wl,/opt:lldlto=3"]
            dirs, libs, files = link
            files = (*files, *(checked.front.project.files if checked.front.project else ()))
            command += c_objects(checked, flags, debug and not quick, target, [f for f in files if f.endswith(".c")])
            command += [*linker_flags(target), *link_args(checked.front.project, target, dirs, libs, [f for f in files if not f.endswith(".c")]), *[typed.runtime_object] * bool(typed.runtime_object)]
            if races:
                command += [races_object(), "-Wl,/DEBUG", *(f"-Wl,/wrap:{name}" for name in WATCHED)]
            command += ["-shared"] * (kind != "exe") + ["-lm"] * (target != "win64") + ["-lpthread", "-ldl"] * target.startswith("linux")
            if target == "win64" and not quick:
                command += ["-Wl,/DEBUG"] if debug else ["-s"] * (kind != "exe")
                command += ["-Wl,/noimplib"] * (kind == "exe")  # nobody links with a program
        done = subprocess.run(command, capture_output=True, text=True)
    if done.returncode:
        why = (done.stderr or done.stdout).strip()
        if re.search(r"could not open '?(?:libcmt|msvcrt|oldnames|kernel32)\.lib", why):
            refuse("the libraries of Windows for C++ are not installed, and every program needs them",
                   'run \'winget install Microsoft.VisualStudio.2022.BuildTools --override "--wait --passive --add Microsoft.VisualStudio.Workload.VCTools --includeRecommended"\'',
                   code=ErrorCode.E403_TOOL_MISSING)
        refuse(f"clang could not make '{out.name}': {why[:2000]}", code=ErrorCode.E402_CODEGEN_ERROR)
    if sanitize == "address" and target == "win64" and kind != "obj":  # Windows looks for it next to the program
        found = subprocess.run([clang(), "-print-resource-dir"], capture_output=True, text=True).stdout.strip()
        shutil.copy(Path(found) / "lib" / "windows" / "clang_rt.asan_dynamic-x86_64.dll", out.parent)
    if debug and out.with_suffix(".pdb").is_file():
        made["pdb"] = str(out.with_suffix(".pdb"))
    return made


def not_proven(typed, prover: Prover | None = None) -> dict[str, list]:
    """{function: [(which, where, its text)]} for each `ensure` in the program that is not proven."""
    prover, found = prover or Prover(typed), {}
    for name, tf in typed.functions.items():
        if tf.ensures and not of_library(tf.ast.span):
            open_ = [(i, clause.span, text) for i, (clause, text, p) in enumerate(zip(tf.ast.ensures, tf.ensures, prover.promises(name)[0], strict=True)) if not p.proven]
            if open_:
                found[name] = open_
    return found


def unproven_requires(typed, prover: Prover, kind: str, fast: bool) -> dict[str, tuple[int, ...]]:
    """Sound gradual verification: {function: indices of `require` clauses that still need a runtime check}.
    A `require` is omitted in `--keep-contracts` release builds ONLY when the prover proved every caller satisfies it,
    the function is neither exported nor taken as a first-class function value, and arithmetic is checked (`not fast`)."""
    # Collect names that may be invoked indirectly through function pointers / closures.
    indirect: set[str] = set()
    for tf in typed.functions.values():
        for n in walk(tf.ast.body):
            if isinstance(n, Var) and tf.expr_types.get(n.node_id, "").startswith("fn("):
                indirect.add(n.name)
    open_call_texts: set[str] = set()
    for name, tf in typed.functions.items():
        if of_library(tf.ast.span) or not prover.has(name):
            continue
        for p in prover.promises(name)[1]:
            if not p.proven:
                open_call_texts.add(p.text)
    needed: dict[str, tuple[int, ...]] = {}
    for name, tf in typed.functions.items():
        if not tf.requires or of_library(tf.ast.span):
            continue
        is_export = any(a.name == "export_c" for a in tf.ast.attributes)
        if fast or is_export or (kind != "exe" and tf.is_pub) or tf.ast.name in indirect or name in indirect:
            needed[name] = tuple(range(len(tf.requires)))
            continue
        keep_idx = tuple(i for i, req in enumerate(tf.requires) if f"{tf.ast.name}: require {req}" in open_call_texts)
        if keep_idx:
            needed[name] = keep_idx
    return needed


def build(ns) -> int:
    if ns.cert and (ns.debug or ns.sanitize):
        refuse("--cert is for what others get, not for a build with --debug or --sanitize", "leave them out: such a file holds the names of folders of this machine, so nobody can build it again")
    front = Front(ns.file, ns.project_path, ns.include_dirs)
    project, target = front.project if front.is_project else None, ns.target
    profile = "debug" if ns.debug else "release"
    ext_enable, ext_disable, ext_options = front.registry.prepare_build(ns, profile, project)
    if ns.with_test is not None and (ns.with_test or project and project.test_before_release and profile == "release"):  # None: nothing of the project may run
        answer = tests.run(front, None if project else front.path, auto=False)
        if not answer["ok"]:
            if not ns.json_mode:
                tests.show(answer)
            raise Refused(Diagnostic(ErrorCode.E402_CODEGEN_ERROR, f"nothing is built: {answer['failed']} test(s) failed"), test_results=answer)
    out = Path(ns.out) if ns.out else project.default_output_path(profile, target) if project else None
    checked = front.read(mode=profile, target=target, enable=[*ns.enable_exts, *ext_enable],
                         disable=[*ns.disable_exts, *ext_disable], **ext_options,
                         out_path=str(out or Path(front.path).with_suffix("")))
    if holes := profile == "release" and holes_of(checked.typed, checked.program):
        refuse(f"{checked.path}:{holes[0]['line']}: this part is not written yet", "'kaelo check' says what belongs there; 'kaelo build --debug' builds it all the same",
               code=ErrorCode.E236_NOT_WRITTEN_YET)
    checked.typed.checked = profile == "debug" or not ns.fast
    is_program = "main" in checked.typed.functions
    kind = ns.emit or (KINDS.get(out.suffix) if ns.out else None) or (project.emit if project else "exe" if is_program else "dll")
    if kind == "exe" and not is_program:
        refuse("a program needs a 'main'", "write 'fn main() { ... }', or build a library with --emit=dll")
    prover = None if profile == "debug" else Prover(checked.typed)
    doubts = {} if profile == "debug" else not_proven(checked.typed, prover)
    keep_contracts = bool(getattr(ns, "keep_contracts", False))
    keep_ensure = bool(ns.keep_ensure or keep_contracts)
    if keep_ensure and profile == "release":
        for name, tf in checked.typed.functions.items():  # what is proven counts on numbers that never wrap around
            tf.kept = tuple(range(len(tf.ensures))) if ns.fast and not of_library(tf.ast.span) else tuple(i for i, *_ in doubts.get(name, ()))
    if keep_contracts and profile == "release":
        req_needed = unproven_requires(checked.typed, prover, kind, ns.fast)
        for name, tf in checked.typed.functions.items():
            tf.kept_requires = req_needed.get(name, ())
    out = out or Path(front.path).with_suffix(suffix(kind, target))
    languages = [x for x in ("cs", "py") if x in (ns.bindgen.split(",") if ns.bindgen else project.bindgen_targets if project else ())]
    if ns.bindgen and len(languages) != len(set(ns.bindgen.split(","))):
        refuse(f"no bindings for '{ns.bindgen}'", "write --bindgen=py, --bindgen=cs or --bindgen=py,cs")
    counted = project.heap_stats if project else None  # counting every allocation is for tests; a finished program does not pay for it
    cpu = ns.cpu or (project.build_cpu if project and not (target.endswith("arm64") and project.build_cpu == "avx2") else None)
    heap_stats = ns.sanitize == "address" or not ns.no_heap_stats and (counted if counted is not None else kind != "exe" or profile == "debug")
    try:
        made = compile_program(checked, out, kind, target=target, cpu=cpu, profile=profile, fast=ns.fast, heap_stats=heap_stats, sanitize=ns.sanitize,
                               check_entry=not ns.unchecked_entry, keep_contracts=keep_contracts, debug_traps=ns.debug_traps,
                               with_bindings=bool(languages),
                               link=(ns.search_dirs, ns.libs, ns.link_files))
        if languages:
            base = project.bindgen_output_base() if project and not ns.bindgen else out.with_suffix("")
            base.parent.mkdir(parents=True, exist_ok=True)
            library = out.name if kind in ("dll", "so") else out.with_suffix(suffix("dll", target)).name
            abi_session = checked.context.metadata.get("abi_session") or {"enabled": False}
            made["bindgen"] = generate_bindings(checked.typed, base, library, languages, gate_info=abi_session,
                                                target=target)
    except ValueError as wrong:  # what a function takes or gives has no form in that language
        refuse(str(wrong), code=ErrorCode.E402_CODEGEN_ERROR)
    context = checked.context
    answer = {
        "ok": True, "file": front.path, "out": str(out), "emit": kind, "profile": profile, "target": target, "cpu": checked.typed.cpu,
        "heap_stats": heap_stats, **made,
        "gpu": context.metadata.get("gpu_info"), "extensions": {"active": [e.name for e in checked.active], "hook_trace": context.hook_trace},
        "functions": [{"name": n, "signature": f.signature_text, "contract_hash": f.contract_hash} for n, f in checked.own_functions()],
        "diagnostics": [],
        "not_proven": [{"file": span.file, "line": span.line, "ensure": text, "checked": keep_ensure} for found in doubts.values() for _, span, text in found],
    }
    if ns.cert:
        from tools.cert import write
        answer["cert"] = str(write(checked, ns, out, made))
    if ns.json_mode:
        from tools.cert import sources
        print_json(answer | {"sources": [str(Path(f).resolve()) for f in sources(checked, ns)]})
        return 0
    seen = dict.fromkeys((span.file, span.line, text) for found in doubts.values() for _, span, text in found)  # a generic function has it once for each type
    for file, line, text in seen if not keep_ensure else ():
        print(f"{file}:{line}: warning: not proven, and nothing checks it in this build: ensure {text}")
    if seen and not keep_ensure:
        print("  'kaelo test' tries it with many inputs; with --keep-ensure the finished program checks it")
    print(f"wrote {out}")
    if ns.cert:
        print(f"  what it uses and what is proven of it: {answer['cert']}")
    for line in front.registry.report_build(context, made, checked.active):
        print(f"  {line}")
    for file in made.get("bindgen", {}).get("files", {}).values():
        print(f"  bindings: {file}")
    for needed in [*made.get("c_objects", ()), *[made["runtime_object"]] * bool(made["runtime_object"])] if kind in ("ll", "obj") else ():
        print(f"  link it with {needed}")
    return 0
