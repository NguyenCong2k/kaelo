"""Shared LLVM compilation and contract-planning backend used by `build`, `run`, and `tests`."""
from __future__ import annotations

import functools
import re
import shutil
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

from codegen import generate
from codegen.c_abi import shims
from core.clang import cache_dir, clang, digest, ensure_llvm_path, keep, run_clang
from core.config import BuildConfig, ContractPlan
from core.decisions import has_content_proof, raw_proof_reason
from core.diagnostics import ErrorCode
from core.layout import TRIPLES
from runtime.cache import can_lto, linker_flags
from sema.names.prelude import of_library
from tools.bindgen import abi_metadata_ir
from tools.front import Checked
from tools.project import link_args
from tools.prove import Prover
from tools.report import refuse

ensure_llvm_path()
KINDS = {".ll": "ll", ".o": "obj", ".obj": "obj", ".dll": "dll", ".so": "so", ".dylib": "dll", ".exe": "exe", ".out": "exe"}
RACES = ["-Xclang", "-fsanitize=thread"]  # clang refuses it for Windows, but only because it has no library for it: runtime/races.c is one
WATCHED = ("malloc", "calloc", "realloc", "free", "VirtualAlloc", "VirtualFree", "CreateThread", "WaitForSingleObject", "AcquireSRWLockExclusive", "ReleaseSRWLockExclusive", "SleepConditionVariableSRW")


def suffix(kind: str, target: str) -> str:
    library = {"win64": ".dll", "macos-arm64": ".dylib"}.get(target, ".so")
    return {"ll": ".ll", "obj": ".obj" if target == "win64" else ".o", "exe": ".exe" if target == "win64" else ".out"}.get(kind, library)


@functools.cache
def compiler() -> str:
    """This compiler, this Python and this clang: a test or build may end differently with another one."""
    root = Path(__file__).resolve().parents[1]
    made_of = sorted(f for part in ("core", "syntax", "sema", "interp", "mir", "codegen", "runtime", "std", "extensions", "tools") for f in (root / part).rglob("*")
                     if f.suffix in (".py", ".c", ".cpp", ".klo"))
    return digest(sys.version, *((f.name, sha256(f.read_bytes()).hexdigest()) for f in made_of))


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
                    test_runner=False, heap_stats=True, check_entry=True, keep_contracts=False, keep_ensure=False, debug_traps=False, with_bindings=False, sanitize=None,
                    mir_pilot=True, link=((), (), ())) -> dict:
    """Write `out`; returns what there is to say about it."""
    typed, arm, debug = checked.typed, target.endswith("arm64"), profile == "debug"
    cpu = cpu or ("neon" if arm else "avx2")
    flags = [f"--target={TRIPLES[target]}", *(["-fPIC", "-fvisibility=hidden"] if target != "win64" else [])] if target in TRIPLES else []
    flags.append(("-march=armv8-a" if cpu == "generic" else "-march=armv8-a+simd") if arm else "-mavx2" if cpu == "avx2" else "-march=x86-64")
    races = sanitize == "thread" and target == "win64"
    if races:  # it does not look at uses of more than 16 bytes
        flags += [*RACES, "-mllvm", "-tsan-instrument-func-entry-exit=0", "-g", "-fno-vectorize", "-fno-slp-vectorize", "-DDECLSPEC_IMPORT="]
    elif sanitize:
        flags += ["-fsanitize=" + {"address": "address,undefined"}.get(sanitize, sanitize), "-fno-sanitize-recover=all", "-g"]
    # Slightly below the default of 300: a loop that is unrolled as a whole runs out of registers.
    level = ["-O0"] if quick else ["-O0", "-g", *["-gcodeview"] * (target == "win64")] if debug else ["-O3", "-mllvm", "-unroll-threshold=250"]
    takes_stops = with_bindings and not sanitize
    config = BuildConfig(
        target=target, cpu=cpu, profile=profile, clang_flags=tuple(flags),
        takes_stops=takes_stops,
        checked=debug or not fast,
        debug_traps=debug_traps or debug or kind == "exe" or takes_stops,
        emit_exe=kind == "exe" and not test_runner,
        emit_test_runner=test_runner,
        lto=kind in ("exe", "dll") and not debug and not test_runner and not sanitize and can_lto(target),
        sanitize=sanitize,
        heap_stats=heap_stats,
        check_entry_contracts=check_entry,
        keep_contracts=keep_contracts,
        gpu=bool(checked.context.metadata.get("gpu_enabled", False)),
        mir_pilot=mir_pilot,
    )
    plan, doubts, calls = (ContractPlan(), [], []) if debug else plan_contracts(typed, kind, fast, keep_ensure or keep_contracts, config)
    text, wrong, result = generate(typed, config, contract_plan=plan)
    checked.stop_for(wrong)
    text = checked.stage("on_ir", text)
    abi_session = checked.context.metadata.get("abi_session") or {"enabled": False}
    if with_bindings:
        text += abi_metadata_ir(typed, abi_session, config)
    out.parent.mkdir(parents=True, exist_ok=True)
    made = {"clang_flags": flags, "cpu": config.cpu, "takes_stops": config.takes_stops, "runtime_object": result.runtime_object,
            **(checked.context.metadata.get("build_info") or {})}
    made.update(not_proven=doubts, unproven_calls=calls)
    if result.decision_log is not None:
        made["check_decisions"] = result.decision_log.report(config)
    made["mir_pilot"] = result.pilot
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
            if config.lto and result.runtime_object:
                command += ["-flto", "-Wl,/opt:lldlto=3"]
            dirs, libs, files = link
            files = (*files, *(checked.front.project.files if checked.front.project else ()))
            command += c_objects(checked, flags, debug and not quick, target, [f for f in files if f.endswith(".c")])
            command += [*linker_flags(target), *link_args(checked.front.project, target, dirs, libs, [f for f in files if not f.endswith(".c")]), *[result.runtime_object] * bool(result.runtime_object)]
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


def plan_contracts(typed, kind, fast, keep_ensure, config: BuildConfig | None = None):
    """Select release checks before lowering. Only an explicit proof at every direct call
    can remove a precondition. A reference, an external caller or wrapping arithmetic
    makes that proof insufficient. Returns `(ContractPlan, doubts, calls)` without mutating sema data."""
    cfg = config or typed.build
    prover, needed, indirect = Prover(typed, checked=cfg.checked), set(), set()
    doubts, open_calls, kept, kept_requires = [], [], {}, {}
    ensure_reasons: dict[str, tuple] = {}
    call_stats: dict[tuple[str, int], list[int]] = {}
    for name, tf in typed.functions.items():
        indirect.update(canonical for canonical, _params, _ret in tf.fn_refs())
        if not prover.has(name):
            continue
        calls = []
        if not of_library(tf.ast.span):
            ensures, calls = prover.promises(name)
            if keep_ensure:
                kept[name] = tuple(i for i, p in enumerate(ensures) if fast or not p.proven)
            if tf.ast.ensures:
                entries = []
                emitted = set(kept.get(name, ()))
                keep_policy = keep_ensure or cfg.keep_contracts
                for i, p in enumerate(ensures):
                    proof_reason = raw_proof_reason(p.proven, p.reason)
                    if cfg.profile == "debug":
                        reason = "debug_profile"
                    elif i in emitted:
                        reason = "kept_ensure"
                    elif keep_policy:
                        reason = "proven_postcondition" if p.proven else "unproven_postcondition"
                    else:
                        reason = "release_profile_default"
                    evidence = (("proven", bool(p.proven)), ("proof_reason", proof_reason),
                                ("content_proof", has_content_proof(p.proven, proof_reason)),
                                ("fast", bool(fast)),
                                ("keep_ensure", bool(keep_ensure)), ("profile", cfg.profile),
                                ("keep_contracts", bool(cfg.keep_contracts)))
                    entries.append((i, reason, evidence))
                ensure_reasons[name] = tuple(entries)
            for clause, p in zip(tf.ast.ensures, ensures, strict=True):
                if not p.proven:
                    doubts.append({"file": clause.span.file, "line": p.line, "ensure": p.text, "checked": keep_ensure})
            open_calls.extend((tf.ast.span.file, p) for p in calls if not p.proven)
            for p in calls:
                site = getattr(p, "call_site", None)
                if site is None or site.callee == "*":
                    continue
                counts = call_stats.setdefault((site.callee, site.require_id), [0, 0])
                counts[0 if p.proven else 1] += 1
        if cfg.keep_contracts:
            proven = {p.call_site for p in calls if p.proven}
            needed.update((site.callee, site.require_id) for site, _ in prover.required_calls(tf) if site.callee != "*" and site not in proven)

    require_reasons: dict[str, tuple] = {}
    if cfg.keep_contracts:
        for name, tf in typed.functions.items():
            if not tf.requires or of_library(tf.ast.span):
                continue
            policy = None
            if fast:
                policy = "fast_mode_no_proofs"
            elif name == "main":
                policy = "entry_point_main"
            elif name in indirect:
                policy = "address_taken_indirect_call"
            elif kind != "exe" and tf.is_pub:
                policy = "library_export_public"
            elif any(a.name == "export_c" for a in tf.ast.attributes):
                policy = "export_c_entry"
            all_checks = policy is not None
            kept_requires[name] = tuple(i for i, req in enumerate(tf.ast.requires) if all_checks or (name, req.node_id) in needed)
            decisions = []
            for i, req in enumerate(tf.ast.requires):
                proven_count, unproven_count = call_stats.get((name, req.node_id), (0, 0))
                evidence = (("proven_call_sites", proven_count), ("unproven_call_sites", unproven_count))
                if all_checks:
                    decisions.append((i, policy, evidence))
                elif (name, req.node_id) in needed:
                    decisions.append((i, "unproven_call_site", evidence))
                elif proven_count:
                    decisions.append((i, "proven_at_all_callers", evidence))
                else:
                    decisions.append((i, "no_unproven_callers", evidence))
            require_reasons[name] = tuple(decisions)

    plan = ContractPlan(kept, kept_requires, require_reasons, ensure_reasons)
    calls = []
    for file, p in open_calls:
        if p.call_site.callee == "*":
            calls.append({"file": file, "line": p.line, "require": p.text, "checked": bool(cfg.keep_contracts), "indirect": True})
            continue
        callee = typed.functions[p.call_site.callee]
        checked = any(callee.ast.requires[i].node_id == p.call_site.require_id for i in plan.checked_requires(typed, callee, cfg))
        calls.append({"file": file, "line": p.line, "require": p.text, "checked": checked})
    return plan, doubts, calls
