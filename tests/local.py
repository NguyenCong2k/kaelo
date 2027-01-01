"""Run only the local tests that belong to the touched compiler area.

Examples:
    python -B tests/local.py --changed
    python -B tests/local.py mir builtins
    python -B tests/local.py --changed --base origin/main
    python -B tests/local.py --list

`--changed` maps modified/untracked source files to the areas below and runs their focused
unittest selectors plus matching case/sample/program jobs.  Full `tests/run_tests.py` remains
the merge/CI gate; this runner keeps iteration local to the changed area.
"""
from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT), str(HERE)]

# area -> paths that trigger it, focused unittest selectors, and case/sample/program keywords.
AREAS = {
    "architecture": {
        "paths": ("ARCHITECTURE.md", "core/config.py", "core/cache_policy.py", "core/codegen_result.py",
                  "core/decisions.py", "core/ops.py", "tests/test_architecture.py", "tests/local.py"),
        "tests": ("test_architecture", "test_decisions"),
    },
    "mir": {
        "paths": ("mir/", "tests/test_mir.py", "tests/test_mir_parity.py"),
        "tests": ("test_mir", "test_mir_parity", "test_mir_pilot", "test_decisions",
                  "test_architecture.Architecture.test_layers"),
    },
    "builtins": {
        "paths": ("core/ops.py", "codegen/builtins.py", "codegen/library.py", "interp/builtins.py",
                  "interp/library.py", "sema/names/library.py", "sema/owners/keeps.py",
                  "sema/facts/effects.py", "std/", "tests/test_stdlib_parity.py"),
        "tests": ("test_stdlib_parity", "test_architecture.Architecture.test_builtin_ops_contract"),
        "cases": ("library",),
    },
    "sema": {
        "paths": ("syntax/", "sema/", "tests/test_broken_text.py", "tests/test_order.py",
                  "tests/test_audit_syntax.py"),
        "tests": ("test_architecture", "test_broken_text", "test_order", "test_audit_syntax"),
        "cases": ("refused",),
    },
    "contracts": {
        "paths": ("sema/types/contracts.py", "tools/contract.py", "tools/proof/contracts.py"),
        "tests": ("test_tools.Writing.test_replace_fn_contract_guard_covers_methods_generics_and_broken_old_file",
                  "test_tools.Writing.test_replace_a_function_with_attributes",
                  "test_tools.Commands.test_contracts",
                  "test_tools.Commands.test_contract_hash_covers_referenced_entities",
                  "test_tools.Commands.test_contract_hash_tracks_generic_function_called_indirectly",
                  "test_tools.Commands.test_a_contract_tries_methods_and_loops",
                  "test_tools.Commands.test_contract_checks_follow_the_live_call_and_clause",
                  "test_tools.Commands.test_contract_checks_survive_function_references",
                  "test_obligations"),
    },
    "proof": {
        "paths": ("tools/proof/", "tools/prove.py", "tools/floats.py", "tools/linear.py",
                  "tools/obligations.py", "tests/test_prove.py", "tests/test_prover_math.py",
                  "tests/test_linear_hardening.py", "tests/test_obligations.py"),
        "tests": ("test_prove", "test_prover_math", "test_linear_hardening", "test_obligations"),
    },
    "loops": {
        "paths": ("tools/loops.py", "tests/test_loops.py"),
        "tests": ("test_loops", "test_prove"),
    },
    "interp": {
        "paths": ("interp/", "tests/test_same_everywhere.py", "tests/test_order.py"),
        "tests": ("test_same_everywhere", "test_order", "test_mir_parity"),
    },
    "codegen": {
        "paths": ("codegen/", "tests/test_decisions.py", "tests/test_mir_pilot.py"),
        "tests": ("test_same_everywhere", "test_stdlib_parity", "test_mir_parity", "test_decisions",
                  "test_mir_pilot"),
        "cases": ("everyday", "fixed_lists"),
    },
    "gpu": {
        "paths": ("codegen/opencl.py", "codegen/card.py", "codegen/stay.py"),
        "tests": ("test_tools.Gpu",),
    },
    "runtime": {
        "paths": ("runtime/", "core/clang.py", "core/child.py", "core/kept.py", "core/start.py",
                  "runtime/cache.py", "tests/test_memory.py"),
        "tests": ("test_memory", "test_tools.Tests",
                  "test_tools.Commands.test_memory_of_a_finished_program",
                  "test_tools.Commands.test_boxes_of_every_size",
                  "test_tools.Commands.test_a_stop_is_the_end"),
        "cases": ("c_and_memory",),
    },
    "extensions": {
        "paths": ("extensions/",),
        "tests": ("test_architecture.Architecture.test_extensions_bring_their_own_attributes",
                  "test_architecture.Architecture.test_attribute_semantics_are_extension_owned",
                  "test_architecture.Architecture.test_struct_attributes_follow_attribute_policy",
                  "test_tools.Compiler.test_drop_in_extension"),
    },
    "lsp_mcp": {
        "paths": ("tools/lsp.py", "tools/mcp.py", "tools/wire.py", "tests/test_lsp.py", "tests/test_mcp.py"),
        "tests": ("test_lsp", "test_mcp"),
    },
    "tools": {
        "paths": ("tools/cli.py", "tools/check.py", "tools/diagnose.py", "tools/build.py", "tools/run.py",
                  "tools/front.py", "tools/compile.py", "tools/fmt.py", "tools/outline.py", "tools/report.py",
                  "tools/project.py", "tools/diff.py", "tools/refute.py", "tools/cert.py", "tools/cert_note.py",
                  "tools/decisions.py", "tools/autotest.py", "tools/tests.py", "tests/test_guides.py",
                  "tests/test_decisions.py"),
        "tests": ("test_tools.Writing", "test_tools.Tests", "test_tools.Notes", "test_tools.Commands",
                  "test_guides", "test_obligations"),
    },
    "ffi": {
        "paths": ("tools/bindgen.py",),
        "tests": ("test_tools.Libraries", "test_tools.OtherSystems"),
    },
    "packaging": {
        "paths": ("tools/package.py", "pyproject.toml", "python/"),
        "tests": ("test_mir.MirTests.test_fuel_budget_and_packaging_contracts",
                  "test_tools.Libraries.test_the_package"),
    },
}

FALLBACK = (
    ("core/", "architecture"),
    ("syntax/", "sema"),
    ("sema/", "sema"),
    ("mir/", "mir"),
    ("interp/", "interp"),
    ("codegen/", "codegen"),
    ("runtime/", "runtime"),
    ("extensions/", "extensions"),
    ("tools/", "tools"),
    ("std/", "builtins"),
    ("tests/test_tools.py", "tools"),
)


def git_changed(base: str) -> list[str]:
    """Changed tracked files against base plus untracked workspace files, excluding audit evidence."""
    def git(*args):
        done = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, encoding="utf-8")
        if done.returncode:
            raise SystemExit(f"git {' '.join(args)} failed: {done.stderr.strip()}")
        return [line.strip() for line in done.stdout.splitlines() if line.strip()]

    paths = set(git("diff", "--name-only", base, "--")) | set(git("ls-files", "--others", "--exclude-standard"))
    return sorted(p for p in paths if not p.startswith("audit/") and p != "audit")


def _matches(path: str, prefix: str) -> bool:
    return path.startswith(prefix) if prefix.endswith("/") else path == prefix


def areas_for_path(path: str) -> set[str]:
    matched = {
        name for name, cfg in AREAS.items()
        if any(_matches(path, prefix) for prefix in cfg["paths"])
    }
    if matched:
        return matched
    for prefix, area in FALLBACK:
        if path == prefix or path.startswith(prefix):
            return {area}
    return set()


def map_changes(paths: list[str]) -> tuple[set[str], list[str], list[str]]:
    areas: set[str] = set()
    case_words: list[str] = []
    program_words: list[str] = []
    for path in paths:
        if path.startswith("tests/cases/") and path.endswith(".txt"):
            case_words.append(Path(path).stem)
        elif path.startswith("tests/samples/") and path.endswith(".klo"):
            case_words.append(Path(path).stem)
        elif path.startswith("tests/programs/") and path.endswith(".klo"):
            program_words.append(Path(path).stem)
        else:
            matched = areas_for_path(path)
            if not matched:
                print(f"  note: {path} has no local area rule", file=sys.stderr)
            areas |= matched
    return areas, sorted(set(case_words)), sorted(set(program_words))


def gather_jobs(*, tests, cases, programs):
    from cases import read
    from run_tests import TOGETHER

    todo = []
    for path in sorted((HERE / "cases").glob("*.txt")) + sorted((HERE / "samples").glob("*.klo")):
        if not cases:
            continue
        some = [c for c in read(path) if any(word in c.name or word in path.stem for word in cases)]
        if not some:
            continue
        shards = -(-len(some) // TOGETHER) if path.suffix == ".txt" else 1
        for n in range(shards):
            todo.append((f"{path.stem} {n + 1}/{shards}", "cases", some[n::shards]))
    if programs:
        for path in sorted((HERE / "programs").glob("*.klo")):
            if any(word in path.stem for word in programs):
                todo.append((path.stem, "program", path))
    for selector in tests:
        todo.append((selector, "unittest", selector))
    return todo


def run_local(areas: list[str], *, jobs: int, extra_cases=(), extra_programs=(), base=None,
              explicit_paths=()):
    tests, cases, programs = [], [], []
    for area in areas:
        cfg = AREAS[area]
        tests += [t for t in cfg.get("tests", ()) if t not in tests]
        cases += [c for c in cfg.get("cases", ()) if c not in cases]
        programs += [p for p in cfg.get("programs", ()) if p not in programs]
    for word in (*cases, *extra_cases):
        if word not in cases:
            cases.append(word)
    for word in extra_programs:
        if word not in programs:
            programs.append(word)
    if explicit_paths:
        mapped_areas, case_words, prog_words = map_changes(explicit_paths)
        for area in sorted(mapped_areas):
            if area not in areas:
                cfg = AREAS[area]
                tests += [t for t in cfg.get("tests", ()) if t not in tests]
                cases += [c for c in cfg.get("cases", ()) if c not in cases]
                programs += [p for p in cfg.get("programs", ()) if p not in programs]
                areas.append(area)
        for word in case_words:
            if word not in cases:
                cases.append(word)
        for word in prog_words:
            if word not in programs:
                programs.append(word)
    todo = gather_jobs(tests=tests, cases=cases, programs=programs)
    if not todo:
        raise SystemExit("no local tests matched")
    print(f"areas: {', '.join(areas) if areas else '(file rules)'}")
    print(f"local jobs: {len(todo)} (unittest={len(tests)}, case/sample keywords={cases or '-'}, programs={programs or '-'})")

    os.chdir(ROOT)
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    from core.clang import cache_dir
    os.environ["KAELO_RT_CACHE"] = str(cache_dir().resolve())
    from run_tests import run as run_job

    start = time.perf_counter()
    failed, times = 0, []
    with tempfile.TemporaryDirectory(prefix="kaelo-local-", ignore_cleanup_errors=True) as tmp:
        os.environ.update(TMP=tmp, TEMP=tmp, TMPDIR=tmp)
        with ProcessPoolExecutor(max(1, min(jobs, len(todo)))) as pool:
            running = {pool.submit(run_job, kind, what): name for name, kind, what in todo}
            for job in as_completed(running):
                wrong, seconds = job.result()
                times.append((seconds, running[job]))
                if wrong:
                    failed += 1
                    print(f"FAIL {running[job]}\n  " + "\n  ".join(wrong), flush=True)
    cases_run = sum(len(what) if kind == "cases" else 1 for _name, kind, what in todo)
    print(f"{cases_run} tests in {len(todo)} local jobs, {failed} failed, {time.perf_counter() - start:.0f}s; "
          "slowest: " + ", ".join(f"{name} {s:.0f}s" for s, name in sorted(times, reverse=True)[:3]))
    return int(failed > 0)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("areas", nargs="*", help="area names and/or paths to map through the area rules")
    ap.add_argument("--changed", action="store_true", help="derive areas from git changes")
    ap.add_argument("--base", default="HEAD", help="git base for --changed (default: HEAD)")
    ap.add_argument("--list", action="store_true", help="list available areas and their rules")
    ap.add_argument("-j", type=int, default=min(8, os.cpu_count() or 1), help="local jobs")
    ns = ap.parse_args(argv)
    if ns.list:
        for name, cfg in AREAS.items():
            print(f"{name}:")
            print(f"  paths: {', '.join(cfg['paths'])}")
            print(f"  tests: {', '.join(cfg.get('tests', ()))}")
            if cfg.get("cases"):
                print(f"  cases: {', '.join(cfg['cases'])}")
        return 0

    selected: list[str] = []
    explicit_paths: list[str] = []
    for arg in ns.areas:
        if arg in AREAS:
            if arg not in selected:
                selected.append(arg)
        elif Path(arg).exists() or "/" in arg or "\\" in arg:
            explicit_paths.append(arg.replace("\\", "/"))
        else:
            ap.error(f"unknown area {arg!r}; see --list")

    extra_cases: list[str] = []
    extra_programs: list[str] = []
    if ns.changed:
        paths = git_changed(ns.base)
        if not paths:
            print("no changed files")
            return 0
        mapped, case_words, prog_words = map_changes(paths)
        selected += [a for a in sorted(mapped) if a not in selected]
        extra_cases += case_words
        extra_programs += prog_words
        print("changed: " + ", ".join(paths))
    if not selected and not explicit_paths and not extra_cases and not extra_programs:
        ap.error("pick an area, a path, or --changed; see --list")
    return run_local(selected, jobs=ns.j, extra_cases=extra_cases, extra_programs=extra_programs,
                     explicit_paths=explicit_paths)


if __name__ == "__main__":
    raise SystemExit(main())
