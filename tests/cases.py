"""Small programs with a known result.

tests/cases/*.txt, by topic:

    #name = 42             t0() gives 42 in the interpreter, in a debug build and in a release build, and leaves no memory behind
    #name stops            t0() ends the program with an error, in the interpreter and in both builds
    #name stops debug      only where 'ensure' is checked: a release build goes on
    #name fine             it is accepted and can be built; nothing is run
    #name refused E204     the compiler says no, with this code

tests/samples/*.klo: `// = 42` above a function is what the function gives, checked in the same way.
tests/programs/*.klo: whole programs; the comment lines at the top are what they print.
"""
from __future__ import annotations

import ctypes
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import NamedTuple

from codegen import generate
from core.diagnostics import KaeloDiagnosticError
from extensions.registry import build_default_registry
from interp.machine import KaeloRuntimeError, ContractViolation, Interpreter
from syntax.modules import load_program
from core.clang import ensure_llvm_path
from runtime.cache import linker_flags
from sema import check_program
from sema.facts.effects import effects
from syntax.parser import parse_source

ensure_llvm_path()
REGISTRY = build_default_registry()
ATTRIBUTES = REGISTRY.known_attributes()
ATTRIBUTE_FLAGS = REGISTRY.attribute_flags()
FOLDER = Path(__file__).parent / "cases"
HEAD = re.compile(r"(?ms)^#(\S+) (=|refused|stops|fine) ?([^\n]*)\n(.*?)(?=^#\S+ (?:=|refused|stops|fine)|\Z)")
VALUE = re.compile(r"(?m)^// = (-?\d+)\n(?:pub )?fn (\w+)\(\)")
BUILDS = {"debug": "-O0", "release": "-O3"}
CALL = """import ctypes, sys
run = getattr(ctypes.CDLL(sys.argv[1]), sys.argv[2])
run.restype = ctypes.c_int64
print("came back with", run())"""


class Case(NamedTuple):
    name: str
    kind: str
    want: str
    source: str
    function: str = "t0"


def read(path: Path) -> list[Case]:
    text = path.read_text(encoding="utf-8")
    found = [Case(*m) for m in HEAD.findall(text)] if path.suffix == ".txt" else [
        Case(f"{path.stem}.{name}", "=", want, text, name) for want, name in VALUE.findall(text)]
    names = [c.name for c in found]
    assert len(set(names)) == len(names), f"{path.name}: two cases have one name: {sorted({n for n in names if names.count(n) > 1})}"
    return found


def check(source: str, name="case.klo"):
    """(typed program or None, diagnostics)"""
    try:
        program = parse_source(source, name)
        wrong = REGISTRY.validate_attributes(program)
        if wrong:
            return None, wrong
        return check_program(program, ATTRIBUTES, attribute_flags=ATTRIBUTE_FLAGS)
    except KaeloDiagnosticError as exc:
        return None, [exc.diagnostic]


def shown(d) -> str:
    where = f"{d.span.line}:{d.span.col} " if d.span else ""
    return f"{d.code} {where}{d.message} -> {d.suggested_fix}"


def compile_library(program, path: Path, build="release", **options):
    """Build a checked program as a shared library; returns (LLVM text, typed program)."""
    typed, errors = check_program(program, ATTRIBUTES, attribute_flags=ATTRIBUTE_FLAGS)
    assert typed and not errors, "\n".join(map(shown, errors))
    typed.target, typed.profile = "win64" if sys.platform == "win32" else "linux64", build
    typed.clang_flags = ["-mavx2"]
    for name, value in options.items():
        setattr(typed, name, value)
    ir, errors = generate(typed)
    assert ir and not errors, "\n".join(map(shown, errors))
    runtime = [typed.runtime_object] if typed.runtime_object else []
    done = subprocess.run(["clang", "-shared", BUILDS[build], "-mavx2", *linker_flags(typed.target), "-x", "ir", "-", "-x", "none",
                           *runtime, "-o", str(path)], input=ir, text=True, capture_output=True)
    assert not done.returncode, done.stderr[:2000]
    return ir, typed


def unload(lib):
    if hasattr(lib, "kaelort_pool_shutdown"):
        lib.kaelort_pool_shutdown()
    if sys.platform == "win32":
        ctypes.windll.kernel32.FreeLibrary.argtypes = [ctypes.c_void_p]
        ctypes.windll.kernel32.FreeLibrary(lib._handle)


def one_program(cases, folder: Path, main: str, call) -> Path:
    """Every source is a module of one program. `call` writes how it calls the function of case number i, which is `module.function`."""
    modules, lines, uses = {}, [], {}
    for i, c in enumerate(cases):
        if c.source not in modules:
            modules[c.source] = f"m{len(modules)}"
            lines.append(f'import "m{len(modules) - 1}.klo"')
            uses[c.source] = {name: f" uses {', '.join(sorted(used))}" for name, used in effects(check(c.source)[0]).items() if used}
        if c.kind != "fine":
            lines.append(call(i, c, f"{modules[c.source]}.{c.function}", uses[c.source].get(c.function, "")))
    for source, name in modules.items():
        called = "|".join(c.function for c in cases if c.source == source)
        source = re.sub(rf"(?m)^(?:pub )?fn ({called})\(\)( -> \w+)( uses \w+(?:, \w+)*)?",
                        lambda m: f"pub fn {m[1]}(){m[2]}{m[3] or uses[source].get(m[1], '')}", source)
        (folder / f"{name}.klo").write_text(source, encoding="utf-8")
    main = folder / f"{main}.klo"
    main.write_text("\n".join(sorted(lines, reverse=True)), encoding="utf-8")
    return main


def one_library(cases, folder: Path, build: str) -> Path:
    """The function of case number i is kaelo_run_<i>."""
    main = one_program(cases, folder, f"all_{build}", lambda i, _case, function, uses: f"@export_c pub fn run_{i}() -> int{uses} {{ {function}() as int }}")
    path = main.with_suffix(".dll")
    compile_library(load_program(main), path, build)
    return path


def run_sanitized(cases, how) -> list[str]:
    """The same with checks around every use of memory (`how`: address, thread), which also find what goes well by chance. Case number i runs if the program is given i."""
    cases, wrong = [c for c in cases if c.kind in ("=", "stops") and c.want != "debug" and check(c.source)[0]], []
    if not cases:
        return wrong
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        def call(i, c, function, _uses):
            compared = f'if got != {c.want} {{ panic(f"it gives {{got}}") }}' if c.kind == "=" else ""
            return f"fn run_{i}() {{ let got = {function}() as int\n {compared} }}"
        main = one_program(cases, Path(tmp), "all", call)
        calls = "\n".join(f'  if "{i}" in asked {{ run_{i}() }}' for i in range(len(cases)))
        main.write_text(main.read_text(encoding="utf-8") + f"\nfn main() {{\n  let asked = env.args()\n{calls}\n}}\n", encoding="utf-8")
        program = main.with_suffix(".exe")
        built = kaelo("build", main, "-o", program, f"--sanitize={how}")
        if built.returncode:
            return [f"not built: {built.stdout}{built.stderr}"]

        def run(numbers, **env):
            return subprocess.run([str(program), *map(str, numbers)], capture_output=True, text=True, encoding="utf-8", errors="replace", stdin=subprocess.DEVNULL, cwd=tmp,
                                  env={**os.environ, **env})
        values = [i for i, c in enumerate(cases) if c.kind == "="]
        if run(values).returncode:  # which one is it?
            wrong += [f"{cases[i].name}: {done.stderr[:3000]}" for i in values if (done := run([i])).returncode]
        for i, c in enumerate(cases):
            # A program that stops itself frees nothing any more, and only on Linux the checks would call that a leak.
            if c.kind == "stops" and ((done := run([i], ASAN_OPTIONS="detect_leaks=0")).returncode not in (0, 101) or "Sanitizer" in done.stderr or "runtime error" in done.stderr or not done.returncode):
                wrong.append(f"{c.name}: code {done.returncode} {done.stderr[:3000]}")
    return wrong


def run_cases(cases) -> list[str]:
    """What is wrong with these cases."""
    wrong, good, checked = [], {"=": [], "stops": [], "fine": []}, {}
    for c in cases:
        if c.source not in checked:
            checked[c.source] = check(c.source)
        typed, errors = checked[c.source]
        if c.kind == "refused":
            if not errors:
                wrong.append(f"{c.name}: accepted")
            elif not errors[0].code.startswith(c.want):
                wrong.append(f"{c.name}: refused for another reason: {shown(errors[0])}")
            continue
        if errors:
            text = shown(errors[0])
            wrong += [f"{c.name}: {text}"] if not any(w.endswith(text) for w in wrong) else []
            continue
        if c.kind != "fine":
            vm = Interpreter(typed)
            try:
                got = vm.call_function(c.function, [])
            except (KaeloRuntimeError, ContractViolation) as exc:
                got = f"stopped: {exc}"
            stopped = isinstance(got, str)
            if stopped != (c.kind == "stops") or not stopped and (str(int(got)), vm.live_bytes) != (c.want, 0):
                wrong.append(f"{c.name}: the interpreter gives {got}, {vm.live_bytes} bytes left")
                continue
        good[c.kind].append(c)
    values, stops = good["="], good["stops"]
    built = values + stops + good["fine"]
    for build in BUILDS if built else ():
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            path = one_library(built, Path(tmp), build)
            lib = ctypes.CDLL(str(path))
            left = getattr(lib, "kaelort_live_bytes", None)
            for i, c in enumerate(values):
                run = getattr(lib, f"kaelo_run_{i}")
                run.restype = ctypes.c_int64
                got = run()
                if left is not None:
                    left.restype = ctypes.c_int64
                if str(got) != c.want or left is not None and left():
                    wrong.append(f"{c.name}: the {build} build gives {got}, {left() if left else 0} bytes left")
                    break  # what is left would be counted for the next one too
            unload(lib)
            for i, c in enumerate(stops, len(values)):
                if build == "release" and c.want == "debug":
                    continue
                done = subprocess.run([sys.executable, "-c", CALL, str(path), f"kaelo_run_{i}"], capture_output=True, text=True)
                if done.returncode == 0:
                    wrong.append(f"{c.name}: the {build} build {done.stdout.strip()}")
    return wrong


def kaelo(*args, **options):
    return subprocess.run([sys.executable, "-B", str(Path(__file__).parents[1] / "kaelo.py"), *map(str, args)],
                          capture_output=True, text=True, encoding="utf-8", **options)


def run_program(file: Path, *flags) -> list[str]:
    """Run a whole program in the interpreter and as an .exe, in a folder that holds copies of the files beside it."""
    want = re.sub(r"(?m)^// ?", "", re.match(r"(?://.*\n)*", file.read_text(encoding="utf-8"))[0]).strip()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        for other in file.parent.glob(file.stem + ".*"):
            shutil.copy(other, tmp)
        source, exe = Path(tmp) / file.name, Path(tmp) / "program.exe"
        built = kaelo("build", source, "-o", exe, *flags)
        if built.returncode:
            return [f"{file.name}: not built: {built.stdout}{built.stderr}"]
        found = {} if flags else {"interpreter": kaelo("run", source, "--interp", cwd=tmp, stdin=subprocess.DEVNULL)}
        found |= {"release build": subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", cwd=tmp, stdin=subprocess.DEVNULL)}
    return [f"{file.name}: the {how} prints\n{done.stdout}{done.stderr}\ninstead of\n{want}" for how, done in found.items()
            if done.returncode or done.stdout.strip() != want]
