"""kaelo test: the written tests run natively, in a process of their own; then every function meets made-up values (autotest.py)."""
from __future__ import annotations

import fnmatch
import functools
import json
import os
import platform
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

from core import child
from core.clang import cache_dir, digest, keep
from core.diagnostics import ErrorCode
from sema.facts.effects import effects
from tools import autotest, build
from tools.front import Front
from tools.project import child_env
from tools.refute import hints
from tools.report import print_json, refuse

SEED = 1337
LEFT_BEHIND = 103


def host() -> str:
    """The system this runs on, as a build target."""
    arm = platform.machine().lower() in ("arm64", "aarch64")
    found = {"win32": "win64", "darwin": "macos-arm64" if arm else None, "linux": "linux-arm64" if arm else "linux-x64"}.get(sys.platform)
    return found or refuse(f"programs cannot run on {sys.platform} {platform.machine()}", code=ErrorCode.E401_CODEGEN_UNSUPPORTED)


def source_files(front: Front, target: str | None) -> list[Path]:
    where = Path(target) if target else None
    if where and not where.exists():
        refuse(f"'{target}' does not exist")
    if where and where.is_file() and where.suffix == ".klo":
        return [where.resolve()]
    if front.project and (not where or front.is_project):
        project = front.project
        folders = [project.src_path(), project.tests_path()]
        found = [project.entry_path(), *(f for folder in folders for f in sorted(folder.rglob("*.klo")))]
    else:
        found = [f for f in sorted((where or Path.cwd()).rglob("*.klo")) if not {"build", "generated"} & set(f.parts)]
    return list(dict.fromkeys(f.resolve() for f in found))


def matches(name: str, pattern: str | None) -> bool:
    return not pattern or (fnmatch.fnmatch(name, pattern) if any(c in pattern for c in "*?[") else pattern in name)


def written_tests(checked) -> list[dict]:
    """The tests a build runs. One with arguments of its own is for autotest.py."""
    found = []
    for _, tf in checked.own_functions():
        mark = next((a for a in tf.ast.attributes if a.name == "test"), None)
        if mark and (mark.args or not tf.ast.params):
            given = dict(mark.args)
            found.append({"name": tf.ast.name, "file": Path(tf.ast.span.file).name, "line": tf.ast.span.line,
                          "kind": next(iter(given), "unit"), "stops": given.get("stops")})
    return found


def run_written(checked, tests, profile, seed, once, options) -> list[dict]:
    """Runs them together in one process. The first that fails ends the process, and the others go on in a new one."""
    with tempfile.TemporaryDirectory(prefix="kaelo-test-", ignore_cleanup_errors=True) as tmp:
        exe = Path(tmp) / "tests.exe"
        project = checked.front.project
        build.compile_program(checked, exe, "exe", target=host(), cpu=project.build_cpu if project else None, profile=profile,
                              quick=profile == "debug", test_runner=True, **options)
        environment = child_env(project, options["link"][0])

        def run(some):
            command = [str(exe), str(seed), "01"[once], *(t["name"] for t in some)]
            try:
                done = child.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace", env=environment, timeout=120)
                code, said = done.returncode, done.stderr.strip()
                out = done.stdout
            except subprocess.TimeoutExpired as late:
                code, said, out = 124, "it does not end within two minutes", (late.stdout or b"").decode("utf-8", "replace")
            lines = [line.split("\t")[1:] for line in out.splitlines() if line.startswith("RESULT\t")]
            return {n: (int(c), int(made), int(left), int(s)) for n, c, made, left, s in lines}, code, said

        def record(test, status, reason="", code=0, made=0, left=0, used=None):
            again = {"reproduce": f"kaelo test --filter {test['name']} --seed {used}"} if status == "FAIL" and test["kind"] == "fuzz" else {}
            shown = {k: v for k, v in test.items() if k != "stops"}
            return {**shown, "status": status, "reason": reason, "exit_code": code, "alloc": made, "live_bytes": left, "seed": used, "profile": profile, **again}

        results = {}
        waiting = [t for t in tests if t["kind"] != "stops"]
        while waiting:
            found, code, said = run(waiting)
            passed = 0
            for test in waiting:
                if test["name"] not in found or found[test["name"]][0]:
                    break
                _, made, left, used = found[test["name"]]
                results[test["name"]] = record(test, "PASS", "", 0, made, left, used if test["kind"] == "fuzz" else None)
                passed += 1
            if passed < len(waiting):
                test = waiting[passed]
                _, made, left, used = found.get(test["name"], (code, 0, 0, None))
                seeds = [line.split()[1] for line in said.splitlines() if line.startswith("seed ")]
                results[test["name"]] = record(test, "FAIL", reason_of(said) or f"it ended with code {code}", code, made, left,
                                               int(seeds[-1]) if seeds else used)
            waiting = waiting[passed + 1:]
        for test in (t for t in tests if t["kind"] == "stops"):
            _, code, said = run([test])
            why = reason_of(said)
            right = code not in (0, 124, LEFT_BEHIND) and test["stops"] in why
            results[test["name"]] = record(test, "PASS" if right else "FAIL", why if right else
                                           f"it should stop with '{test['stops']}', but " + (f"it stops with: {why}" if code else "it does not stop"), code)
    return [results[t["name"]] for t in tests]


def reason_of(said: str) -> str:
    return next((line.removeprefix("stopped: ") for line in said.splitlines() if line.startswith("stopped: ")), said.split("\n")[0][:200])


# ---- what is known from the last time ----
OUTSIDE = {"fs", "env", "proc", "ffi", "clock"}  # a test that uses one of these may end differently although nothing in the program has changed


@functools.cache
def compiler() -> str:
    """This compiler, this Python and this clang: a test may end differently with another one."""
    root = Path(__file__).resolve().parents[1]
    made_of = sorted(f for part in ("core", "syntax", "sema", "interp", "codegen", "runtime", "std", "extensions", "tools") for f in (root / part).rglob("*")
                     if f.suffix in (".py", ".c", ".cpp", ".klo"))
    return digest(sys.version, *((f.name, sha256(f.read_bytes()).hexdigest()) for f in made_of))


def _contents(file) -> str:
    try:
        return sha256(Path(file).read_bytes()).hexdigest()
    except OSError:
        return ""


def remembered(place: Path) -> dict | None:
    """The answer for a file, if no file of its program has changed since."""
    try:
        known = json.loads(place.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    return known["answer"] if all(_contents(f) == was for f, was in known["files"].items()) else None


def remember(place: Path, checked, answer: dict):
    """Only what went well, and would go the same way again."""
    units = checked.program.modules
    uses = effects(checked.typed)
    if any(r["status"] == "FAIL" for r in answer["results"]) or any(f["certain"] for f in answer["findings"]) or \
            any(Path(u.path).suffix != ".klo" for u in units) or any(
            uses[name] & OUTSIDE for name, tf in checked.own_functions() if any(a.name == "test" for a in tf.ast.attributes)):
        return
    known = {"files": {u.path: _contents(u.path) for u in units}, "answer": answer}
    place.unlink(missing_ok=True)
    keep(place, lambda path: path.write_text(json.dumps(known), encoding="utf-8"))


def run(front: Front, target: str | None = None, *, only=None, seed=None, parity=False, cases=100, auto=True, strict=False,
        enable=(), disable=(), link=((), (), ())) -> dict:
    """`auto` calls every function with made-up values, `cases` times each; a test with arguments always is called.
    Without a `seed`, a file whose program is the same as when all went well is not tried again."""
    files = source_files(front, target)
    project = front.project
    release_exts = [e.name for e in front.registry.active_extensions("release", project, enable, disable)] if parity else None
    seconds = min(8.0, 24.0 / max(1, len(files)))
    results, findings, reaching, called, calls, known = [], [], [], 0, 0, []
    with tempfile.TemporaryDirectory(prefix="kaelo-test-", ignore_cleanup_errors=True) as own:
        before = os.environ.get("KAELO_TEMP")
        os.environ["KAELO_TEMP"] = own  # where fs.temp_folder() makes its folders; they go when the tests have ended
        try:
            for path in files:
                place = cache_dir() / f"tests_{digest(compiler(), str(path), only, parity, cases, auto, seconds, enable, disable, link, project and project.toml_path.read_bytes())}.json"
                answer = remembered(place) if seed is None else None
                if answer:
                    known.append(path.name)
                else:
                    checked, answer = run_file(front, path, only, seed, cases, auto, seconds, release_exts, enable, disable, {"link": link})
                    if seed is None:
                        remember(place, checked, answer)
                results += answer["results"]
                findings += answer["findings"]
                reaching += answer["reaching"]
                called, calls = called + answer["called"], calls + answer["calls"]
        finally:
            os.environ.pop("KAELO_TEMP")
            if before is not None:
                os.environ["KAELO_TEMP"] = before
    failed = sum(r["status"] == "FAIL" for r in results)
    return {"ok": not failed and not any(f["certain"] or strict for f in findings), "total": len(results), "passed": len(results) - failed,
            "failed": failed, "tests": results, "unchanged": known,
            "auto": {"asked": auto, "functions": called, "calls": calls, "reach_out": reaching, "findings": findings}, "diagnostics": []}


def run_file(front, path, only, seed, cases, auto, seconds, release_exts, enable, disable, options):
    """(the checked program, what its tests say). `release_exts`: the extensions of a release build, if the tests run in one too."""
    checked, start = front.read(path, "test", enable, disable), SEED if seed is None else seed
    answer = {"results": [], "findings": [], "reaching": [], "called": 0, "calls": 0}
    if auto or any(tf.ast.params and any(a.name == "test" and not a.args for a in tf.ast.attributes) for _, tf in checked.own_functions()):
        found = autotest.find(checked.typed, checked.program.span.file, cases=cases, seed=start, seconds=seconds,
                              tests_only=not auto, hints=hints(checked.typed), only=(lambda name: matches(name, only)) if only else None)
        failed = {f.function: f for f in found.findings}
        answer["results"] += [
            {"name": name, "file": path.name, "line": line, "kind": "property", "status": "FAIL" if name in failed or name in found.untried else "PASS",
             "reason": f"{failed[name].call}: {failed[name].problem}, at {Path(failed[name].file).name}:{failed[name].line}" if name in failed else found.untried.get(name, ""),
             "seed": start, "profile": "debug"} for name, line in found.tests.items()]
        answer |= {"findings": [f.to_dict() for f in found.findings if f.function not in found.tests], "reaching": sorted(found.reaching),
                   "called": found.called, "calls": found.calls}
    tests = [t for t in written_tests(checked) if matches(t["name"], only)]
    if tests:
        answer["results"] += run_written(checked, tests, "debug", start, seed is not None, options)
    if release_exts is not None and (tests := [t for t in tests if t["kind"] != "stops"]):
        released = front.read(path, "test", [*enable, *release_exts], disable, test_parity=True)
        answer["results"] += run_written(released, tests, "release", start, seed is not None, options)
    return checked, answer


def show(answer: dict):
    for r in answer["tests"]:
        how = "".join(f" [{x}]" for x in (r["kind"] * (r["kind"] != "unit"), "release" * (r["profile"] == "release")) if x)
        print(f"  {r['status']} {r['name']}{how}")
        if r["status"] == "FAIL":
            print(f"       {r['reason']}")
        if "reproduce" in r:
            print(f"       again: {r['reproduce']}")
    auto = answer["auto"]
    if answer["tests"] or not auto["asked"]:
        print(f"{answer['passed']} passed, {answer['failed']} failed" + (f"; {len(known)} file{'s' * (len(known) > 1)} unchanged since the last time" if (known := answer["unchanged"]) else ""))
    if auto["asked"]:
        found = auto["findings"]
        print(f"{auto['functions']} functions called {auto['calls']} times with made-up values: " + (f"{len(found)} to look at" if found else "nothing found"))
        for f in found:
            print(f"  {'FAIL' if f['certain'] else 'look'} {f['call']}")
            print(f"       {f['problem']}, at {Path(f['file']).name}:{f['line']}" + (f"; {f['fix']}" if f["fix"] else ""))
        if auto["reach_out"]:
            print(f"Not tried to the end, because they use files, wait, exit or call C: {', '.join(auto['reach_out'])}")
        if any(not f["certain"] for f in found):
            print("Handle these cases, or write 'require ...' where nobody may call a function like this.")


def test(ns) -> int:
    front = Front(ns.target, ns.project_path, ns.include_dirs)
    answer = run(front, ns.target, only=ns.filter, seed=ns.seed, parity=ns.parity, cases=max(1, ns.cases), auto=not ns.no_auto, strict=ns.strict,
                 enable=ns.enable_exts, disable=ns.disable_exts, link=(ns.search_dirs, ns.libs, ns.link_files))
    print_json(answer) if ns.json_mode else show(answer)
    return 0 if answer["ok"] else 1
