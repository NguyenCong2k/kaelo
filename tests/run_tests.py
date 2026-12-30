"""Run every test, on all processors.

    python -B tests/run_tests.py            # everything
    python -B tests/run_tests.py -k race    # only what has "race" in its name or in the name of its file
    python -B tests/run_tests.py --sanitize         # the cases and the programs, with clang's checks around every use of memory
    python -B tests/run_tests.py --sanitize thread  # the same, but it looks for memory that two threads use at once
"""
from __future__ import annotations

import argparse
import faulthandler
import io
import os
import sys
import tempfile
import time
import unittest
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]
TOGETHER = 24  # cases that share one library
LIMIT = 200    # seconds for one job


def jobs(word: str, sanitize=None):
    """(name, how to run it, what to run)"""
    from cases import read
    for path in sorted((HERE / "cases").glob("*.txt")) + sorted((HERE / "samples").glob("*.klo")):
        some = [c for c in read(path) if word in c.name or word in path.stem]
        shards = -(-len(some) // TOGETHER) if path.suffix == ".txt" else min(1, len(some))
        for n in range(shards):
            yield f"{path.stem} {n + 1}/{shards}", "cases", some[n::shards]
    for path in sorted((HERE / "programs").glob("*.klo")):
        if word in path.stem or word in "programs":
            yield path.stem, "program", path
    if sanitize:
        return
    def tests(suite):
        for t in suite:
            yield from tests(t) if isinstance(t, unittest.TestSuite) else (t.id(),)
    for name in tests(unittest.defaultTestLoader.discover(str(HERE), "test_*.py")):
        if word in name:
            yield name.rpartition(".")[2], "unittest", name


def run(kind: str, what, sanitize=None) -> tuple[list[str], float]:
    """What went wrong, and the seconds it took."""
    faulthandler.dump_traceback_later(LIMIT, exit=True, file=sys.__stderr__)  # a job that hangs says where
    start = time.perf_counter()
    try:
        import cases
        if kind == "cases":
            wrong = cases.run_sanitized(what, sanitize) if sanitize else cases.run_cases(what)
        elif kind == "program":
            wrong = cases.run_program(what, *[f"--sanitize={sanitize}"] * bool(sanitize))
        else:
            shown = io.StringIO()
            done = unittest.TextTestRunner(shown).run(unittest.defaultTestLoader.loadTestsFromName(what))
            wrong = [] if done.wasSuccessful() else [shown.getvalue()]
    except Exception:
        import traceback
        wrong = [traceback.format_exc()]
    finally:
        faulthandler.cancel_dump_traceback_later()
    return wrong, time.perf_counter() - start


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-j", type=int, default=min(61, os.cpu_count() or 1), help="jobs at a time")
    ap.add_argument("-k", default="", help="a part of the name of a case or of its file")
    ap.add_argument("--sanitize", nargs="?", const="address", choices=("address", "thread"), help="look at every use of memory")
    ns = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    os.chdir(HERE.parent)
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    from core.clang import cache_dir
    os.environ["KAELO_RT_CACHE"] = str(cache_dir().resolve())
    todo = list(jobs(ns.k, ns.sanitize))
    if not todo:
        ap.error("nothing has that name")
    start, failed, times = time.perf_counter(), 0, []
    with tempfile.TemporaryDirectory(prefix="kaelo-tests-", ignore_cleanup_errors=True) as tmp:
        tempfile.tempdir = tmp
        os.environ.update(TMP=tmp, TEMP=tmp, TMPDIR=tmp)
        with ProcessPoolExecutor(ns.j) as pool:
            running = {pool.submit(run, kind, what, ns.sanitize): name for name, kind, what in todo}
            for job in as_completed(running):
                wrong, seconds = job.result()
                times.append((seconds, running[job]))
                if wrong:
                    failed += 1
                    print(f"FAIL {running[job]}\n  " + "\n  ".join(wrong), flush=True)
    cases = sum(len(what) if kind == "cases" else 1 for _name, kind, what in todo)
    print(f"{cases} cases in {len(todo)} jobs, {failed} jobs failed, {time.perf_counter() - start:.0f}s; "
          "slowest: " + ", ".join(f"{name} {s:.0f}s" for s, name in sorted(times, reverse=True)[:3]))
    return int(failed > 0)


if __name__ == "__main__":
    raise SystemExit(main())
