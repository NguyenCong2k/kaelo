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
import multiprocessing
import os
import sys
import tempfile
import time
import traceback
import unittest
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]
TOGETHER = 24  # cases that share one library
BATCH = 4      # unittest methods per isolated job; amortizes interpreter/module startup
LIMIT = 600    # seconds for one job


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
    grouped: dict[str, list[str]] = {}
    for name in tests(unittest.defaultTestLoader.discover(str(HERE), "test_*.py")):
        if word in name:
            grouped.setdefault(name.rsplit(".", 1)[0], []).append(name)
    for cls, methods in grouped.items():
        for start in range(0, len(methods), BATCH):
            chunk = tuple(methods[start:start + BATCH])
            short = cls.rsplit(".", 1)[1]
            label = chunk[0].rsplit(".", 1)[1] if len(chunk) == 1 else f"{short}.{chunk[0].rsplit('.', 1)[1]}+{len(chunk)}"
            yield label, "unittest", chunk


def run(kind: str, what, sanitize=None) -> tuple[list[str], float]:
    """What went wrong, and the seconds it took."""
    start = time.perf_counter()
    try:
        import cases
        if kind == "cases":
            wrong = cases.run_sanitized(what, sanitize) if sanitize else cases.run_cases(what)
        elif kind == "program":
            wrong = cases.run_program(what, *[f"--sanitize={sanitize}"] * bool(sanitize))
        else:
            shown = io.StringIO()
            loader = unittest.defaultTestLoader
            suite = loader.loadTestsFromNames(list(what)) if isinstance(what, (tuple, list)) else loader.loadTestsFromName(what)
            done = unittest.TextTestRunner(shown).run(suite)
            wrong = [] if done.wasSuccessful() else [shown.getvalue()]
    except Exception:
        wrong = [traceback.format_exc()]
    return wrong, time.perf_counter() - start


def _child(conn, kind: str, what, sanitize, limit: int) -> None:
    """One job in a process of its own; a job that hangs is stopped by its parent without breaking the others."""
    faulthandler.dump_traceback_later(limit, exit=False, file=sys.__stderr__)
    try:
        wrong, seconds = run(kind, what, sanitize)
    except BaseException:
        wrong, seconds = [traceback.format_exc()], 0.0
    finally:
        faulthandler.cancel_dump_traceback_later()
    try:
        conn.send((wrong, seconds))
    except OSError:
        pass  # the parent stopped waiting for this job
    finally:
        conn.close()


def run_isolated(kind: str, what, sanitize=None, limit: int = LIMIT) -> tuple[list[str], float]:
    """Run one job in a separate process so its timeout (or fatality) never breaks the whole pool."""
    context = multiprocessing.get_context("spawn")
    parent, child = context.Pipe(duplex=False)
    worker = context.Process(target=_child, args=(child, kind, what, sanitize, limit))
    start = time.perf_counter()
    try:
        worker.start()
    except Exception:
        parent.close(); child.close()
        return [traceback.format_exc()], time.perf_counter() - start
    child.close()
    deadline, result = start + limit + 2, None  # the child's own timer prints where it hangs before its parent ends it
    while time.perf_counter() < deadline:
        left = deadline - time.perf_counter()
        try:
            ready = parent.poll(min(left, 0.25))
        except OSError:  # the child died and its end of the pipe is gone
            break
        if ready:  # read while the child sends: a large report can fill the pipe
            try:
                result = parent.recv()
            except (EOFError, OSError):
                pass
            break
        if not worker.is_alive():
            break
    if result is None:
        worker.join(max(0.0, deadline - time.perf_counter()))
        if worker.is_alive():
            worker.terminate()
            worker.join(5)
            if worker.is_alive():
                worker.kill()
                worker.join(5)
            parent.close()
            return [f"job did not finish within {limit} seconds (see traceback above)"], time.perf_counter() - start
        try:
            if parent.poll(1):
                result = parent.recv()
        except (EOFError, OSError):
            pass
    if result is not None:
        worker.join(5)
        if worker.is_alive():
            worker.terminate()
            worker.join(5)
            if worker.is_alive():
                worker.kill()
                worker.join(5)
        parent.close()
        return result
    exitcode = worker.exitcode
    worker.join(1)
    parent.close()
    return [f"job stopped unexpectedly with exit code {exitcode}"], time.perf_counter() - start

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
        with ThreadPoolExecutor(max_workers=ns.j) as pool:
            running = {pool.submit(run_isolated, kind, what, ns.sanitize): name for name, kind, what in todo}
            for job in as_completed(running):
                try:
                    wrong, seconds = job.result()
                except Exception:
                    wrong, seconds = [traceback.format_exc()], 0.0
                times.append((seconds, running[job]))
                if wrong:
                    failed += 1
                    print(f"FAIL {running[job]}\n  " + "\n  ".join(wrong), flush=True)
    cases = sum(len(what) if kind in ("cases", "unittest") and isinstance(what, (list, tuple)) else 1 for _name, kind, what in todo)
    print(f"{cases} cases in {len(todo)} jobs, {failed} jobs failed, {time.perf_counter() - start:.0f}s; "
          "slowest: " + ", ".join(f"{name} {s:.0f}s" for s, name in sorted(times, reverse=True)[:6]))
    return int(failed > 0)


if __name__ == "__main__":
    raise SystemExit(main())
