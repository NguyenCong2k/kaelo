"""Compiles runtime.c once for each target and keeps the result: an object, and its declarations as LLVM text."""
from __future__ import annotations

from contextlib import contextmanager
import errno
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from core.cache_policy import write_lease
from core.clang import cache_dir, clang as find_clang

SOURCE = Path(__file__).with_name("runtime.c")


def _powers():
    """The first 128 bits of 10^-342 ... 10^324, for runtime/decimal.c."""
    for k in range(-342, 325):
        n, d = 10 ** max(k, 0), 10 ** max(-k, 0)
        by = 128 - n.bit_length() + d.bit_length()
        v = (n << by) // d if by >= 0 else (n >> -by) // d
        v >>= v.bit_length() - 128
        yield f"{{0x{v >> 64:x}ULL,0x{v & (1 << 64) - 1:x}ULL}},"


@contextmanager
def _build_lock(path):
    # Serialize cold builds of this key only. The OS releases locks on exit.
    with path.open("a+b") as lock:
        lock.seek(0)
        if os.name == "nt":
            import msvcrt
            while True:
                try:
                    msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
                    break
                except OSError as exc:  # it gives up after ten seconds; the other build may take longer
                    if exc.errno != errno.EDEADLK:
                        raise
        else:
            import fcntl
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        yield


def can_lto(target):
    """Small runtime calls (push_str, map lookups) are inlined at link time."""
    return "-fuse-ld=lld" in linker_flags(target)


def linker_flags(target):
    """Windows gives a program 1 MB of stack where the others give 8: the same recursion must work everywhere. /Brepro: no time of day in
    the file, so the same source always gives the same bytes."""
    return [] if target != "win64" else ["-Wl,/STACK:8388608", "-Wl,/Brepro", *["-fuse-ld=lld"] * bool(shutil.which("lld-link"))]


def _declarations(ir):
    # Preserve the calling convention for narrow C arguments. Strip optimizer-only
    # attributes (including ranges with nested parentheses) and local SSA names.
    for line in ir.splitlines():
        if not line.startswith("define ") or line.startswith(("define internal ", "define private ")):
            continue
        prefix, rest = line.split("@", 1)
        name, raw = rest.split("(", 1)
        result = prefix.split()[-1]
        args = []
        depth = 0
        flat = []
        for ch in raw:
            if ch == "(":
                depth += 1
            elif ch == ")":
                if not depth:
                    break
                depth -= 1
            elif not depth:
                flat.append(ch)
        for arg in "".join(flat).split(","):
            if not arg.strip():
                continue
            args.append(" ".join([arg.split()[0], *re.findall(r"\b(?:zeroext|signext)\b", arg)]))
        yield f"declare {result} @{name}({', '.join(args)})"


def cached_runtime(typed, config=None):
    cfg = config or typed.build
    clang = find_clang()
    src = SOURCE
    flags = [*cfg.clang_flags, "-ffreestanding", *["-g0"] * (cfg.sanitize != "thread"),  # it says where the threads meet
             "-O0" if cfg.profile == "debug" else "-O3"]
    if cfg.target != "win64":
        flags.append("-fPIC")
    # Each thread keeps freed strings for itself. The threads of a host that loads a library may end
    # any time, and what they keep would be lost.
    if not cfg.heap_stats and cfg.emit_exe:
        flags.append("-DKAELO_FAST_HEAP")
    lto = ["-flto"] if cfg.lto else []
    key = (clang, os.stat(clang).st_mtime_ns, flags, cfg.target, cfg.heap_stats, lto, 6)
    digest = sha256(b"".join(p.read_bytes() for p in (*sorted(src.parent.glob("*.c")), Path(__file__))) + repr(key).encode()).hexdigest()
    root = cache_dir()
    obj = root / ("runtime_" + digest + ".obj")
    decl = obj.with_suffix(".ll")
    if not (obj.is_file() and decl.is_file()):
        root.mkdir(parents=True, exist_ok=True)
        with _build_lock(obj.with_suffix(".lock")), tempfile.TemporaryDirectory(prefix="kaelo-work-", dir=root) as td:
            if obj.is_file() and decl.is_file():
                typed.runtime_object = str(obj)
                return decl.read_text(encoding="utf-8")
            tmp = Path(td)
            # Not matched by the one-hour `tmp*` sweep; the lease also documents the owner for any cleanup tool.
            write_lease(tmp)
            def compile_file(*args):
                p = subprocess.run([clang, *flags, *args], capture_output=True, text=True)
                if p.returncode:
                    raise ValueError(p.stderr)
                return p.stdout
            (tmp / "powers.h").write_text("\n".join(_powers()), encoding="utf-8")
            ir = compile_file(f"-I{tmp}", "-S", "-emit-llvm", str(src), "-o", "-")
            if cfg.target == "win64":
                ir = re.sub(r"(?m)^define dso_local (.*?@kaelort_(?:threads_spawned|handles_closed|pool_shutdown)\()",
                            r"define dllexport \1", ir)
            if lto:
                # LLVM never inlines a no-builtins function into ordinary code.
                ir = ir.replace(' "no-builtins"', "")
            (tmp / "rt.ll").write_text(ir, encoding="utf-8")
            if "-Xclang" in flags:  # it is there already: see RACES in tools/build.py
                del flags[(at := flags.index("-Xclang")):at + 2]
            compile_file(*lto, *["-fno-sanitize=all"] * bool(cfg.sanitize), "-c", str(tmp / "rt.ll"), "-o", str(tmp / obj.name))
            cpu = re.search(r'"target-cpu".*?(?= })', ir)
            lines = [f"; cpu {cpu[0] if cpu else ''}", *_declarations(ir)]
            (tmp / decl.name).write_text("\n".join(lines), encoding="utf-8")
            for dest in (obj, decl):
                # Publish completed files only. Another process may win the race.
                try:
                    os.link(tmp / dest.name, dest)
                except FileExistsError:
                    pass
                except OSError:
                    if not dest.exists():
                        os.replace(tmp / dest.name, dest)
    typed.runtime_object = str(obj)
    return decl.read_text(encoding="utf-8")
