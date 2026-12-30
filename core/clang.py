"""Where clang is, and the folder for what it made once and need not make again."""
from __future__ import annotations

import os
from pathlib import Path

from .diagnostics import Diagnostic, ErrorCode, ParseError
from .layout import TRIPLES
from .start import folder

MIN_CLANG = 22
_VERIFIED: dict[tuple[str, int], int] = {}


def _found():
    from shutil import which  # brings all kinds of archives
    return which("clang")


def ensure_llvm_path():
    """Use LLVM's standard Windows installation if no compiler is on PATH."""
    if os.name == "nt" and not _found():
        llvm = Path(os.getenv("ProgramFiles", r"C:\Program Files")) / "LLVM" / "bin"
        if (llvm / "clang.exe").is_file():
            os.environ["PATH"] = str(llvm) + os.pathsep + os.environ.get("PATH", "")


def clang_major(text: str) -> int | None:
    """Major version number from `clang --version` output, or None if unrecognized."""
    import re
    found = re.search(r"\bclang version (\d+)", text)
    return int(found.group(1)) if found else None


def _check_version(path: str) -> None:
    try:
        key = (path, os.stat(path).st_mtime_ns)
    except OSError:
        key = (path, 0)
    major = _VERIFIED.get(key)
    if major is None:
        import subprocess
        done = subprocess.run([path, "--version"], capture_output=True, text=True, encoding="utf-8", errors="replace")
        major = clang_major(done.stdout + "\n" + done.stderr)
        if major is None:
            return
        _VERIFIED[key] = major
    if major < MIN_CLANG:
        raise ParseError(Diagnostic(
            ErrorCode.E403_TOOL_MISSING,
            f"clang is version {major}, and Kaelo needs LLVM {MIN_CLANG} or later",
            suggested_fix="run 'winget install LLVM.LLVM'" if os.name == "nt" else f"install LLVM {MIN_CLANG} or later, or put its 'bin' folder first on PATH",
        ))


def clang() -> str:
    ensure_llvm_path()
    found = _found()
    if not found:
        raise ParseError(Diagnostic(ErrorCode.E403_TOOL_MISSING, "there is no clang on this computer, which turns a program into machine code",
                                    suggested_fix="run 'winget install LLVM.LLVM'" if os.name == "nt" else f"install LLVM {MIN_CLANG} or later, or add its 'bin' folder to PATH"))
    _check_version(found)
    return found


def run_clang(*args):
    """What `subprocess.run` gives back for a call of clang."""
    import subprocess
    return subprocess.run([clang(), *map(str, args)], capture_output=True, text=True, encoding="utf-8", errors="replace")


def for_target(target: str | None) -> list[str]:
    return [f"--target={TRIPLES[target]}"] if target in TRIPLES else []


def cache_dir() -> Path:
    return Path(os.environ.get("KAELO_RT_CACHE") or folder())


def digest(*parts) -> str:
    from hashlib import sha256  # brings all of OpenSSL
    path = clang()
    return sha256(repr((path, os.stat(path).st_mtime_ns, parts)).encode()).hexdigest()


def keep(path: Path, write) -> Path:
    """The file `path` of the cache. If it is missing, `write` fills another one, which then takes this name: nobody sees half a file."""
    if not path.is_file():
        import tempfile
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as folder:
            made = Path(folder) / path.name
            write(made)
            try:
                os.replace(made, path)
            except OSError:  # somebody else made it meanwhile, and uses it
                if not path.is_file():
                    raise
    return path
