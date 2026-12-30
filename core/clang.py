"""Where clang is, and the folder for what it made once and need not make again."""
from __future__ import annotations

import os
from pathlib import Path

from .diagnostics import Diagnostic, ErrorCode, ParseError
from .layout import TRIPLES
from .start import folder


def _found():
    from shutil import which  # brings all kinds of archives
    return which("clang")


def ensure_llvm_path():
    """Use LLVM's standard Windows installation if no compiler is on PATH."""
    if os.name == "nt" and not _found():
        llvm = Path(os.getenv("ProgramFiles", r"C:\Program Files")) / "LLVM" / "bin"
        if (llvm / "clang.exe").is_file():
            os.environ["PATH"] = str(llvm) + os.pathsep + os.environ.get("PATH", "")


def clang() -> str:
    ensure_llvm_path()
    found = _found()
    if not found:
        raise ParseError(Diagnostic(ErrorCode.E403_TOOL_MISSING, "there is no clang on this computer, which turns a program into machine code",
                                    suggested_fix="run 'winget install LLVM.LLVM'" if os.name == "nt" else "install LLVM, or add its 'bin' folder to PATH"))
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
