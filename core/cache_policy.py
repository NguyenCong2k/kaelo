"""Shared cache lease, sweep, and atomic write policy for `.kaelo-cache/`."""
import os
import time

DAY = 24 * 60 * 60
KEPT = 7 * DAY
STALE_TMP = 60 * 60  # a command that was stopped leaves a temp folder: after an hour it goes, even before the daily sweep
LEASE_FILE = ".kaelo-active"
TEMP_PREFIXES = ("tmp", "kaelo-work-")


def pid_alive(pid: int) -> bool:
    """Whether a process with this id is still running; conservative on platforms where it cannot be asked."""
    if pid <= 0:
        return False
    if os.name == "nt":
        import ctypes
        kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel.OpenProcess.argtypes = [ctypes.c_ulong, ctypes.c_int, ctypes.c_ulong]
        kernel.OpenProcess.restype = ctypes.c_void_p
        kernel.GetExitCodeProcess.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_ulong)]
        kernel.GetExitCodeProcess.restype = ctypes.c_int
        kernel.CloseHandle.argtypes = [ctypes.c_void_p]
        kernel.CloseHandle.restype = ctypes.c_int
        handle = kernel.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if not handle:
            return False
        try:
            code = ctypes.c_ulong()
            return bool(kernel.GetExitCodeProcess(handle, ctypes.byref(code))) and code.value == 259  # STILL_ACTIVE
        finally:
            kernel.CloseHandle(handle)
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    except OSError:
        return False
    return True


def lease_held(path: str) -> bool:
    """A temp folder can keep a `.kaelo-active` file with the pid that owns it; a live owner protects it from age cleanup."""
    try:
        with open(os.path.join(path, LEASE_FILE), "r", encoding="ascii") as file:
            return pid_alive(int(file.read().strip()))
    except (OSError, ValueError):
        return False


def write_lease(path: str | os.PathLike) -> str:
    """Record the current PID inside `path/.kaelo-active` so `sweep()` leaves active work dirs untouched."""
    target = os.path.join(os.fspath(path), LEASE_FILE)
    with open(target, "w", encoding="ascii") as file:
        file.write(str(os.getpid()))
    return target


def clear_path(path: str) -> None:
    try:
        if os.path.isdir(path):
            import shutil
            shutil.rmtree(path)
        else:
            os.unlink(path)
    except OSError:  # somebody uses it, or it is gone already
        pass


def atomic_write_bytes(path: str | os.PathLike, data: bytes) -> bool:
    """Write `data` to `path` via a PID-scoped temp file and atomic replace; returns False on OSError."""
    target = os.fspath(path)
    tmp = f"{target}.{os.getpid()}"
    try:
        parent = os.path.dirname(target)
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(tmp, "wb") as file:
            file.write(data)
        os.replace(tmp, target)
        return True
    except OSError:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        return False


def sweep(here: str) -> None:
    """Once a day, remove expired cache entries. Temp folders left behind by a stopped command go after an hour,
    unless a live owner is recorded in their `.kaelo-active` file."""
    now, mark = time.time(), os.path.join(here, "swept")
    try:
        with os.scandir(here) as found:
            stale = [f.path for f in found
                     if f.name.startswith(TEMP_PREFIXES) and f.is_dir(follow_symlinks=False)
                     and now - f.stat().st_mtime > STALE_TMP and not lease_held(f.path)]
    except OSError:
        stale = []
    for path in stale:
        clear_path(path)
    try:
        if os.path.exists(mark) and now - os.stat(mark).st_mtime < DAY:
            return
        with open(mark, "w"), os.scandir(here) as found:
            old = [f.path for f in found if now - f.stat().st_mtime > KEPT and not lease_held(f.path)]
    except OSError:
        return
    for path in old:
        clear_path(path)
