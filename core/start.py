"""Kaelo is ready in half the time when the Python code of all its files comes out of one file: opening 170 of them took longer than
the work that most commands have to do. That file is `.kaelo-cache/start_*.bin`; nobody has to know about it, or to throw it away:
a source that has changed is read again, and what a command loads for the first time is added when it is done."""
import marshal
import os
import sys
import time
from functools import cache

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PYTHON = os.path.dirname(os.__file__)
DAY = 24 * 60 * 60
KEPT = 7 * DAY
STALE_TMP = 60 * 60  # a command that was stopped leaves a `tmp...` folder: after an hour it goes, even before the daily sweep
Spec = type(sys.__spec__)


@cache
def folder() -> str:
    """Where Kaelo may keep what it made: next to the compiler, or at the user's if it is installed or that place is read-only. Never where others can write."""
    here = os.path.join(ROOT, ".kaelo-cache")
    probe = os.path.join(here, f"probe{os.getpid()}")
    try:
        if "site-packages" in ROOT:  # 'pip uninstall' would leave it behind
            raise OSError
        os.makedirs(here, exist_ok=True)
        os.close(os.open(probe, os.O_CREAT | os.O_WRONLY))
        os.unlink(probe)
        return here
    except OSError:
        return os.path.join(os.environ.get("LOCALAPPDATA" if os.name == "nt" else "XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "kaelo")


class Modules:
    """Finds modules in the one file, for `sys.meta_path`."""
    def __init__(self, path: str):
        self.folder = os.path.dirname(path)
        self.path, self.table, self.code = path, {}, b""  # module -> (start, end, its source, is it a package?, `made_from` of the source)
        self.before = set(sys.modules)  # too early for this file
        self.folders = {}  # folder -> {file: (when it was written, how long it is)}: one question for all of them
        try:
            with open(path, "rb") as file:
                data = file.read()
            size = 8 + int.from_bytes(data[:8], "little")
            places, length, table = marshal.loads(data[8:size])
            if places == (ROOT, PYTHON) and len(data) == size + length:  # whole, and not of a folder that this one is a copy of
                self.table, self.code = table, memoryview(data)[size:]
        except (OSError, EOFError, ValueError, TypeError):
            pass

    def made_from(self, source: str):
        """What changes when somebody writes to this source. Those of Python itself only change with its version."""
        if not source.startswith(ROOT):
            return None
        here, name = os.path.split(source)
        if here not in self.folders:
            with os.scandir(here) as files:
                self.folders[here] = {f.name: (f.stat().st_mtime_ns, f.stat().st_size) for f in files if f.name.endswith(".py")}
        return self.folders[here].get(name, 0)

    def find_spec(self, name, path=None, target=None):
        if name not in self.table:
            return None
        source, package, made_from = self.table[name][2:]
        if self.made_from(source) != made_from:
            return None
        spec = Spec(name, self, origin=source, is_package=package)
        spec.has_location = True
        if package:
            spec.submodule_search_locations = [os.path.dirname(source)]
        return spec

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        start, end = self.table[module.__spec__.name][:2]
        exec(marshal.loads(self.code[start:end]), module.__dict__)

    def keep(self):
        """Add what was loaded from other files."""
        new = []
        for name in sys.modules.keys() - self.before:
            spec = getattr(sys.modules[name], "__spec__", None)
            source = getattr(spec, "origin", None) or ""
            if source.endswith(".py") and spec.name == name and spec.loader is not self and hasattr(spec.loader, "get_code") \
                    and (source.startswith(ROOT) or source.startswith(PYTHON) and "site-packages" not in source):
                new.append((name, source, spec))
        if not new:
            return
        table, parts, size = {}, [], 0
        try:
            self.folders.clear()
            now = {source: self.made_from(source) for _name, source, _spec in new}  # before it is read: whoever writes to it later is noticed
            found = [(name, marshal.dumps(spec.loader.get_code(name)), source, bool(spec.submodule_search_locations), now[source])
                     for name, source, spec in new]
            found += [(name, self.code[at[0]:at[1]], *at[2:]) for name, at in self.table.items() if name not in sys.modules or sys.modules[name].__spec__.loader is self]
            for name, code, *rest in found:
                table[name] = size, size + len(code), *rest
                parts.append(code)
                size += len(code)
            head, part = marshal.dumps(((ROOT, PYTHON), size, table)), f"{self.path}.{os.getpid()}"
            with open(part, "wb") as file:
                file.write(len(head).to_bytes(8, "little") + head + b"".join(parts))
            try:
                os.replace(part, self.path)
            except OSError:  # another Kaelo reads the old one: then the next one writes it
                os.unlink(part)
        except (OSError, SyntaxError):  # nothing can be written here, or somebody is writing a source right now
            pass


def _pid_alive(pid: int) -> bool:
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


def _lease_held(path: str) -> bool:
    """A temp folder can keep a `.kaelo-active` file with the pid that owns it; a live owner protects it from age cleanup."""
    try:
        with open(os.path.join(path, ".kaelo-active"), "r", encoding="ascii") as file:
            return _pid_alive(int(file.read().strip()))
    except (OSError, ValueError):
        return False


def _clear(path: str) -> None:
    try:
        if os.path.isdir(path):
            import shutil
            shutil.rmtree(path)
        else:
            os.unlink(path)
    except OSError:  # somebody uses it, or it is gone already
        pass


def sweep(here: str):
    """Once a day, whatever was made too long ago goes away: most of it was made from a source that looks different by now. If somebody
    needs one of these again, it is made again. Temp folders left behind by a command that was stopped go after an hour, unless a
    live owner is recorded in their `.kaelo-active` file."""
    now, mark = time.time(), os.path.join(here, "swept")
    try:
        with os.scandir(here) as found:
            stale = [f.path for f in found
                     if f.name.startswith(("tmp", "kaelo-work-")) and f.is_dir(follow_symlinks=False)
                     and now - f.stat().st_mtime > STALE_TMP and not _lease_held(f.path)]
    except OSError:
        stale = []
    for path in stale:
        _clear(path)
    try:
        if os.path.exists(mark) and now - os.stat(mark).st_mtime < DAY:
            return
        with open(mark, "w"), os.scandir(here) as found:
            old = [f.path for f in found if now - f.stat().st_mtime > KEPT and not _lease_held(f.path)]
    except OSError:
        return
    for path in old:
        _clear(path)


def modules() -> Modules:
    """Everything that is loaded from now on comes from the one file if it is there."""
    sys.dont_write_bytecode = True  # no __pycache__ among the sources
    found = Modules(os.path.join(folder(), f"start_{sys.implementation.cache_tag}_{sys.hexversion:x}{sys.flags.optimize}.bin"))
    sys.meta_path.insert(0, found)
    return found
