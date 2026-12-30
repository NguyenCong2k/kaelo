"""Files, folders and other programs in the interpreter: what runtime/system.c does, with the same numbers for what goes wrong."""
from __future__ import annotations

import calendar
import errno
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from core import child

NOT_THERE, DENIED, THERE_ALREADY, NO_TEXT, NOT_EMPTY, IN_USE, BAD_NAME, IS_FOLDER, DISK_FULL, REFUSED, NO_FOLDER = range(1, 12)
LONGEST = 247  # letters in the name of a folder on Windows, unless it is whole and begins with \\?\
_BY_ERRNO = {
    errno.ENOENT: NOT_THERE, errno.ENOTDIR: NO_FOLDER, errno.EACCES: DENIED, errno.EPERM: DENIED, errno.EROFS: DENIED,
    errno.EEXIST: THERE_ALREADY, errno.ENOTEMPTY: NOT_EMPTY, errno.EBUSY: IN_USE, errno.EINVAL: BAD_NAME, errno.ENAMETOOLONG: BAD_NAME,
    errno.EISDIR: IS_FOLDER, errno.ENOSPC: DISK_FULL,
}
_BY_WINERROR = {32: IN_USE, 33: IN_USE, 123: BAD_NAME, 145: NOT_EMPTY}


class Refused(Exception):
    pass


def path_of(text: bytes) -> Path:
    name = text.decode()
    if not name or "\0" in name:
        raise Refused(BAD_NAME)
    if os.name == "nt" and name[:4] not in ("\\\\?\\", "\\\\.\\"):
        whole = os.path.abspath(name)
        if len(whole) > LONGEST:
            return Path("\\\\?\\UNC\\" + whole[2:] if whole[:2] == "\\\\" else "\\\\?\\" + whole)
    return Path(name)


def text_lossy(data: bytes) -> str:
    """Each byte that cannot be read becomes U+FFFD."""
    out, i = [], 0
    while i < len(data):
        for size in range(1, 5):
            try:
                out.append(data[i:i + size].decode())
                break
            except UnicodeDecodeError:
                pass
        else:
            out.append("\ufffd")
            size = 1
        i += size
    return "".join(out)


def _read(path):
    path = path_of(path)
    if path.is_dir():
        raise Refused(IS_FOLDER)
    return path.read_bytes()


def _read_text(path):
    data = _read(path)
    try:
        return data.decode().removeprefix("\ufeff")  # some editors put this in front; it is no part of the text
    except UnicodeDecodeError:
        raise Refused(NO_TEXT) from None


def _write(path, data, mode="wb"):
    path = path_of(path)
    if path.is_dir():
        raise Refused(IS_FOLDER)
    with open(path, mode) as f:
        f.write(data)
    return 0


def _make_folder(path):
    path_of(path).mkdir(parents=True, exist_ok=True)
    return 0


def _remove(path):
    path = path_of(path)
    path.rmdir() if path.is_dir() else path.unlink()
    return 0


def _move(old, new):
    old, new = path_of(old), path_of(new)
    if not old.exists():
        raise Refused(NOT_THERE)
    if new.exists():
        raise Refused(THERE_ALREADY)
    os.rename(old, new)
    return 0


def _copy(old, new):
    old, new = path_of(old), path_of(new)
    if old.is_dir():
        raise Refused(IS_FOLDER)
    if new.exists():
        raise Refused(THERE_ALREADY)
    shutil.copyfile(old, new)
    return 0


def _size(path):
    path = path_of(path)
    if path.is_dir():
        raise Refused(IS_FOLDER)
    return path.stat().st_size


def on_the_wall(seconds) -> int:
    """These seconds since 1970, moved by what the clocks here differ from those in Greenwich at that time."""
    return calendar.timegm(time.localtime(math.floor(seconds)))


def _temp_folder(name):
    name = str(path_of(name))
    if set("/\\:") & set(name):
        raise Refused(BAD_NAME)
    return Path(tempfile.mkdtemp(prefix=name + "-", dir=os.environ.get("KAELO_TEMP"))).as_posix()


def folders_of(path) -> list[str]:
    """The folders of PATH. One whose name holds a ';' stands in quotes there, and any other may."""
    return [d.replace('"', "") for d in re.findall(r'(?:[^;"]|"[^"]*"?)+', path)]


def _run(program, words):
    name = program.decode()
    if not name or "\0" in name + "".join(words):
        raise Refused(BAD_NAME)
    if os.name == "nt":
        file = name if "." in os.path.basename(name) else name + ".exe"
        if os.path.dirname(name) or ":" in name:
            places = [file]
        else:  # never the folder we are in
            places = [os.path.join(d, file) for d in folders_of(os.environ.get("PATH", "")) if re.match(r"[/\\]|.:[/\\]", d)]
        found = next((os.path.abspath(p) for p in places if os.path.isfile(p)), None)  # whole: Windows drops the points and blanks at its end
    else:
        found = shutil.which(name)
    if found is None:
        raise Refused(NOT_THERE)
    if os.name == "nt" and found.lower().endswith((".bat", ".cmd")):
        raise Refused(DENIED)
    done = child.run([found, *words], stdin=subprocess.DEVNULL, capture_output=True)
    code = done.returncode if done.returncode >= 0 else 128 - done.returncode
    return code - (1 << 32) if code >= 1 << 31 else code, text_lossy(done.stdout), text_lossy(done.stderr)


WORK = {
    "fs_read": _read_text, "read_bytes": _read, "fs_write": _write, "write_bytes": _write, "fs_append": lambda p, d: _write(p, d, "ab"),
    "fs_list": lambda p: os.listdir(path_of(p)), "fs_make_folder": _make_folder, "fs_remove": _remove, "fs_move": _move, "fs_copy": _copy, "fs_size": _size,
    "fs_modified": lambda p: on_the_wall(path_of(p).stat().st_mtime), "fs_temp_folder": _temp_folder, "proc_run": _run,
}


def asks(op, path) -> bool:
    try:
        path = path_of(path)
        return {"fs_is_folder": path.is_dir, "fs_exists": path.exists, "fs_is_link": lambda: path.is_symlink() or path.is_junction()}[op]()
    except (OSError, Refused):
        return False


def work(op, args):
    """(whether it went well, what it made or the number of what went wrong)"""
    try:
        return True, WORK[op](*args)
    except Refused as why:
        return False, why.args[0]
    except OSError as why:
        return False, _BY_WINERROR.get(getattr(why, "winerror", None)) or _BY_ERRNO.get(why.errno, REFUSED)
