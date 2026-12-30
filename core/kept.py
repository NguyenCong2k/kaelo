"""What Kaelo has worked out about a source and need not work out again: the tree of a file, what `check` found. Each is one file in
`.kaelo-cache/` that begins with a digest of all that it was made from; if that is not what it is now, nothing is there."""
from __future__ import annotations

import os
import sys
from functools import cache

from .clang import cache_dir

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def digest(*parts) -> bytes:
    from _blake2 import blake2b  # `hashlib` brings all of OpenSSL
    return blake2b(repr(parts).encode("utf-8", "surrogatepass"), digest_size=16).digest()


@cache
def compiler(*folders) -> bytes:
    """These parts of the compiler, and this Python."""
    found, todo = [], [os.path.join(ROOT, name) for name in folders]
    while todo:
        with os.scandir(todo.pop()) as files:
            for f in files:
                if f.name.endswith((".py", ".klo")):
                    found.append((f.path, f.stat().st_mtime_ns, f.stat().st_size))
                elif f.name != "__pycache__" and f.is_dir():
                    todo.append(f.path)
    return digest(sys.version, sorted(found))


def load(name: str, made_from: bytes) -> bytes | None:
    try:
        data = (cache_dir() / name).read_bytes()
    except OSError:
        return None
    return data[len(made_from):] if data.startswith(made_from) else None


def save(name: str, made_from: bytes, data: bytes):
    place = cache_dir() / name
    new = place.with_suffix(f".{os.getpid()}")
    try:
        place.parent.mkdir(parents=True, exist_ok=True)
        new.write_bytes(made_from + data)
        os.replace(new, place)
    except OSError:  # nothing can be written here, or another Kaelo reads the old one: then the next one writes it
        new.unlink(missing_ok=True)
