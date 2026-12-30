"""Reading a source takes ten times as long as reading its tree, and most files of a program do not change from one time to the next."""
from __future__ import annotations

import io
import pickle

import core.tree
from core import kept
from core.diagnostics import Span
from core.templates import Templates


class _Reader(pickle.Unpickler):
    """Reads trees and nothing else: whatever stands in the file, no code of it runs."""
    def find_class(self, module, name):
        found = {"Span": Span, "Templates": Templates}.get(name) or getattr(core.tree, name, None)
        if isinstance(found, type) and (found in (Span, Templates) or issubclass(found, core.tree.Node)):
            return found
        raise pickle.UnpicklingError(name)


def tree(name: str, source: str, parse, *parts) -> core.tree.Program:
    """What `parse()` makes of `source`, from the file `name` of the cache if it is there. `parts`: folders of the compiler that have a say."""
    made_from = kept.digest(kept.compiler("core", "syntax", *parts), source)
    data = kept.load(name, made_from)
    if data is not None:
        try:
            return _Reader(io.BytesIO(data)).load()
        except Exception:  # not whole
            pass
    program = parse()
    kept.save(name, made_from, pickle.dumps(program, -1))
    return program
