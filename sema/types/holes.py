"""`???`: a value that is not written yet. A program with holes can be checked and run, and stops where it meets one."""
from __future__ import annotations

from dataclasses import dataclass

from core.diagnostics import ErrorCode
from core.tree import HOLE, Call, render, walk
from syntax.display import readable


@dataclass
class Hole:
    span: object
    function: str
    wants: str | None      # the type; None while nothing says it
    names: list            # (name, type, may it be changed, its declaration), the innermost first
    require: tuple = ()
    ensure: tuple = ()
    gone: frozenset = frozenset()  # declarations whose value was given away before; sema/owners/ownership.py writes this

    def to_dict(self, typed) -> dict:
        there = [(n, t, m) for n, t, m, decl in self.names if decl not in self.gone]
        return {"line": self.span.line, "column": self.span.col, "function": self.function,
                "wants": None if self.wants is None else "nothing" if self.wants == "void" else readable(self.wants),
                "names": [{"name": n, "type": readable(t), "mut": m} for n, t, m in there],
                "fits": [n for n, t, _ in there if _fits(t, self.wants)] + [
                    f"{f.ast.name}({', '.join(p.name for p in f.ast.params)})" for f in typed.functions.values()
                    if self.wants not in (None, "void") and _fits(f.ast.return_type, self.wants) and "$" not in f.module_id
                    and not f.is_method and not f.ast.name.startswith("__") and f.ast.name != self.function],
                "require": list(self.require), "ensure": list(self.ensure)}


def _fits(have, want) -> bool:
    own = {"Str": "String"}
    return have is not None and want is not None and own.get(have, have) == own.get(want, want)


def check_hole(c, e, scopes, wants) -> str:
    if c.now.contract:
        c.error(ErrorCode.E215_IMPURE_CONTRACT, "a contract cannot have a part that is not written", e, suggested_fix="leave this clause out for now")
    fn = c.tf.ast
    seen = {}
    for scope in reversed(scopes.stack):
        for v in reversed(scope.values()):
            if v.name[:2] != "__" and "$" not in v.name and "?" not in v.type:
                seen.setdefault(v.name, (v.name, v.type, v.mutable, v.decl_id))
    c.tf.holes[e.node_id] = Hole(e.span, fn.name, wants, list(seen.values()), tuple(map(render, fn.requires)), tuple(map(render, fn.ensures)))
    c.tf.builtin_calls[e.node_id] = {"kind": "lib_hole"}
    return c._store(e, wants or "?")


def holes_of(typed, program) -> list[dict]:
    """Every hole once: also of a function that is made for several types, or for none."""
    found = {}
    for e in walk((program, *program.generics.declared.values(), *program.generics.methods.values())):
        if isinstance(e, Call) and e.name == HOLE:
            found[e.span.file, e.span.line, e.span.col] = {"line": e.span.line, "column": e.span.col, "function": None, "wants": None, "names": [],
                                                           "fits": [], "require": [], "ensure": []}
    for tf in typed.functions.values():
        for hole in tf.holes.values():
            at = (hole.span.file, hole.span.line, hole.span.col)
            if at in found and found[at]["function"] is None:
                found[at] = hole.to_dict(typed)
    return [found[k] for k in sorted(found, key=lambda k: (str(k[0]), *k[1:]))]
