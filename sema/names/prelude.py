"""The part of the standard library that is written in Kaelo: the files of std/, read as one."""
from __future__ import annotations

from functools import lru_cache
from pathlib import Path

from core.tree import replace
from syntax.kept_tree import tree

ROOT = Path(__file__).resolve().parents[2]
FOLDER = ROOT / "std"
UNIT = "$std"


def of_library(span) -> bool:
    """Does this text stand in the library? Whoever gets a message about it wants to hear of their own line, which called it."""
    return span is not None and span.file.startswith(FOLDER.name + "/")


@lru_cache(maxsize=1)
def _program():
    """Every function and struct of the library is a template, so that a program only gets those that it uses."""
    sources = [(f"{FOLDER.name}/{f.name}", f.read_text(encoding="utf-8")) for f in sorted(FOLDER.glob("*.klo"))]
    return tree("library.tree", repr(sources), lambda: _parsed(sources), "sema")


def _parsed(sources):
    from syntax.parser import parse_library
    program = parse_library(sources)
    declared = {**program.generics.declared, **{x.name: x for x in (*program.structs, *program.functions)}}
    methods = {**program.generics.methods, **{i.target: i for i in program.impls}}
    return replace(program, functions=(), structs=(), impls=(), generics=replace(program.generics, declared=declared, methods=methods))


def prelude_unit():
    from syntax.modules import ModuleUnit
    program = _program()
    own = replace(program, generics=replace(program.generics, declared=dict(program.generics.declared)))
    return ModuleUnit(unit_id=UNIT, module_name="std", path=str(FOLDER), stem="std", is_root=False, imports=(), program=own)
