"""Checks a program: names, types, ownership, contracts."""
from __future__ import annotations

from core.diagnostics import Diagnostic
from sema.names.namespace import MoreValues, Namespace
from sema.common import TypedFunction, TypedProgram, int_bits, int_range, is_unsigned, wrap_int
from sema.owners.ownership import check_ref_escape_types, run_ownership
from sema.types.checker import Checker
from syntax import display


def in_words(diags, ns) -> list[Diagnostic]:
    return [display.in_words(d, ns.as_written) for d in diags]


def check_program(program, extra_attributes: set[str] | None = None, memory=None,
                  attribute_flags: dict[str, frozenset[str]] | None = None) -> tuple[TypedProgram | None, list[Diagnostic]]:
    """`memory`: see sema/facts/memory.py. The bodies of functions that it knows are then missing in what comes back.
    `attribute_flags`: semantic flags each registered extension assigns to its own attributes (no attribute names in sema)."""
    more = []
    while True:
        try:
            typed, wrong = _checked(program, Namespace(program, more), extra_attributes, memory, attribute_flags)
        except MoreValues as found:
            more.append(found.args)
            continue
        if memory and (wrong or memory.outdated(typed)):
            memory = None
            continue
        return typed, wrong


def _checked(program, ns, extra_attributes, memory, attribute_flags=None):
    if ns.diagnostics:
        return None, ns.diagnostics
    # E208: borrowed Slice fields in struct/enum declarations are rejected early.
    ref_diags = check_ref_escape_types(ns)
    if ref_diags:
        return None, in_words(ref_diags, ns)
    checker = Checker(program, ns, extra_attributes=extra_attributes, memory=memory, attribute_flags=attribute_flags)
    typed, diags = checker.check()
    if diags or typed is None:
        return None, list({(d.code, d.message, d.span): d for d in reversed(in_words(diags, ns))}.values())[::-1]  # a generic function may say it twice
    own_diags = run_ownership(typed, ns)
    if own_diags:
        return None, in_words(own_diags, ns)
    return typed, []
