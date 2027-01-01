"""Checks a program: names, types, ownership, contracts."""
from __future__ import annotations

from core.diagnostics import Diagnostic
from core.ops import assert_builtin_kinds
from sema.names.namespace import MoreValues, Namespace
from sema.common import AttributePolicy, TypedFunction, TypedProgram, int_bits, int_range, is_unsigned, wrap_int
from sema.owners.ownership import check_ref_escape_types, run_ownership
from sema.types.checker import Checker
from syntax import display


def in_words(diags, ns) -> list[Diagnostic]:
    return [display.in_words(d, ns.as_written) for d in diags]


def check_program(program, attribute_policy: AttributePolicy | None = None, memory=None) -> tuple[TypedProgram | None, list[Diagnostic]]:
    """`memory`: see sema/facts/memory.py. The bodies of functions that it knows are then missing in what comes back.
    `attribute_policy`: the extension registry's single attribute authority (names, validators, semantic flags);
    sema itself knows no extension attribute names."""
    more = []
    policy = attribute_policy or AttributePolicy()
    while True:
        try:
            typed, wrong = _checked(program, Namespace(program, more), policy, memory)
        except MoreValues as found:
            more.append(found.args)
            continue
        if memory and (wrong or memory.outdated(typed)):
            memory = None
            continue
        return typed, wrong


def _checked(program, ns, attribute_policy, memory):
    if ns.diagnostics:
        return None, ns.diagnostics
    # E208: borrowed Slice fields in struct/enum declarations are rejected early.
    ref_diags = check_ref_escape_types(ns)
    if ref_diags:
        return None, in_words(ref_diags, ns)
    checker = Checker(program, ns, attribute_policy=attribute_policy, memory=memory)
    typed, diags = checker.check()
    if diags or typed is None:
        return None, list({(d.code, d.message, d.span): d for d in reversed(in_words(diags, ns))}.values())[::-1]  # a generic function may say it twice
    own_diags = run_ownership(typed, ns)
    if own_diags:
        return None, in_words(own_diags, ns)
    from sema.types.contracts import fill_contract_hashes
    fill_contract_hashes(typed)
    assert_builtin_kinds(typed)
    typed.seal()
    return typed, []
