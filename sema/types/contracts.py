"""Contract spec pass helpers: requires/ensure validation, contract_hash."""
from __future__ import annotations

import json
import re

from core.tree import EnumInit, Function, Var, canonical, canonical_json, walk
from sema.facts.analysis import find_finite_slice_params
from sema.names.prelude import of_library


def check_contract_clauses(checker, fn: Function, scopes, ens_scopes) -> tuple[str, ...]:
    """Type-check requires/ensure clauses; returns finite-slice precondition result."""
    now, given = checker.now, [p.node_id for p in fn.params]
    mutable = {decl: now.mutable[decl] for decl in given}
    now.mutable.update(dict.fromkeys(given, False))  # a contract only looks at them
    now.contract = "require"
    for clause in fn.requires:
        checker.check_expr(clause, scopes, expected="bool")
    finite_slice_params = find_finite_slice_params(checker, fn)
    now.contract = "ensure"
    for clause in fn.ensures:
        checker.check_expr(clause, ens_scopes, expected="bool")
    now.contract = ""
    now.mutable.update(mutable)
    return finite_slice_params


def written_mode(p) -> str:
    return "inout" if p.mode == "inout" else ""


def _callee(entry):
    return entry.get("callee") if hasattr(entry, "get") else entry


def _meaning(typed, tf) -> dict:
    """What else says what the clauses mean: the functions that they name, with all that these name, and the constants.
    `ensure result <= limit()` is another promise once `limit` gives another number, although it reads the same.
    Of the library only the names count: another version of Kaelo alone must not look like another contract."""
    functions, constants, todo = {}, {}, [(tf, (tf.ast.requires, tf.ast.ensures))]
    while todo:
        inside, nodes = todo.pop()
        for n in walk(nodes):
            known = inside.builtin_calls.get(n.node_id)
            if known and known.get("kind") == "constant" and isinstance(n, (Var, EnumInit)):
                constants.setdefault(_name(n), set()).add(repr(known["value"]))  # two modules may have one of this name
            taken = inside.fn_ptr_calls.get(n.node_id)
            name = taken["canonical"] if taken and taken.get("kind") == "fn_ref" else _callee(inside.method_calls.get(n.node_id) or inside.call_targets.get(n.node_id))
            other = typed.functions.get(name)
            if other is None or name in functions:
                continue
            functions[name] = None
            if not of_library(other.ast.span):
                fn = other.ast
                functions[name] = _written([[p.type for p in fn.params], fn.return_type, *map(canonical, (fn.requires, fn.body))])
                todo.append((other, (fn.requires, fn.body)))
    return {"functions": functions, "constants": {name: sorted(values) for name, values in constants.items()}}


def _name(n) -> str:
    return n.name if isinstance(n, Var) else canonical_json(n)


def _written(parts) -> str:
    """Names that the compiler makes up (`__item200000002`) are numbered anew: they change with what stands elsewhere in the file."""
    made: dict[str, str] = {}
    return re.sub(r"(?<!\w)__[a-z]+\d+\b", lambda m: made.setdefault(m[0], f"__{len(made)}"), json.dumps(parts, sort_keys=True, ensure_ascii=False))


def contract_hash(typed, tf) -> str:
    """Changes when the name, the types, the promises or what these mean do."""
    fn: Function = tf.ast
    payload = {
        "name": fn.name,
        "params": [{"mode": written_mode(p), "name": p.name, "type": p.type} for p in fn.params],
        "return_type": fn.return_type,
        "attributes": [{"name": a.name, "args": [[k, v] for k, v in a.args]} for a in fn.attributes],
        "requires": [canonical_json(c) for c in fn.requires],
        "ensures": [canonical_json(c) for c in fn.ensures],
        "uses": sorted(fn.uses or ()),
        "means": _meaning(typed, tf),
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    import hashlib  # brings all of OpenSSL
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()
