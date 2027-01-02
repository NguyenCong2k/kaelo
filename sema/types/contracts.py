"""Contract spec pass helpers: requires/ensure validation, contract_hash."""
from __future__ import annotations

import hashlib
import json

from core.tree import Call, EnumInit, Function, MethodCall, StructLit, Var, canonical_json, walk
from core.types import type_node
from core.diagnostics import ErrorCode
from sema.facts.analysis import find_finite_slice_params
from sema.names.namespace import ResolutionError


def check_contract_clauses(checker, fn: Function, scopes, ens_scopes) -> tuple[str, ...]:
    """Type-check requires/ensure clauses; returns finite-slice precondition result."""
    now, given = checker.now, [p.node_id for p in fn.params]
    mutable = {decl: now.mutable[decl] for decl in given}
    now.mutable.update(dict.fromkeys(given, False))  # a contract only looks at them
    now.contract = "require"
    for clause in fn.requires:
        got = checker.check_expr(clause, scopes, expected="bool")
        if got != "bool":
            checker.error(ErrorCode.E207_NON_BOOL_CONDITION,
                          f"'require' needs a bool, got {got}", clause)
    finite_slice_params = find_finite_slice_params(checker, fn)
    now.contract = "ensure"
    for clause in fn.ensures:
        got = checker.check_expr(clause, ens_scopes, expected="bool")
        if got != "bool":
            checker.error(ErrorCode.E207_NON_BOOL_CONDITION,
                          f"'ensure' needs a bool, got {got}", clause)
    now.contract = ""
    now.mutable.update(mutable)
    return finite_slice_params


def written_mode(p) -> str:
    return "inout" if p.mode == "inout" else ""


def _sha(payload) -> str:
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()


class _ContractDependencies:
    """Digests of the entities a contract can refer to: constants, functions and named types."""

    def __init__(self, typed):
        self.typed = typed
        self.ns = typed.namespace
        self._function_nodes = {}
        self._function_modules = {}
        self._methods_by_name: dict[str, list[str]] = {}
        self._type_nodes = {}
        try:
            for sym in self.ns.function_symbols.values():
                self._function_nodes[sym.canonical] = sym.node
                self._function_modules[sym.canonical] = sym.module_id
            for sym in self.ns.method_symbols.values():
                self._function_nodes[sym.canonical] = sym.node
                self._function_modules[sym.canonical] = sym.module_id
                self._methods_by_name.setdefault(sym.raw, []).append(sym.canonical)
            for sym in self.ns.type_symbols.values():
                if getattr(sym, "node", None) is not None:
                    self._type_nodes[sym.canonical] = sym.node
            prefixes = getattr(self.ns, "prefixes", {})
            for unit in self.ns.units:
                for name, decl in unit.program.generics.declared.items():
                    if isinstance(decl, Function):
                        canonical = prefixes.get(unit.unit_id, "") + name
                        self._function_nodes.setdefault(canonical, decl)
                        self._function_modules.setdefault(canonical, unit.unit_id)
        except (AttributeError, KeyError, TypeError):
            pass
        self._func_cache: dict[str, str] = {}
        self._type_cache: dict[str, str] = {}
        self._const_cache: dict[tuple, str] = {}
        self._visiting: set[str] = set()

    def _find_function_node(self, canonical: str):
        node = self._function_nodes.get(canonical)
        if node is not None:
            return node
        tf = self.typed.functions.get(canonical)
        if tf is None:
            return None
        if not tf.before:
            return tf.ast
        for unit in self.ns.units:
            for decl in unit.program.generics.declared.values():
                if isinstance(decl, Function) and decl.name == tf.ast.name:
                    return decl
        return tf.ast

    def function_digest(self, canonical: str | None) -> str:
        if not canonical:
            return _sha({"missing": canonical})
        if canonical in self._func_cache:
            return self._func_cache[canonical]
        if canonical in self._visiting:
            return _sha({"cycle": canonical})
        self._visiting.add(canonical)
        tf = self.typed.functions.get(canonical)
        node = self._find_function_node(canonical)
        module_id = tf.module_id if tf is not None else self._function_modules.get(canonical)
        if node is not None and module_id:
            own, deps = canonical_json(node), self.plain_ast_deps(module_id, node)
        else:
            own = canonical_json(node) if node is not None else (tf.signature_text if tf is not None else canonical)
            deps = set()
        result = _sha({"name": canonical, "ast": own, "deps": sorted(deps)})
        self._visiting.discard(canonical)
        self._func_cache[canonical] = result
        return result

    def _constant_key(self, module_id: str, node):
        try:
            return self.ns.constants.key(module_id, node)
        except (KeyError, AttributeError, TypeError, ValueError, ResolutionError):
            return None

    def _scope(self, module_id: str) -> str:
        """Stable name for a module in a hash: the root module is '<self>', not the file stem."""
        try:
            if module_id == self.ns.root_unit.unit_id:
                return "<self>"
            return self.ns.module_label(module_id) or module_id
        except (AttributeError, KeyError):
            return module_id

    def const_digest(self, key) -> str:
        if key in self._const_cache:
            return self._const_cache[key]
        decl = self.ns.constants.decls.get(key)
        try:
            typ, value = self.ns.constants.get(key)
            computed = [typ, repr(value)]
        except (KeyError, AttributeError, TypeError, ValueError, ResolutionError):
            computed = None
        result = _sha({"key": [self._scope(key[0]), key[1]],
                       "decl": canonical_json(decl) if decl is not None else None,
                       "value": computed})
        self._const_cache[key] = result
        return result

    def type_digest(self, typ: str | None) -> str:
        if not typ:
            return _sha({"type": typ})
        if typ in self._type_cache:
            return self._type_cache[typ]
        seen: set[str] = set()
        parts = []
        todo = [typ]
        while todo:
            t = todo.pop()
            if not t or t in seen:
                continue
            seen.add(t)
            node = self._type_nodes.get(t)
            if node is not None:
                parts.append([t, canonical_json(node)])
            elif t in self.typed.structs:
                fields = [[n, ft] for n, ft in self.typed.structs[t]]
                parts.append([t, json.dumps(fields, sort_keys=True)])
            elif t in self.typed.enums:
                variants = [[n, list(ps)] for n, ps in self.typed.enums[t]]
                parts.append([t, json.dumps(variants, sort_keys=True)])
            else:
                parts.append([t, None])
            if t in self.typed.structs:
                for _n, ft in self.typed.structs[t]:
                    todo.append(ft)
            if t in self.typed.enums:
                for _n, payload in self.typed.enums[t]:
                    todo.extend(payload)
            try:
                todo.extend(str(arg) for arg in type_node(t).args)
            except (ValueError, TypeError, AttributeError):
                pass
        result = _sha({"type": typ, "parts": sorted(parts, key=lambda item: str(item[0]))})
        self._type_cache[typ] = result
        return result

    def _template_deps(self, module_id: str, name: str) -> set[str]:
        try:
            found = self.ns.template(module_id, name)
        except ResolutionError:
            return set()
        if found is None:
            return set()
        unit_id, raw = found
        canonical = getattr(self.ns, "prefixes", {}).get(unit_id, "") + raw
        return {"fn:" + self.function_digest(canonical)} if canonical in self._function_nodes else set()

    def _plain_call_deps(self, module_id: str, node: Call) -> set[str]:
        try:
            resolved = self.ns.resolve_call(module_id, node.name, node)
        except ResolutionError:
            resolved = None
        if resolved and resolved[0] == "function":
            return {"fn:" + self.function_digest(resolved[1])}
        if resolved and resolved[0] == "enum":
            return {"type:" + self.type_digest(resolved[1])}
        return self._template_deps(module_id, node.name)

    def plain_ast_deps(self, module_id: str, root) -> set[str]:
        """Dependencies of a default expression or a cached function body from source names."""
        deps: set[str] = set()
        for node in walk(root):
            if isinstance(node, Var):
                key = self._constant_key(module_id, node)
                if key is not None:
                    deps.add("const:" + self.const_digest(key))
                else:
                    try:
                        sym = self.ns.resolve_function(module_id, node.name)
                        deps.add("fn:" + self.function_digest(sym.canonical))
                    except ResolutionError:
                        deps.update(self._template_deps(module_id, node.name))
            elif isinstance(node, Call):
                key = self._constant_key(module_id, node)
                if key is not None:
                    deps.add("const:" + self.const_digest(key))
                else:
                    deps.update(self._plain_call_deps(module_id, node))
            elif isinstance(node, (StructLit, EnumInit)):
                name = getattr(node, "name", None) or getattr(node, "enum_name", None)
                if name:
                    try:
                        deps.add("type:" + self.type_digest(self.ns.resolve_type(module_id, name, node)))
                    except ResolutionError:
                        pass
            elif isinstance(node, MethodCall):
                for callee in self._methods_by_name.get(node.name, ()):
                    deps.add("fn:" + self.function_digest(callee))
        return deps

    def collect_tf_deps(self, tf, roots) -> set[str]:
        deps: set[str] = set()
        for p in tf.ast.params:
            deps.add("type:" + self.type_digest(tf.param_types.get(p.node_id, p.type)))
        if tf.ast.return_type:
            deps.add("type:" + self.type_digest(tf.ast.return_type))
        for root in roots:
            for node in walk(root):
                nid = node.node_id
                typ = tf.expr_types.get(nid)
                if typ:
                    deps.add("type:" + self.type_digest(typ))
                bi = tf.builtin_calls.get(nid)
                if bi and bi.get("kind") == "constant":
                    deps.add("const_value:" + json.dumps(
                        {"name": getattr(node, "name", None), "type": typ, "value": repr(bi.get("value"))},
                        sort_keys=True))
                if isinstance(node, Var):
                    if tf.resolved.get(nid) is None:
                        key = self._constant_key(tf.module_id, node)
                        if key is not None:
                            deps.add("const:" + self.const_digest(key))
                        fp = tf.fn_ptr_calls.get(nid)
                        if fp and fp.get("kind") == "fn_ref":
                            deps.add("fn:" + self.function_digest(fp.get("canonical")))
                elif isinstance(node, Call):
                    callee = tf.call_targets.get(nid)
                    if callee:
                        deps.add("fn:" + self.function_digest(callee))
                    elif not tf.builtin_calls.get(nid):
                        key = self._constant_key(tf.module_id, node)
                        if key is not None:
                            deps.add("const:" + self.const_digest(key))
                        else:
                            deps.update(self._plain_call_deps(tf.module_id, node))
                elif isinstance(node, MethodCall):
                    info = tf.method_calls.get(nid)
                    if info and info.get("callee"):
                        deps.add("fn:" + self.function_digest(info["callee"]))
        return deps


def compute_contract_hash(fn: Function, dependencies=()) -> str:
    payload = {
        "name": fn.name,
        "params": [{"mode": written_mode(p), "name": p.name, "type": p.type,
                    "default": canonical_json(p.default) if p.default is not None else None} for p in fn.params],
        "return_type": fn.return_type,
        "attributes": [{"name": a.name, "args": [[k, v] for k, v in a.args]} for a in fn.attributes],
        "requires": [canonical_json(c) for c in fn.requires],
        "ensures": [canonical_json(c) for c in fn.ensures],
        "uses": sorted(fn.uses or ()),
        "dependencies": list(dependencies),
    }
    return _sha(payload)


def fill_contract_hashes(typed) -> None:
    """Compute dependency-aware contract hashes before sealing the checked program."""
    ns = getattr(typed, "namespace", None)
    if ns is None:
        return
    from sema.names.prelude import of_library
    ctx = _ContractDependencies(typed)
    for tf in typed.functions.values():
        if of_library(tf.ast.span):
            continue
        deps: set[str] = set()
        for p in tf.ast.params:
            if p.default is not None:
                deps.update(ctx.plain_ast_deps(tf.module_id, p.default))
        deps.update(ctx.collect_tf_deps(tf, [*tf.ast.requires, *tf.ast.ensures]))
        tf.contract_hash_value = compute_contract_hash(tf.ast, sorted(deps))
