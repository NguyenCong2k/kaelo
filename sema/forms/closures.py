"""Closures with a name, and closures that use variables around them.

A closure has no value of its own at run time. A call of a named one is its body written in place;
a function that is given one that captures is copied for that call (`_lifted`).
"""
from __future__ import annotations


from core.tree import (
    BlockExpr, Call, ClosureExpr, ExprStmt, ForStmt, Function, IfExpr, ImplDecl, InOutArg, LetStmt, LockStmt, MatchArm, MethodCall, Node,
    ParallelForStmt, Param, Quantifier, ReturnStmt, Var, bound_names, children, replace,
)
from core.diagnostics import ErrorCode
from sema.common import VarInfo
from core.templates import KNOWN
from core.types import parse_fn_ptr_type
from sema.facts.operations import changes_receiver
from sema.forms.params import POINTED
from sema.owners.places import is_place, owner, written
from sema.forms.rewrite import has_call

CLOSURE = "closure"  # the type of a variable that holds one


def _content(node):
    """What the code says and where, without node numbers. Two instances of a generic function differ in it."""
    if isinstance(node, tuple):
        return tuple(map(_content, node))
    if not isinstance(node, Node):
        return node
    return type(node), *(_content(v) for k, v in node.__dict__.items() if k != "node_id")


class _ClosureMixin:
    def _let_closure(self, stmt, scopes):
        """`let f = |x| ...`: every call of f is replaced by its body, so it may use any variable."""
        if stmt.mutable:
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE, "a closure cannot be replaced", stmt,
                       suggested_fix=f"write 'let {stmt.name} = |...| ...'")
        scopes.define(stmt.name, VarInfo(stmt.node_id, CLOSURE, mutable=False, name=stmt.name))
        self.now.closure_names[stmt.node_id] = {n: i.decl_id for n, i in self._captured(stmt.value, scopes).items()}
        self.now.closures[stmt.node_id] = stmt.value
        self.now.closure_changes[stmt.name] = self.now.closure_changes.get(stmt.name, set()) | self._changes(stmt.value)
        self.now.rewrites[stmt.node_id] = [self._scope(stmt, ())]
        self._store(self.now.rewrites[stmt.node_id][0].test, "bool")

    def _closure_at(self, node, scopes):
        """The closure that `node` names: its body runs here."""
        info = scopes.lookup(node.name) if isinstance(node, (Var, Call)) else None
        return self.now.closures.get(info.decl_id) if info is not None and info.type == CLOSURE else None

    def _outer(self, tree, see, scopes=None, own=frozenset()):
        """Shows `see` every node of `tree`, but no name that `tree` itself gives to something. If `see` says True, what stands below it is
        left out. With `scopes`, the closures that are named there are looked through as well: what they do, they do here."""
        looked = set()

        def visit(node, own):
            if isinstance(node, tuple):
                own = set(own)
                for x in node:
                    visit(x, own)
                    own |= {x.name} if isinstance(x, LetStmt) else set(getattr(x, "names", ()))
                return
            if not isinstance(node, Node):
                return
            first = owner(node) if is_place(node) else node
            if not (isinstance(first, (Var, Call)) and first.name in own):
                closure = scopes and self._closure_at(node, scopes)
                if closure and node.name not in looked:
                    looked.add(node.name)
                    visit(closure, frozenset())
                if see(node):
                    return
            if isinstance(node, BlockExpr):
                visit((*node.statements, node.tail), own)
            elif isinstance(node, IfExpr):
                visit(node.test, own)
                visit((*node.then_stmts, node.then_expr), own)
                visit((*node.else_stmts, node.else_expr), own)
            else:
                given = {ForStmt: lambda: {node.var, node.second}, ParallelForStmt: lambda: {node.var}, LockStmt: lambda: {node.name}, Quantifier: lambda: {node.var},
                         MatchArm: lambda: bound_names(node.pattern), ClosureExpr: lambda: node.params}.get(type(node))
                inside = own if given is None else {*own, *given()}
                for name in node.PARTS:  # what a loop goes over does not know the variable of the loop
                    visit(getattr(node, name), own if name in ("iterable", "threads", "mutex") else inside)
        visit(tree, own)

    def _captured(self, closure, scopes):
        """name -> variable, for what a closure uses of the function around it."""
        found = {}

        def see(node):
            if isinstance(node, (Var, Call)) and (info := scopes.lookup(node.name)) is not None:
                found[node.name] = info
        self._outer(closure, see)
        return found

    def _lifted(self, entry, args, first, scopes, node):
        """(name, arguments) of a copy of a function made for the closures passed to it, or None.

        In `apply(|x| x + k, 5)` the closure needs k, which a function pointer cannot carry. The copy
        of `apply` has k as a parameter and the closure as a local variable.
        """
        fn, taken = entry["ast"], {}
        for i, (p, a) in enumerate(zip(fn.params[first:], args)):
            sig = parse_fn_ptr_type(p.type)
            closure = a if isinstance(a, ClosureExpr) else self._closure_of(a, scopes, len(sig[0])) \
                if sig and self._holds(a, scopes) == CLOSURE else None
            if sig and closure is not None:
                taken[i] = closure
        captured = {}
        for closure in taken.values():
            captured.update(self._captured(closure, scopes))
        if not captured or any(v.type == CLOSURE for v in captured.values()):
            return None
        types = {n: KNOWN + v.type for n, v in captured.items()}
        names = {n: n if n.startswith("__c_") else f"__c_{n}" for n in captured}
        changed = {n for c in taken.values() for n in self._changes(c) if n in captured}
        key = (entry["canonical"], tuple((i, _content(c)) for i, c in taken.items()), tuple((names[n], types[n]) for n in captured))
        order = list(captured)
        if key not in self._lifts:
            name = f"{fn.name}__with{len(self._lifts)}"
            self._lifts[key] = name
            new = {n: self._new(node, Var, name=names[n]) for n in captured}
            lets = tuple(self._new(node, LetStmt, name=fn.params[first + i].name, mutable=False, type_ann=None,
                                   value=self._again(c, new)) for i, c in taken.items())
            params = [p for i, p in enumerate(fn.params) if i - first not in taken]
            params += [self._new(node, Param, mode="inout" if n in changed else "", name=names[n], type=types[n]) for n in order]
            copy = replace(fn, name=name, params=tuple(params), body=(*lets, *fn.body), is_pub=True, copied=True)
            self._add_function(entry["module_id"], copy, self.ns.type_symbols[entry["param_types"][0]].raw if first else None)
        rest = [a for i, a in enumerate(args) if i not in taken]
        for n in order:
            value = self._new(node, Var, name=n)
            rest.append(self._new(node, InOutArg, expr=value) if n in changed else value)
        return self._lifts[key], tuple(rest)

    def _pointer_to(self, e, typ, scopes):
        """`e`, a closure or a function that borrows, as a function pointer of type `typ`.

        A pointer says nothing about borrowing, so what it points to owns its arguments.
        """
        params, ret = parse_fn_ptr_type(typ)
        closure = self._closure_of(e, scopes, len(params))
        around = self._captured(closure, scopes)
        if around:
            self.error(ErrorCode.E230_VIEW_KEPT,
                       f"a function pointer cannot use the outer variable '{min(around)}'", e,
                       suggested_fix="pass the closure directly to a function, or give the value as a parameter")
        key = (self.current_module, _content(closure), typ)
        if key not in self._lifts:
            self._lifts[key] = name = f"{POINTED}{len(self._lifts)}"
            body = closure.body if closure.is_block else (self._new(e, ExprStmt, expr=closure.body) if ret == "void"
                                                          else self._new(e, ReturnStmt, value=closure.body),)
            self._add_function(self.current_module, self._new(
                e, Function, name=name, return_type=None if ret == "void" else KNOWN + ret,
                requires=(), ensures=(), body=self._again(body),
                params=tuple(self._new(e, Param, mode="", name=p, type=KNOWN + t) for p, t in zip(closure.params, params))))
        return self._replace(e, self._var(e, self._lifts[key]), scopes, expected=typ)

    def _add_function(self, unit_id, fn, target=None):
        """One more function of a module, or method of its type `target`."""
        if target:
            self._add_declarations(unit_id, impls=(self._new(fn, ImplDecl, target=target, methods=(fn,)),))
        else:
            self._add_declarations(unit_id, functions=(fn,))

    def _closure_of(self, e, scopes, count):
        """The closure an argument means: written in place, held by a variable, or a function's name."""
        if isinstance(e, ClosureExpr):
            closure = e
        else:
            info = scopes.lookup(e.name) if isinstance(e, Var) else None
            if info is not None and info.type == CLOSURE:
                for name, decl in self.now.closure_names[info.decl_id].items():
                    if scopes.lookup(name) is None or scopes.lookup(name).decl_id != decl:
                        self.error(ErrorCode.E217_DUPLICATE_DEFINITION, f"'{e.name}' uses '{name}', but that name "
                                   "stands for another variable here", e, suggested_fix=f"give the new '{name}' another name")
                closure = self._again(self.now.closures[info.decl_id])
            elif info is None and isinstance(e, Var) and self._is_function(e.name):
                names = tuple(self._hidden(e, "arg") for _ in range(count))
                closure = self._new(e, ClosureExpr, params=names, body=self._new(
                    e, Call, name=e.name, args=tuple(self._var(e, n) for n in names)))
            else:
                self.error(ErrorCode.E204_TYPE_MISMATCH, "a closure is expected here", e,
                           suggested_fix="write '|x| ...'")
        if len(closure.params) != count:
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"this closure needs {count} parameter{'s' * (count > 1)}", e)
        return closure

    def _body(self, closure, *args):
        """The closure's body with its parameters replaced by variables."""
        names = dict(zip(closure.params, args))
        body = self._again(closure.body, names)
        if not closure.is_block:
            return body
        if len(body) == 1 and isinstance(body[0], ReturnStmt):
            return body[0].value
        return self._new(closure, BlockExpr, statements=body, tail=None)

    def _call_closure(self, e, closure, scopes, expected):
        """`f(a)` is `{ let x = a; body }`."""
        if len(e.args) != len(closure.params):
            self.error(ErrorCode.E210_BAD_CALL, f"'{e.name}' takes {len(closure.params)} argument(s), got {len(e.args)}", e)
        lets, values = [], []
        for typ, arg in zip(closure.types or (None,) * len(e.args), e.args):
            if typ is None and is_place(arg) and not has_call(arg) and not self._changed_by((*e.args, closure.body), arg):
                values.append(arg)
                continue
            name, let = self._bind(arg, "arg", arg, typ=None if typ == "Str" else typ)  # a text made here belongs to the variable
            lets.append(let)
            values.append(self._var(arg, name))
        return self._replace(e, self._block(e, lets, self._body(closure, *values)), scopes, expected=None)

    def _changes(self, node) -> set[str]:
        """Names of the variables that a closure, or any other code, changes."""
        found = set().union(*map(self._changes, children(node)))
        if isinstance(node, (Var, Call)):  # maybe one of a closure, which is its body
            found |= self.now.closure_changes.get(node.name, set())
        target = written(node)
        if isinstance(node, MethodCall) and (node.receiver_inout or changes_receiver(node.name) or any(
                m[node.name].self_mode == "inout" for m in self.ns.methods_by_type.values() if node.name in m)):
            target = node.obj
        return found | {owner(target).name} if target is not None and is_place(target) else found
