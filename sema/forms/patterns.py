"""What patterns mean, once the type of the value is known.

A pattern looks at what an optional value, or one that may fail, holds: in `match find(x) { None => ..., d => ... }`
d is the thing found, and `fail e` is the error. Parts with names are put in order. Patterns inside patterns and matches
on several values become plain matches inside each other, the classic way: the first pattern that can fail picks a value
to look at, every variant it can have gets the rows that still fit, and the rest goes to `_`.
"""
from __future__ import annotations


from core.layout import INT_TYPES
from core.tree import EnumInit, ExprStmt, IfExpr, IfStmt, Lit, Match, MatchArm, MatchPattern, PatternBind, TupleIndex, TupleLit, Var, replace
from core.diagnostics import ErrorCode
from core.types import is_a, split_tuple_types
from syntax.patterns import PRESENT
from sema.names.namespace import ResolutionError
from sema.forms.rewrite import TEXT

HOLDERS = ("Some", "Ok", "Err")


def _duplicate_part(checker, pattern, name):
    checker.error(ErrorCode.E217_DUPLICATE_DEFINITION, f"'{name}' stands twice in this pattern", pattern,
                  suggested_fix="write each part once")


def _always(p) -> bool:
    return isinstance(p, PatternBind) or p.kind in ("wildcard", "bind")


def _everything(p) -> bool:
    """Does the pattern fit every value? (a, _) does, too."""
    return _always(p) or p.kind == "tuple" and all(map(_everything, p.bindings))


def _bound(p):
    return p.name if isinstance(p, PatternBind) else p.bind_name if p.kind == "bind" else "_"


def _key(p):
    return p.kind, p.variant, repr(p.lit_value), p.range_lo, p.range_hi


class _PatternMixin:
    def _plain_match(self, e: Match, typ) -> Match:
        """The match with patterns that name one variant and its parts, one level deep."""
        arms = []
        absent = {(a.pattern.variant, i) for a in e.arms for i, b in enumerate(a.pattern.bindings)
                  if isinstance(b, MatchPattern) and b.variant == "None"}
        for i, a in enumerate(e.arms):
            p = a.pattern
            if any((p.variant, k) in absent for k in range(len(p.bindings))):
                p = replace(p, bindings=tuple(  # beside C(None), the x of C(x) is what is there
                    MatchPattern(span=b.span, node_id=self._decl_id(b, "whole"), enum_name=None, variant=None, bindings=(), kind="bind", bind_name=b.name)
                    if (p.variant, k) in absent and isinstance(b, PatternBind) and b.name != "_" else b for k, b in enumerate(p.bindings)))
            if p.kind == "wildcard" and is_a(typ, "Result") and any(b.pattern.kind == "fail" for b in e.arms[i + 1:]):
                p = self._holds_pattern(p, "Ok", p)
            arms.append(replace(a, pattern=self._meant(p, typ)))
        patterns = [a.pattern for a in arms]
        for i, p in enumerate(patterns[:-1]):
            if p.guard is None and _everything(p):
                name = _bound(p)
                self.error(ErrorCode.E219_INVALID_CONTROL_FLOW,
                           "this is never reached: " + ("the arm above" if name == "_" else f"'{name}' above is a new name, which") + " takes every value",
                           e.arms[i + 1].pattern, suggested_fix="put the arm that takes every value last" if name == "_" else
                           f"compare with 'x if x == {name}', or put this arm last")
        if not any(p.kind == "tuple" or p.kind == "bind" and typ in self.enums or any(isinstance(b, MatchPattern) for b in p.bindings)
                   for p in patterns):
            if all(a.pattern is b.pattern for a, b in zip(arms, e.arms)):
                return e
            return self._new(e, Match, scrutinee=e.scrutinee, arms=tuple(arms), inout=e.inout)
        if e.inout:
            self.error(ErrorCode.E104_INVALID_SYNTAX, "'match mut' looks at one value, one level deep", e,
                       suggested_fix="put the inner pattern into a 'match' of its own")
        lets = []
        parts = e.scrutinee.items if isinstance(e.scrutinee, TupleLit) else (e.scrutinee,)
        values = [self._named(x, lets, later=parts[i + 1:]) for i, x in enumerate(parts)]
        rows = []
        for a in arms:
            p = a.pattern
            parts = list(p.bindings) if p.kind == "tuple" and len(values) > 1 else [p]
            if len(parts) != len(values):
                if not _always(p) or _bound(p) != "_":
                    self.error(ErrorCode.E104_INVALID_SYNTAX, f"this pattern needs {len(values)} parts", p)
                parts = [p] * len(values)
            rows.append((parts, p.guard, a.body_kind, a.body))
        kind, body = self._rows(e, values, rows, any(a.body_kind == "expr" for a in arms))
        if not lets and kind == "expr" and isinstance(body, Match):
            return body
        stmts, tail = (tuple(lets), body) if kind == "expr" else ((*lets, *body), None)
        if tail is not None:
            body = self._new(e, IfExpr, test=self._new(e, Lit, value=True), then_stmts=stmts, then_expr=tail, else_stmts=(), else_expr=None)
        arm = self._new(e, MatchArm, pattern=self._blank(e), body_kind="block" if tail is None else "expr", body=stmts if tail is None else body)
        return self._new(e, Match, scrutinee=self._new(e, Lit, value=0), arms=(arm,))

    # ---- meaning ----
    def _holds_pattern(self, p, variant, held) -> MatchPattern:
        """`held`, as what the variant Some, Ok or Err holds."""
        guard = getattr(held, "guard", None)
        if not isinstance(held, PatternBind):
            held = replace(held, guard=None)
            if _always(held):
                held = PatternBind(span=held.span, node_id=self._decl_id(p, _bound(held)), name=_bound(held))
        return self._new(p, MatchPattern, enum_name=None, variant=variant, bindings=(held,), guard=guard)

    def _meant(self, p, typ):
        """The pattern as the canonical type `typ` has it."""
        if isinstance(p, PatternBind):
            return p
        typ = self._box_of(typ) or typ
        optional, failing = is_a(typ, "Option"), is_a(typ, "Result")
        if p.kind == "tuple" and not (optional or failing):
            types = split_tuple_types(typ) or ()
            if len(types) != len(p.bindings):
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"this pattern has {len(p.bindings)} parts, and the value is {typ}", p)
            return replace(p, bindings=tuple(map(self._meant, p.bindings, types)))
        if p.kind == "fail" and not failing:
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"this value cannot fail: it is {typ}", p, suggested_fix="leave out this arm")
        if p.variant == PRESENT and not (optional or failing):
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"this value is always there: it is {typ}", p,
                       suggested_fix="write 'let x = ...' without 'if' or 'else'")
        if (optional or failing) and p.kind != "wildcard":
            good = "Some" if optional else "Ok"
            if p.variant == PRESENT:
                p = replace(p, variant=good)
            elif p.kind == "fail":
                p = replace(p, kind="enum", variant="Err")
            elif not (p.variant in HOLDERS or optional and p.variant == "None"):
                p = self._holds_pattern(p, good, p)
        if p.kind == "enum" and p.variant and not p.bindings and (typ in INT_TYPES or typ in TEXT):  # the name of a constant
            named = self._new(p, EnumInit, enum_name=p.enum_name or "", variant=p.variant, args=())
            try:
                const = self.constants.lookup(self.current_module, named)
            except ResolutionError as exc:
                self._res_err(exc, p)
            return replace(p, kind="lit", lit_value=const[1], variant=None, enum_name=None) if const else p
        if p.kind != "enum" or p.variant is None or typ not in self.enums:
            return p
        payload = dict(self.enums[typ]).get(p.variant)
        if payload is None:
            return p  # the check says which variants there are
        binds = p.bindings
        if p.names:
            decl = next(v for v in self.enum_ast[typ].variants if v.name == p.variant)
            wrong = next((n for n in p.names if n not in decl.names), None)
            if wrong:
                self.error(ErrorCode.E205_UNDEFINED_NAME, f"'{p.variant}' has no part '{wrong}'", p,
                           suggested_fix=f"its parts are {', '.join(decl.names)}" if decl.names else f"write '{p.variant}(...)'")
            dup = next((n for n in p.names if p.names.count(n) > 1), None)
            if dup is not None:
                _duplicate_part(self, p, dup)
            given = dict(zip(p.names, binds))
            binds = tuple(given.get(n) or self._new(p, PatternBind, name="_") for n in decl.names)
        if len(binds) == len(payload):
            binds = tuple(map(self._meant, binds, payload))
        if binds is p.bindings or len(binds) == len(p.bindings) and all(a is b for a, b in zip(binds, p.bindings)):
            return p if not p.names else replace(p, names=())
        return replace(p, bindings=binds, names=())

    # ---- compilation ----
    def _rows(self, at, values, rows, valued):
        """(body kind, body) that runs the first row whose patterns all fit."""
        if not rows:
            self.error(ErrorCode.E226_CASE_MISSING, "this match does not cover every case", at,
                       suggested_fix="end it with '_ => ...'")
        patterns, guard, kind, body = rows[0]
        column = next((i for i, p in enumerate(patterns) if not _always(p)), None)
        if column is None:
            names = {_bound(p): v for p, v in zip(patterns, values)
                     if _bound(p) != "_" and not (isinstance(v, Var) and v.name == _bound(p))}
            body = self._again(body, names)
            if guard is None:
                return kind, body
            return self._either(at, self._again(guard, names), (kind, body), self._rows(at, values, rows[1:], valued))
        first, value = patterns[column], values[column]
        others = values[:column] + values[column + 1:]

        def without(row, new):
            return row[0][:column] + row[0][column + 1:] + new, *row[1:]
        if first.kind == "tuple":
            count = len(first.bindings)
            parts = [self._new(at, TupleIndex, obj=self._again(value), index=i) for i in range(count)]
            return self._rows(at, others + parts, [
                without(r, [self._blank(at)] * count if _always(r[0][column]) else list(r[0][column].bindings)) for r in rows], valued)
        single = any(r[0][column].kind == "range" for r in rows if not _always(r[0][column]))
        arms, seen = [], []
        for r in rows:
            p = r[0][column]
            if _always(p) or _key(p) in seen or single and seen:
                continue
            seen.append(_key(p))
            same = [q[0][column] for q in rows if not _always(q[0][column]) and _key(q[0][column]) == _key(p)]
            binds, new = [], []
            for i in range(len(p.bindings)):
                named = [_bound(q.bindings[i]) for q in same if len(q.bindings) > i and _always(q.bindings[i])]
                name = next((n for n in named if n != "_"), None) or ("_" if len(named) == len(same) else self._hidden(at, "part"))
                binds.append(self._new(at, PatternBind, name=name))
                new.append(self._var(at, name))
            blank = [self._blank(at)] * len(binds)
            columns = others + new
            fit = [without(q, blank if _always(q[0][column]) else list(q[0][column].bindings)) for q in rows
                   if _always(q[0][column]) or _key(q[0][column]) == _key(p)]
            if single:  # a value in this range may fit the other ranges too
                columns = columns + [value]
                fit = [without(q, [self._blank(at) if _always(q[0][column]) or _key(q[0][column]) == _key(p) else q[0][column]]) for q in rows]
            arms.append((replace(p, bindings=tuple(binds), guard=None), self._rows(at, columns, fit, valued)))
        rest = [r for r in rows if _always(r[0][column]) or single and _key(r[0][column]) not in seen]
        if rest:
            again = [without(r, [r[0][column]]) for r in rest]
            arms.append((self._blank(at), self._rows(at, others + [value], again, valued)))
        made = self._new(at, Match, scrutinee=self._again(value), arms=tuple(
            self._new(at, MatchArm, pattern=self._again(p), body_kind=k, body=self._again(b)) for p, (k, b) in arms))
        return ("expr", made) if valued else ("block", (self._new(at, ExprStmt, expr=made),))

    def _otherwise(self, e) -> Match:
        """`a ?? b`, where `b` only happens if there is no `a`."""
        name = self._hidden(e, "found")
        there = self._new(e, MatchPattern, enum_name=None, variant=PRESENT, bindings=(self._new(e, PatternBind, name=name),))
        return self._new(e, Match, scrutinee=e.obj, arms=(self._new(e, MatchArm, pattern=there, body_kind="expr", body=self._var(e, name)),
                                                          self._new(e, MatchArm, pattern=self._blank(e), body_kind="expr", body=e.args[0])))

    def _blank(self, at):
        return self._new(at, MatchPattern, enum_name=None, variant=None, bindings=(), kind="wildcard")

    def _either(self, at, test, yes, no):
        if "expr" not in (yes[0], no[0]):
            return "block", (self._new(at, IfStmt, test=test, then_body=yes[1], else_body=no[1]),)
        (a, x), (b, y) = (((), body) if kind == "expr" else (body, None) for kind, body in (yes, no))
        return "expr", self._new(at, IfExpr, test=test, then_stmts=a, then_expr=x, else_stmts=b, else_expr=y)
