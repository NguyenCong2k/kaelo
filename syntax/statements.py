"""Statements, and which value a block has."""
from __future__ import annotations


from core.flow import always_leaves, is_panic
from core.tree import (
    HOLE, AssignStmt, BoolOp, BreakStmt, Call, CompoundAssignStmt, ContinueStmt, DeferStmt, ExprStmt, Field, ForStmt, IfExpr, IfStmt, Index,
    LetStmt, Lit, LockStmt, Match, MatchArm, ParallelForStmt, ParallelScopeStmt, PatternBind, ReturnStmt, SpawnBranch, TupleIndex,
    TupleLetStmt, TupleLit, UnsafeStmt, Var, WhileStmt, replace,
)
from .patterns import PRESENT

COMPOUND = {"+=": "+", "-=": "-", "*=": "*", "/=": "/", "&=": "&", "|=": "|", "^=": "^", "%=": "%", "+%=": "+%", "-%=": "-%", "*%=": "*%", "<<=": "<<", ">>=": ">>"}


class StatementParser:
    def block(self) -> tuple:
        return self.with_head(False, lambda: self.deeper(self.statements))

    def statements(self) -> tuple:
        opened = self.expect("{")
        nested, self.nested = self.nested, 0
        outer_local = set(self.local)
        out = []
        try:
            while not self.at("}"):
                if self.peek().kind == "EOF":
                    self.fail(f"the '{{' at line {opened.line} is never closed", opened, fix="add the missing '}'")
                out.append(self.statement())
            self.expect("}")
        finally:
            self.nested = nested
            self.local = outer_local
        return tuple(out)

    def statement(self, record: bool = True):
        start = self.peek()
        if record:
            self.statement_starts.append(start.pos)
        rule = STATEMENTS.get(start.text) if start.kind == "IDENT" else None
        if start.text == "lock" and start.text in self.local \
                and not (self.peek(1).kind == "IDENT" and self.next_is(2, "=")):
            rule = None
        if start.text == "unsafe" and not self.next_is(1, "{"):
            if start.text in self.local:
                rule = None
        if rule:
            return rule(self, start)
        if self.at("{") and not self.at_map():
            return self.scope(start, self.block())
        if start.kind == "IDENT" and self.next_is(1, ":") and self.peek(2).text in ("for", "while"):
            self.i += 2
            return STATEMENTS[self.peek().text](self, self.peek(), start.text)
        value = self.expression()
        if not (self.at("=", *COMPOUND) and self.goes_on()):
            return self.node(ExprStmt, start, expr=value)
        op = self.peek()
        self.i += 1
        if not isinstance(value, (Var, Index, Field, TupleIndex, TupleLit)) or isinstance(value, TupleLit) and op.text != "=":
            self.fail("only a variable, a field or an element can be given a value", start)
        given = self.value()
        if isinstance(value, TupleLit):
            return self.assign_tuple(start, value, given)
        if op.text == "=":
            return self.node(AssignStmt, start, target=value, value=given)
        return self.node(CompoundAssignStmt, start, target=value, op=COMPOUND[op.text], value=given)

    def assign_tuple(self, start, targets, value):
        """`(a, b) = (b, a)`: every value is computed before the first variable changes."""
        parts = [self.hidden("part") for _ in targets.items]
        first = self.node(TupleLetStmt, start, names=tuple(parts), mutable=False, value=value)
        return self.scope(start, [first, *(self.node(AssignStmt, start, target=t, value=self.var(start, n))
                                           for t, n in zip(targets.items, parts))])

    # ---- variables ----
    def let(self, start):
        self.i += 1
        mutable = start.text == "var"
        if self.accept("("):
            names = tuple(self.commas(")", lambda: self.value_name("a variable")))
            self.expect("=")
            stmt = self.node(TupleLetStmt, start, names=names, mutable=mutable, value=self.value())
            self.local |= set(names)
            return self.or_leave(start, stmt) if self.at("else") else stmt
        name = self.value_name("a variable")
        typ = self.type() if self.accept(":") else None
        if not self.at("="):
            self.fail(f"variable '{name}' needs a value", fix=f"write '{start.text} {name} = ...'")
        if not self.goes_on():
            self.fail("'=' belongs on the same line as the variable", self.peek(),
                      fix=f"write '{start.text} {name} =' and put the value on the next line")
        self.expect("=")
        stmt = self.node(LetStmt, start, name=name, mutable=mutable, type_ann=typ, value=self.value())
        if self.at("else"):
            stmt = self.or_leave(start, stmt)
        self.local.add(name)
        return stmt

    def or_leave(self, start, stmt):
        """`let x = value else { return }`: the block runs, and leaves, when there is no value."""
        self.expect("else")
        leave = self.block()
        if not always_leaves(leave):
            self.fail("the block behind 'else' has to leave", self.prev(), fix="end it with return, break, continue or fail")
        name = self.hidden("found")
        pattern = self.a_pattern(start, "enum", variant=PRESENT, bindings=(self.node(PatternBind, start, name=name),))
        arm = self.node(MatchArm, start, pattern=pattern, body_kind="expr", body=self.var(start, name))
        found = self.node(Match, start, scrutinee=stmt.value, arms=(arm, self.otherwise(start, leave)))
        return replace(stmt, value=found)

    def otherwise(self, start, stmts):
        return self.node(MatchArm, start, pattern=self.a_pattern(start, "wildcard"), body_kind="block", body=tuple(stmts))

    # ---- if ----
    def if_(self, start):
        """`if` always reads as a statement; `as_value` finds out what it is worth."""
        self.expect("if")
        if self.at("let"):
            return self.if_let(start)
        outer = set(self.local)
        try:
            test = self.head()
            then = self.block()
            other = None
            if self.accept("else"):
                self.local = set(outer)
                other = (self.if_(self.peek()),) if self.at("if") else self.block()
            return self.node(IfStmt, start, test=test, then_body=then, else_body=other)
        finally:
            self.local = outer

    def condition(self, start):
        """`let PATTERN = value and more`: (pattern, value, is the value changed); `more` becomes the guard."""
        self.expect("let")
        changes = self.accept("mut")
        outer = set(self.local)
        pattern = self.pattern()
        if pattern.kind in ("bind", "tuple", "wildcard"):  # what an optional value, or one that may fail, holds
            part = PatternBind(span=pattern.span, node_id=pattern.node_id, name=pattern.bind_name or "_") if pattern.kind != "tuple" else pattern
            pattern = self.a_pattern(start, "enum", variant=PRESENT, bindings=(part,))
        self.expect("=")
        bound = set(self.local) - outer
        self.local = set(outer)
        value, guard = self.head(), None
        self.local |= bound
        if isinstance(value, BoolOp) and value.op == "or":
            self.fail("after 'let ... = value' this 'or' would also run when there is no value", start, fix="put brackets around it: 'and (a or b)'")
        while isinstance(value, BoolOp) and value.op == "and":
            guard = value.right if guard is None else self.node(BoolOp, start, op="and", left=value.right, right=guard)
            value = value.left
        return replace(pattern, guard=guard), value, changes

    def if_let(self, start):
        outer = set(self.local)
        try:
            pattern, value, changes = self.condition(start)
            arm = self.node(MatchArm, start, pattern=pattern, body_kind="block", body=self.block())
            other = ()
            if self.accept("else"):
                self.local = set(outer)
                other = (self.if_(self.peek()),) if self.at("if") else self.block()
            return self.node(ExprStmt, start, expr=self.node(Match, start, scrutinee=value, arms=(arm, self.otherwise(start, other)), inout=changes))
        finally:
            self.local = outer

    # ---- loops ----
    def while_(self, start, label=None):
        self.expect("while")
        outer = set(self.local)
        try:
            if not self.at("let"):
                return self.node(WhileStmt, start, test=self.head(), body=self.block(), label=label)
            pattern, value, changes = self.condition(start)
            arm = self.node(MatchArm, start, pattern=pattern, body_kind="block", body=self.block())
            leave = (self.node(BreakStmt, start, label=label),)
            step = self.node(ExprStmt, start, expr=self.node(Match, start, scrutinee=value, arms=(arm, self.otherwise(start, leave)), inout=changes))
            return self.node(WhileStmt, start, test=self.node(Lit, start, value=True), body=(step,), label=label)
        finally:
            self.local = outer

    def for_(self, start, label=None):
        """`for x in items`, `for mut x in items`, `for i, x in items`, `for (a, b) in pairs`, `for i, (a, b) in pairs`."""
        self.expect("for")
        outer = set(self.local)
        second, changes, parts, declared = None, False, [], []

        def one():
            nonlocal changes
            changes = self.accept("mut") or changes
            if not self.accept("("):
                name = self.value_name("the variable of the loop")
                declared.append(name)
                return name
            names = tuple(self.commas(")", variable))
            declared.extend(names)
            if len(names) == 1:
                return names[0]
            whole = self.hidden("item")
            declared.append(whole)
            parts.append(self.node(TupleLetStmt, start, names=names, mutable=False, value=self.var(start, whole)))
            return whole

        def variable():
            nonlocal changes
            changes = self.accept("mut") or changes
            return self.value_name("a variable")
        try:
            var = one()
            if self.accept(","):
                second = one()
            elif parts and len(parts[0].names) == 2:
                (var, second), parts = parts[0].names, None
            self.expect("in")
            items = self.with_head(True, self.value)
            self.local |= set(declared)
            return self.node(ForStmt, start, var=var, second=second, mutable=False, iterable=items, inout=changes, label=label,
                             pair=parts is None, body=(*(parts or ()), *self.block()))
        finally:
            self.local = outer

    # ---- leaving ----
    def return_(self, start):
        self.i += 1
        done = self.at("}") or not self.goes_on()
        return self.node(ReturnStmt, start, value=None if done else self.value())

    def fail_(self, start):
        """`fail error` gives the error back."""
        self.i += 1
        if self.at("}") or not self.goes_on():
            self.fail("'fail' needs an error", start, fix="write 'fail \"what went wrong\"'")
        return self.node(ReturnStmt, start, value=self.node(Call, start, name="Err", args=(self.expression(),)))

    def leave_loop(self, start):
        self.i += 1
        label = None
        if self.peek().kind == "IDENT" and self.goes_on() and not self.at("}"):
            label = self.name("the name of a loop")
        return self.node(BreakStmt if start.text == "break" else ContinueStmt, start, label=label)

    def defer(self, start):
        self.i += 1
        return self.node(DeferStmt, start, body=self.block() if self.at("{") else (self.statement(False),))

    # ---- threads ----
    def parallel(self, start):
        self.i += 1
        outer = set(self.local)
        try:
            if self.accept("for"):
                var = self.value_name("the variable of the loop")
                self.expect("in")
                items = self.with_head(True, lambda: self.open_end(start, self.value()))
                self.local.add(var)
                threads = self.with_head(True, self.expression) if self.accept("threads") else None
                return self.node(ParallelForStmt, start, var=var, iterable=items, threads=threads, body=self.block())
            self.expect("{")
            branches = []
            while not self.at("}"):
                first = self.expect("spawn")
                branches.append(self.node(SpawnBranch, first, body=self.block()))
            self.expect("}")
            return self.node(ParallelScopeStmt, start, branches=tuple(branches))
        finally:
            self.local = outer

    def lock(self, start):
        """`lock s = shared { ... }`"""
        self.i += 1
        if self.at("("):
            self.fail("a lock needs no parentheses", fix="write 'lock value = shared { ... }'")
        if not (self.peek().kind == "IDENT" and self.next_is(1, "=")):
            self.fail("'lock' begins a lock statement: 'lock name = shared { ... }'", start,
                      fix="write 'lock value = shared { ... }', or use another variable name")
        outer = set(self.local)
        try:
            name = self.value_name("a name for what the lock protects")
            self.expect("=")
            mutex = self.head()
            self.local.add(name)
            return self.node(LockStmt, start, name=name, mutex=mutex, body=self.block())
        finally:
            self.local = outer

    def unsafe(self, start):
        self.i += 1
        if not self.at("{"):
            self.fail("'unsafe' begins a block: 'unsafe { ... }'", start, fix="write 'unsafe { ... }', or use another variable name")
        return self.node(UnsafeStmt, start, body=self.block())

    def match_statement(self, start):
        return self.node(ExprStmt, start, expr=self.match())

    # ---- the value of a block ----
    def split_tail(self, stmts):
        """(statements, value) of a block that ends with a value; the value is None if it does not."""
        value = self.as_value(stmts[-1]) if stmts else None
        return (stmts[:-1], value) if value is not None else (stmts, None)

    def as_value(self, stmt):
        """The expression that this last statement of a block is, or None."""
        if is_panic(stmt) and stmt.expr.name != HOLE:
            return None
        if isinstance(stmt, ExprStmt):
            return self.match_value(stmt.expr) if isinstance(stmt.expr, Match) else stmt.expr
        if isinstance(stmt, UnsafeStmt):
            stmts, value = self.split_tail(stmt.body)
            return None if value is None else self.in_block(stmt, stmts, value, unsafe=True)
        if not isinstance(stmt, IfStmt):
            return None
        always = isinstance(stmt.test, Lit) and stmt.test.value is True
        then, value = self.split_tail(stmt.then_body)
        other, second = self.split_tail(stmt.else_body or ())
        if value is None and second is None or value is None and not always_leaves(then) or second is None and not (always or always_leaves(other)):
            return None
        return IfExpr(span=stmt.span, node_id=stmt.node_id, test=stmt.test, then_stmts=then, then_expr=value, else_stmts=other, else_expr=second)

    def match_value(self, match):
        """`match` with a value in each arm that does not leave."""
        arms, valued = [], False
        for arm in match.arms:
            if arm.body_kind == "expr":
                valued = True
                arms.append(arm)
                continue
            stmts, value = self.split_tail(arm.body)
            if value is None and not always_leaves(stmts):
                return None
            if value is not None:
                valued = True
                if stmts:
                    value = self.in_block(arm, stmts, value)
                arm = replace(arm, body_kind="expr", body=value)
            arms.append(arm)
        return replace(match, arms=tuple(arms)) if valued else None

    def in_block(self, at, stmts, value, unsafe=False) -> IfExpr:
        """`{ statements value }` as an expression."""
        self.next_id += 2
        return IfExpr(span=at.span, node_id=self.next_id, test=Lit(span=at.span, node_id=self.next_id - 1, value=True),
                      then_stmts=tuple(stmts), then_expr=value, else_stmts=(), else_expr=None, unsafe=unsafe)


STATEMENTS = {
    "let": StatementParser.let, "var": StatementParser.let, "if": StatementParser.if_, "while": StatementParser.while_,
    "for": StatementParser.for_, "return": StatementParser.return_, "fail": StatementParser.fail_, "break": StatementParser.leave_loop,
    "continue": StatementParser.leave_loop, "defer": StatementParser.defer, "parallel": StatementParser.parallel,
    "lock": StatementParser.lock, "unsafe": StatementParser.unsafe, "match": StatementParser.match_statement,
}
