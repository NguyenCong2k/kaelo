"""Expressions."""
from __future__ import annotations

import math
import re
import sys

from syntax import hints
from core.tree import (
    HOLE, Binary, BlockExpr, BoolOp, Call, Cast, ClosureExpr, Compare, EnumInit, Field, FieldInit, Implies, InOutArg, Index, Lit, Match,
    MatchArm, MethodCall, NamedArg, OldExpr, PatternBind, Quantifier, RangeExpr, ReturnStmt, StructLit, TupleIndex, TupleLetStmt, TupleLit, Unary,
    Var, children, operands, replace,
)
from core.diagnostics import ErrorCode
from core.layout import INT_TYPES, PRIMITIVES
from core.types import type_node
from .base import KEYWORDS
from .old_words import MODULES as OLD_MODULES
from .patterns import PRESENT

COMPARISONS = ("==", "!=", "<", "<=", ">", ">=")
BINDS = {op: level for level, ops in enumerate(("|", "^", "&", "<< >>", "+ - +% -%", "* / % *%")) for op in ops.split()}  # loosest first
SPEC = re.compile(r"([<>^]?)(0?)(\d*)(,?)(?:\.(\d+)f?)?([xXbc]?)")
# The functions of the library as programs name them, and what the rest of the compiler calls them.
LIBRARY = {"print": "println", "eprint": "eprintln", "write": "print"}


class ExpressionParser:
    def expression(self):
        self.early_or = None
        return self.deeper(self.implies)

    def implies(self):
        start, left = self.peek(), self.or_()
        return self.node(Implies, start, left=left, right=self.expression()) if self.accept("implies") else left

    def value(self):
        """An expression, or a range of numbers."""
        start, first = self.peek(), self.expression()
        return self.range_end(start, first) or first

    def head(self):
        """The expression between a keyword and `{`."""
        return self.with_head(True, self.expression)

    def inside(self, parse):
        """What stands in brackets: a `{` there never opens a body, and a new line means nothing."""
        self.nested += 1
        saved, self.in_head = self.in_head, False
        try:
            return parse()
        finally:
            self.nested -= 1
            self.in_head = saved

    # ---- operators ----
    def or_(self):
        start, left = self.peek(), self.and_()
        while self.accept("or"):
            first, left = left, self.node(BoolOp, start, op="or", left=left, right=self.and_())
            self.alone(start, first, left.right)
        return left

    def and_(self):
        start, left = self.peek(), self.not_()
        while self.accept("and"):
            first, left = left, self.node(BoolOp, start, op="and", left=left, right=self.not_())
            self.alone(start, first, left.right)
        return left

    def not_(self):
        start = self.peek()
        if self.at("not") and not self.next_is(1, "in"):
            self.i += 1
            operand = self.deeper(self.not_)
            if self.bare is operand or self.early_or is operand:
                self.fail("'not' beside '??' can be read in two ways", start,
                          fix="write 'not (x ?? y)' or 'x ?? not y'")
            return self.node(Unary, start, op="not", operand=operand)
        return self.comparison()

    def comparison(self):
        start, left = self.peek(), self.binary(0)
        while self.at(*COMPARISONS, "in") or self.at("not") and self.next_is(1, "in"):
            op = self.peek().text
            self.i += 1 + (op == "not")
            first = self.peek()
            right = self.binary(0)
            self.alone(start, left, right)
            if op in COMPARISONS:
                left = self.node(Compare, start, op=op, left=left, right=right)
                if self.at(*COMPARISONS):
                    self.fail("comparisons do not chain", fix="write 'a < b and b < c'")
                continue
            left = self.node(Call, start, name="__in", args=(left, self.range_end(first, right) or right))
            if op == "not":
                left = self.node(Unary, start, op="not", operand=left)
        return left

    def binary(self, loosest):
        """Operands and the operators between them, as long as those bind at least as tightly as the level `loosest`."""
        start, left = self.peek(), self.cast()
        while (op := self.peek()).kind == "SYM" and BINDS.get(op.text, -1) >= loosest:
            if not self.goes_on():
                if op.text == "-":
                    if self.at_pattern_line() or self.starts_new_unary():
                        break
                    self.fail("a line that starts with '-' after a value can be read as subtraction or a separate negative value",
                              op, fix="keep the minus on the previous line ('value -'), or wrap the subtraction in brackets '(value\\n - b)'; "
                                      "to return a negative number write 'return -b' or put it in brackets")
                if self.begins_line():
                    break
            self.i += 1
            if self.at(op.text) and op.text in "+-&|" and self.peek().pos == op.end and op.text != "-":
                self.fail(f"there is no '{op.text}{op.text}'", op)
            first, left = left, self.node(Binary, start, op=op.text, left=left, right=self.binary(BINDS[op.text] + 1))
            self.alone(start, first, left.right)
        return left

    def alone(self, start, *operands):
        """`a ?? b + c` reads two ways, so `??` beside another operator needs parentheses."""
        if self.bare is not None and any(x is self.bare for x in operands):
            self.fail("'??' beside another operator can be read in two ways", start, fix="write '(a ?? b) + c' or 'a ?? (b + c)'")

    def begins_line(self) -> bool:
        """A line that starts with `|x|` is a new expression (unary operators are `-` and `~`)."""
        return not self.goes_on() and self.at("|") and self.peek(1).pos == self.peek().end

    def at_pattern_line(self) -> bool:
        """A line starting with `-1 =>`, `-1..` is a match pattern, not a subtraction."""
        if not self.at("-"):
            return False
        second, third = self.peek(1), self.peek(2)
        if second.kind not in ("NUMBER", "CHAR"):
            return False
        return third.text in ("=>", "..", "..=", "if", "|")

    def starts_new_unary(self) -> bool:
        """Explicit `-(...)` or `-x ?? ...` begins a new line expression, handled by unary/?? rules."""
        if not self.at("-"):
            return False
        if self.peek(1).text == "(":
            return True
        line = self.peek().line
        for j in range(self.i + 1, len(self.tokens)):
            tok = self.tokens[j]
            if tok.line != line:
                break
            if tok.text == "??":
                return True
        return False

    def cast(self):
        start, value = self.peek(), self.unary()
        while self.accept("as"):
            self.alone(start, value)
            to = self.plain_type()
            sized = isinstance(value, Lit) and type(value.value) is int and not value.suffix and to in INT_TYPES
            value = self.node(Lit, start, value=value.value, suffix=to) if sized else self.node(Cast, start, expr=value, type=to)
        return value

    def unary(self):
        start = self.peek()
        if self.at("-", "~"):
            self.i += 1
            operand = self.deeper(self.unary)
            if self.bare is operand or self.early_or is operand:
                fix = ("write '-(x ?? y)', or 'x ?? -y' when only the default is negated" if start.text == "-"
                       else f"write '{start.text}(x ?? y)', or 'x ?? {start.text}y' when only the default is changed")
                self.fail(f"'{start.text}' beside '??' can be read in two ways", start, fix=fix)
            return self.node(Unary, start, op=start.text, operand=operand)
        return self.postfix()

    # ---- what follows a value ----
    def postfix(self):
        start, value = self.peek(), self.primary()
        while True:
            if self.accept("."):
                tok = self.peek()
                if tok.kind == "NUMBER":
                    self.i += 1
                    value = self.node(TupleIndex, start, obj=value, index=int(tok.text))
                    continue
                self.i += 1
                if tok.kind != "IDENT":
                    self.fail(f"expected a field or a function, got '{tok.text}'", tok)
                type_arg = None
                if self.at("[") and tok.text == "alloc":
                    self.i += 1
                    type_arg = self.type()
                    self.expect("]")
                if self.at("(") and self.goes_on():
                    value = self.node(MethodCall, start, obj=value, name=tok.text, args=self.arguments(), type_arg=type_arg)
                else:
                    value = self.node(Field, start, obj=value, name=tok.text)
            elif not self.goes_on():
                return value
            elif self.at("["):
                value = self.index(start, value)
            elif self.at("(") and isinstance(value, (Field, Index, TupleIndex)) and self.prev().text in (")", "]"):
                value = self.node(MethodCall, start, obj=value, name="__call", args=self.arguments())
            elif self.accept("??"):
                value = self.or_else(start, value)
            elif self.accept("?"):
                tok = self.peek()
                if self.goes_on() and tok.kind in ("NUMBER", "STRING", "IDENT") and tok.text not in KEYWORDS and tok.pos > self.prev().end:
                    self.fail("there is no 'test ? a : b'", tok, fix="write 'if test { a } else { b }'")
                value = self.node(Call, start, name="__try", args=(value,))
            else:
                return value

    def or_else(self, start, value):
        """`value ?? other`, `value ?? return`, `value ?? fail error`"""
        if not self.at("return", "break", "continue", "fail") and not (self.at("panic") and self.next_is(1, "(")):
            if self.at("{") and not self.at_map() and not self.next_is(1, "}"):
                self.fail("'??' takes one value, or return, break, continue or fail",
                          fix="for several steps write 'let x = value else { ... }'")
            found = self.node(MethodCall, start, obj=value, name="__or", args=(self.unary(),))
            self.bare = found
            return found
        name = self.hidden("found")
        pattern = self.a_pattern(start, "enum", variant=PRESENT, bindings=(self.node(PatternBind, start, name=name),))
        arm = self.node(MatchArm, start, pattern=pattern, body_kind="expr", body=self.var(start, name))
        found = self.node(Match, start, scrutinee=value, arms=(arm, self.otherwise(start, (self.statement(False),))))
        self.early_or = found
        return found

    def arguments(self) -> tuple:
        self.expect("(")
        return self.inside(lambda: tuple(self.commas(")", self.argument)))

    def argument(self):
        start = self.peek()
        if self.accept("mut"):
            return self.node(InOutArg, start, expr=self.expression())
        if start.kind == "IDENT" and self.next_is(1, ":"):
            self.i += 2
            return self.node(NamedArg, start, name=start.text, expr=self.argument())
        return self.value()

    def index(self, start, obj):
        """`v[i]`, `v[a..b]`, `v[a..]`, `v[..b]`; a part of a list is the call __cut(v, a, b)."""
        self.expect("[")

        def read():
            first = self.node(Lit, start, value=0) if self.at("..", "..=") else self.expression()
            if not self.at("..", "..="):
                return self.node(Index, start, obj=obj, index=first)
            if self.next_is(1, "]"):
                if self.at("..="):
                    self.fail("'..=' needs an upper bound", self.peek(),
                              fix="write '..' for an open range, or give the last value after '..='")
                self.i += 1
                return self.node(Call, start, name="__cut", args=(obj, first))
            return self.node(Call, start, name="__cut", args=(obj, first, self.open_end(start, self.range_end(start, first)).end))
        found = self.inside(read)
        self.expect("]")
        return found

    def range_end(self, start, first):
        """`first..last` if a range follows, else None."""
        if not self.at("..", "..="):
            return None
        inclusive = self.peek().text == "..="
        self.i += 1
        last = self.binary(0)
        if inclusive and isinstance(last, Lit) and type(last.value) is int and last.value < 100:  # fits any number type
            last, inclusive = replace(last, value=last.value + 1), False
        return self.node(RangeExpr, start, start=first, end=last, inclusive=inclusive)

    def open_end(self, start, found):
        """The same range as `a..b`, for positions: those are never the largest number."""
        if not isinstance(found, RangeExpr) or not found.inclusive:
            return found
        end = self.node(Binary, start, op="+", left=found.end, right=self.node(Lit, start, value=1))
        return replace(found, end=end, inclusive=False)

    # ---- values ----
    def primary(self):
        tok = self.peek()
        if tok.kind == "STRING":
            self.i += 1
            return self.node(Lit, tok, value=tok.text)
        if tok.kind == "CHAR":
            self.i += 1
            return self.node(Lit, tok, value=self.char_value(tok), suffix="u8", char=True)
        if tok.kind == "NUMBER":
            self.i += 1
            return self.node(Lit, tok, value=self.number(tok))
        if self.accept(HOLE):
            return self.node(Call, tok, name=HOLE, args=())
        if tok.kind == "SYM":
            rule = {'f"': self.format, "[": self.list, "{": self.map, "(": self.parenthesis, "|": self.closure}.get(tok.text)
            if rule:
                return rule(tok)
        elif tok.kind == "IDENT":
            rule = {"if": self.if_value, "match": self.match_expression, "true": self.truth, "false": self.truth}.get(tok.text)
            if tok.text == "unsafe" and self.next_is(1, "{"):
                rule = self.unsafe_value
            if rule:
                return rule(tok)
            if tok.text in ("forall", "exists") and self.peek(1).kind == "IDENT" and self.next_is(2, "in"):
                return self.quantifier(tok)
            if tok.text == "old" and self.next_is(1, "("):
                self.i += 1
                return self.node(OldExpr, tok, expr=self.parenthesis(self.peek()))
            return self.named(tok)
        self.fail("the file ends in the middle of an expression" if tok.kind == "EOF" else f"unexpected '{tok.text}'", tok)

    def number(self, tok):
        raw = tok.text.replace("_", "").lower()
        try:
            if raw.startswith(("0x", "0b")):
                return int(raw, 0)
            if "." in raw or "e" in raw:
                value = float(raw)
                if not math.isfinite(value):
                    self.fail(f"literal out of range for float", tok, code=ErrorCode.E103_INVALID_LITERAL)
                return value
            return int(raw)
        except ValueError:
            self.fail(f"'{tok.text}' is not a valid number", tok, code=ErrorCode.E103_INVALID_LITERAL)

    def truth(self, tok):
        self.i += 1
        return self.node(Lit, tok, value=tok.text == "true")

    def quantifier(self, tok):
        self.i += 1
        var = self.value_name("a variable")
        self.expect("in")
        items = self.value()
        self.expect(":")
        return self.node(Quantifier, tok, kind=tok.text, var=var, iterable=items, body=self.expression())

    def if_value(self, tok):
        found = self.as_value(self.if_(tok))
        if found is None:
            self.fail("this 'if' needs a value in every branch", tok, fix="end each branch with a value, and write an 'else'")
        return found

    def unsafe_value(self, tok):
        found = self.as_value(self.unsafe(tok))
        if found is None:
            self.fail("this 'unsafe' block needs a value at its end", tok, fix="end it with a value: 'let p = unsafe { f() }'")
        return found

    def match_expression(self, tok):
        found = self.match_value(self.match())
        if found is None:
            self.fail("this 'match' needs a value in every arm", tok, fix="end each arm with a value, or leave with return, break or fail")
        return found

    def match(self) -> Match:
        start = self.expect("match")
        changes = self.accept("mut")
        value = self.head()
        return self.with_head(False, lambda: self.arms(start, value, changes))

    def arms(self, start, value, changes) -> Match:
        self.expect("{")
        nested, self.nested = self.nested, 0
        outer = set(self.local)
        arms = []
        try:
            while not self.at("}"):
                first = self.peek()
                before_arm = set(self.local)
                patterns = self.alternatives()
                self.expect("=>")
                body = self.block() if self.at("{") and not self.at_map() else (self.statement(False),)
                arms += [self.node(MatchArm, first, pattern=p, body_kind="block", body=body if i == 0 else self.fresh(body))
                         for i, p in enumerate(patterns)]
                self.accept(",")
                self.local = before_arm
            self.expect("}")
        finally:
            self.nested = nested
            self.local = outer
        return self.node(Match, start, scrutinee=value, arms=tuple(arms), inout=changes)

    def parenthesis(self, tok):
        self.expect("(")

        def read():
            first = self.value()
            self.bare = None
            self.early_or = None
            if not self.at(","):
                self.expect(")")
                return first
            self.i += 1
            rest = self.commas(")", self.expression)
            if not rest:
                self.fail("a tuple needs at least two values", tok,
                          fix="write the value without '(,)' for grouping, or add another value like '(a, b)'")
            return self.node(TupleLit, tok, items=(first, *rest))
        return self.inside(read)

    def list(self, tok):
        """`[a, b, c]` and `[x; n]`"""
        self.expect("[")

        def read():
            if self.at("]"):
                return "__list", []
            first = self.expression()
            if self.accept(";"):
                return "__repeat", [first, self.expression()]
            if self.at("for"):
                self.fail("a list is not written with 'for'", fix="write 'items.map(|x| ...)' or 'items.filter(|x| ...)'")
            more = []
            while self.accept(",") and not self.at("]"):
                more.append(self.expression())
            return "__list", [first, *more]
        name, items = self.inside(read)
        self.expect("]")
        return self.node(Call, tok, name=name, args=tuple(items))

    def at_map(self) -> bool:
        """Whether the brace here opens `{key: value}` and not a block."""
        return self.next_is(2, ":") and self.peek(3).text not in ("for", "while")

    def map(self, tok):
        self.expect("{")

        def read():
            items = []
            while not self.at("}"):
                items.append(self.expression())
                if not self.at(":"):
                    self.fail("a map is written {key: value, ...}", fix="write '{\"a\": 1, \"b\": 2}'; a list is '[a, b]', a set '[a, b].to_set()'")
                self.expect(":")
                items.append(self.expression())
                if not self.accept(","):
                    break
            return tuple(items)
        items = self.inside(read)
        self.expect("}")
        return self.node(Call, tok, name="__map", args=items)

    def closure(self, tok):
        """`|x| x + 1`, `|a, b| { ... }`, `|(a, b)| a + b`"""
        self.expect("|")
        params, types, splits, seen = [], [], [], set()

        def add_name(name):
            if name != "_":
                if name in seen:
                    self.fail(f"'{name}' is given twice in this closure", tok,
                              fix="give each parameter a different name",
                              code=ErrorCode.E217_DUPLICATE_DEFINITION)
                seen.add(name)
        while not self.at("|"):
            if self.accept("("):
                names = self.commas(")", lambda: self.value_name("a parameter"))
                for n in names:
                    add_name(n)
                hidden = self.hidden("pair")
                params.append(hidden)
                splits.append((hidden, names))
            else:
                name = self.value_name("a parameter")
                add_name(name)
                params.append(name)
            types.append(self.type(view=True) if self.accept(":") else None)
            if not self.accept(","):
                break
        self.expect("|")
        outer = set(self.local)
        try:
            self.local |= set(params)
            for _hidden, names in splits:
                self.local |= {n for n in names if n != "_"}
            block = False
            if self.at("{") and not self.at_map():
                stmts = self.block()
                before, value = self.split_tail(stmts)
                block = value is None or returns(before)
                body = ((*before, ReturnStmt(span=value.span, node_id=self.new_id(), value=value)) if value is not None else stmts) if block else \
                    self.node(BlockExpr, tok, statements=before, tail=value) if before else value
            else:
                body = self.expression()
            if splits:
                pre = tuple(self.node(TupleLetStmt, tok, names=names, mutable=False, value=self.var(tok, hidden))
                            for hidden, names in splits)
                if block:
                    body = (*pre, *body)
                else:
                    body = self.node(BlockExpr, tok, statements=pre, tail=body)
            return self.node(ClosureExpr, tok, params=tuple(params), types=tuple(types), body=body, is_block=block)
        finally:
            self.local = outer

    def format(self, tok):
        """f"..{x}.." is the call __fmt(..); the checker makes one text of it."""
        self.expect('f"')
        parts = []
        while not self.accept('f"'):
            if self.peek().kind == "STRING":
                self.i += 1
                parts.append(self.node(Lit, self.prev(), value=self.prev().text))
                continue
            brace = self.expect("{")
            value = self.inside(self.expression)
            if self.accept(":"):
                value = self.format_spec(value, brace)
            self.expect("}")
            parts.append(value)
        return self.node(Call, tok, name="__fmt", args=tuple(parts))

    def format_spec(self, value, brace):
        """`{x:>8.2}` is the call __spec(x, ">8.2")."""
        first, text, width = self.peek(), "", ()
        while not self.at("}") and self.peek().kind != "EOF":
            if self.accept("{"):  # {name:<{width}}
                width = (self.expression(),)
                self.expect("}")
                text += "1"
                continue
            text += self.peek().text
            self.i += 1
        if not text or not SPEC.fullmatch(text):
            self.fail(f"unknown format ':{text}'", first, code=ErrorCode.E104_INVALID_SYNTAX,
                      fix="use '{x:.2}' (digits after the point), '{x:>8}', '{x:<8}', '{x:^8}' (width), "
                          "'{x:05}' (zeros in front), '{x:,}' (1,234,567), '{x:x}' (hex) or '{x:c}' (a byte as a character)")
        return self.node(Call, brace, name="__spec", args=(value, self.node(Lit, first, value=text), *width))

    # ---- names ----
    def named(self, tok):
        """A variable, a call, a value of a struct or an enum; `module.name` and `Type.Variant` are one name."""
        if tok.text in PRIMITIVES | {"int", "float"} and self.next_is(1, "."):
            return self.limit(tok)
        parts = [tok.text if tok.text in ("None", "self") else self.name("a value")]
        if tok.text in ("None", "self"):
            self.i += 1
        if parts[0] in OLD_MODULES and self.at(".") and parts[0] not in self.local | self.files and not self.peek(1).text.isupper():
            self.old_module(tok)
        while self.at(".") and self.peek(1).kind == "IDENT" and not (len(parts) == 2 and parts[0] in self.asked) and (
                parts[-1] in self.modules and len(parts) == 1 and parts[-1] not in self.local or self.is_type(parts)):
            self.i += 1
            parts.append(self.peek().text)
            self.i += 1
        last, of_c = parts[-1], self.of_c(parts, self.prev())
        name = "::".join(self.full(p) if type_name(p) else p for p in parts)
        if parts[0] == "Self" and not self.self_type:
            self.fail("'Self' is the type that a method belongs to, and this is no method", tok, fix="write the name of the type")
        if name == "math::PI" or name in ("math::E", "math::TAU"):
            return self.node(Lit, tok, value={"PI": math.pi, "E": math.e, "TAU": math.tau}[last])
        if self.at("[") and self.goes_on() and (type_name(last) and not last.isupper() and not of_c or parts[0] == "ffi"):
            return self.with_types(tok, name)
        if self.at("{") and (type_name(last) or of_c) and last not in self.own_constants and self.goes_on() and not self.in_head:
            return self.struct_value(tok, type_node(self.self_type).head if name == "Self" else name)
        if self.at("(") and self.goes_on():
            if parts[0] == "ffi":
                return self.foreign(tok, name, [])
            known = self.parts.get(parts[0]) if len(parts) == 2 and parts[0] not in self.files else None
            if known is not None and last not in known:
                self.fail(f"'{parts[0]}' has no function '{last}'", tok, code=ErrorCode.E205_UNDEFINED_NAME,
                          fix=hints.in_part(parts[0], last, known))
            args = self.arguments()
            return self.node(Call, tok, name=LIBRARY.get(name, name) if tok.text not in self.own_functions else name, args=args)
        if len(parts) > 1 and type_name(last) and not of_c:
            return self.node(EnumInit, tok, enum_name="::".join(parts[:-1]), variant=last, args=())
        return self.node(Var, tok, name=name)

    def old_module(self, tok):
        """`str.parse(s)` and `math.sqrt(x)`: what a value can do stands behind the value."""
        self.i += 1
        what = self.peek().text
        self.fail(f"there is no '{tok.text}.{what}'", tok, code=ErrorCode.E205_UNDEFINED_NAME, fix=(
            "write 'text.to_int()' to read a number, or f\"{x}\" to make a text" if tok.text == "str" else f"write 'x.{what.split('_')[0]}()'"))

    def is_type(self, parts) -> bool:
        """Whether the names read so far mean a type, whose variant or function follows the point. LIMIT is a constant."""
        name = parts[-1]
        if not type_name(name) or name == "None" or len(parts) == 1 and name in self.own_constants:
            return False
        return not (len(name) > 1 and name.isupper()) or len(parts) == 1 and name in self.own_types or type_name(self.peek(1).text)

    def limit(self, tok):
        """`int.MAX`, `u8.MIN`, `float.EPSILON`"""
        self.i += 2
        head, item = self.full(tok.text), self.peek().text
        self.i += 1
        if head in INT_TYPES and item in ("MIN", "MAX"):
            bits, signed = int(head[1:].replace("size", "64")), head[0] == "i"
            value = (-(1 << bits - 1) if signed else 0) if item == "MIN" else (1 << bits - signed) - 1
            return self.node(Lit, tok, value=value, suffix=head)
        known = {"MAX": sys.float_info.max, "MIN": -sys.float_info.max, "EPSILON": sys.float_info.epsilon}
        if head != "f64" or item not in known:
            self.fail(f"'{tok.text}' has no '{item}'", tok, fix="write 'int.MAX' or 'int.MIN'")
        return self.node(Lit, tok, value=known[item])

    def with_types(self, tok, name):
        """`Vec[Point].new()`"""
        types = self.types_of(name, tok)
        if name.startswith("ffi::"):
            return self.foreign(tok, name, types)
        self.expect(".")
        member = self.name("a function of the type")
        return self.node(Call, tok, name=f"{name}[{','.join(types)}]::{member}", args=self.arguments())

    def struct_value(self, tok, name):
        """`Task { title: "a", owner }`; the last item may be `..other`, which gives the fields that are not written."""
        self.expect("{")

        def read():
            fields = []
            while not self.at("}"):
                first = self.peek()
                if self.accept(".."):
                    fields.append(self.node(FieldInit, first, name="..", value=self.expression()))
                    break
                field = self.name("a field")
                value = self.expression() if self.accept(":") else self.var(first, field)
                fields.append(self.node(FieldInit, first, name=field, value=value))
                self.accept(",")
            return tuple(fields)
        nested, self.nested = self.nested, 0
        saved, self.in_head = self.in_head, False
        fields = read()
        self.nested, self.in_head = nested, saved
        self.expect("}")
        return self.node(StructLit, tok, name=name, fields=fields)

    def foreign(self, tok, name, types):
        """Calls of C: `ffi.with_box_mut[T, R](value, |p| ...)` and the like."""
        args = tuple(replace(a, is_block=False, body=self.node(BlockExpr, tok, statements=a.body, tail=None))
                     if isinstance(a, ClosureExpr) and a.is_block else a for a in self.arguments())
        return self.node(Call, tok, name=name, args=args, type_args=tuple(types))


def type_name(name: str) -> bool:
    return name[:1].isupper()


def returns(node) -> bool:
    """Is there a `return` in these statements, outside closures of their own?"""
    return isinstance(node, ReturnStmt) or not isinstance(node, ClosureExpr) and any(map(returns, children(node)))
