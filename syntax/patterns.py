"""Patterns as they are written. What they mean depends on the type of the value: see sema/forms/patterns.py."""
from __future__ import annotations


from core.tree import MatchPattern, PatternBind, bound_names, replace
from core.diagnostics import ErrorCode

PRESENT = "__present"  # the variant Some or Ok, whichever the value has


class PatternParser:
    def a_pattern(self, start, kind, /, **fields) -> MatchPattern:
        return self.node(MatchPattern, start, **{"enum_name": None, "variant": None, "bindings": (), "kind": kind, **fields})

    def pattern(self) -> MatchPattern:
        return self.deeper(self.one_pattern)

    def one_pattern(self) -> MatchPattern:
        start = self.peek()
        if self.accept("fail"):
            return self.a_pattern(start, "fail", bindings=(self.binding(),))
        if self.accept("("):
            parts, comma = [], False
            self.nested += 1
            try:
                while not self.at(")"):
                    parts.append(self.pattern())
                    if self.accept(","):
                        comma = True
                        if self.at(")"):
                            break
                    else:
                        break
                self.expect(")")
            finally:
                self.nested -= 1
            if len(parts) == 1 and comma:
                self.fail("a tuple pattern needs at least two parts", start,
                          fix="write the pattern without '(,)' for grouping, or add another part like '(x, y)'")
            if len(parts) == 1:
                return parts[0]
            names = [n for p in parts for n in bound_names(p)]
            dup = next((n for n in names if names.count(n) > 1), None)
            if dup is not None:
                self.fail(f"'{dup}' stands twice in this pattern", start,
                          fix="give each part a different name", code=ErrorCode.E217_DUPLICATE_DEFINITION)
            return self.a_pattern(start, "tuple", bindings=tuple(parts))
        if self.at("true", "false"):
            self.i += 1
            return self.a_pattern(start, "lit", lit_value=start.text == "true")
        if start.kind == "STRING":
            self.i += 1
            return self.a_pattern(start, "lit", lit_value=start.text)
        if start.kind in ("NUMBER", "CHAR") or self.at("-"):
            low = self.pattern_number()
            if self.at("..", "..="):
                last = self.peek().text == "..="
                self.i += 1
                return self.a_pattern(start, "range", range_lo=low, range_hi=self.pattern_number() - (not last))
            return self.a_pattern(start, "lit", lit_value=low)
        if self.accept("None"):
            return self.a_pattern(start, "enum", variant="None")
        if self.at("mut"):
            self.fail("'mut' cannot be used in a pattern", self.peek(),
                      fix="bind the value with 'let' or 'var' in the arm's block, then change it there")
        name = self.name("a pattern")
        if name == "_":
            return self.a_pattern(start, "wildcard")
        parts = [name]
        while self.accept("."):
            parts.append(self.name("a variant"))
        self.of_c(parts, self.prev())
        if len(parts) == 1 and not name[0].isupper():
            self.local.add(name)
            return self.a_pattern(start, "bind", bind_name=name)
        binds, names = (), ()
        if self.accept("("):
            binds = tuple(self.commas(")", self.binding))
        elif self.at("{") and not self.in_head:
            self.i += 1
            while not self.at("}"):
                if self.at("mut"):
                    self.fail("'mut' cannot be used in a pattern", self.peek(),
                              fix="bind the value with 'let' or 'var' in the arm's block, then change it there")
                part = self.peek()
                names += (self.name("a part of the variant"),)
                self.local.add(part.text)
                binds += (self.binding() if self.accept(":") else self.node(PatternBind, part, name=part.text),)
                self.accept(",")
            self.expect("}")
        named_binds = [n for b in binds for n in bound_names(b)]
        dup = next((n for n in named_binds if named_binds.count(n) > 1), None)
        if dup is not None:
            self.fail(f"'{dup}' stands twice in this pattern", start,
                      fix="give each part a different name", code=ErrorCode.E217_DUPLICATE_DEFINITION)
        return self.a_pattern(start, "enum", enum_name="::".join(parts[:-1]) or None, variant=parts[-1], bindings=binds, names=names)

    def binding(self):
        """A part of a pattern: a plain name stays one, so that simple matches stay simple."""
        found = self.pattern()
        if found.kind == "wildcard":
            return PatternBind(span=found.span, node_id=found.node_id, name="_")
        if found.kind == "bind" and found.guard is None:
            return PatternBind(span=found.span, node_id=found.node_id, name=found.bind_name)
        return found

    def pattern_number(self) -> int:
        minus_tok = self.peek() if self.at("-") else None
        minus = self.accept("-")
        tok = self.peek()
        self.i += 1
        if tok.kind == "CHAR":
            value = self.char_value(tok)
            if minus:
                self.fail("'-' takes a number that can be negative, got u8", minus_tok,
                          fix="write the character without '-', or write its number as a whole number, like -65",
                          code=ErrorCode.E206_BAD_OPERAND)
            return value
        if tok.kind != "NUMBER" or not isinstance(value := self.number(tok), int):
            self.fail("a pattern for numbers is a whole number or a range of them", tok, fix="write 'x if x > 0.5 => ...', or use 'if'")
        return -value if minus else value

    def alternatives(self) -> list[MatchPattern]:
        """`A | B if test` as patterns that each carry the test."""
        found = [self.pattern()]
        while self.accept("|"):
            found.append(self.pattern())
        if self.accept("if"):
            test = self.or_()
            return [replace(p, guard=test if i == 0 else self.fresh(test)) for i, p in enumerate(found)]
        return found
