"""Tuples as the keys of maps and sets, which hold them packed into a text; and bytes that are characters of a text.

A byte that comes from a text ('a', `s[0]`, `for c in s`) is a u8 like any other, but it is shown as a character.
"""
from __future__ import annotations

from core.tree import Call, Cast, Compare, ExprStmt, IfExpr, InOutArg, Index, Lit, MethodCall, TupleIndex, TupleLit, Var
from core.types import element, made, split_tuple_types
from sema.forms.rewrite import TEXT


class _KeyMixin:
    def _pair_key(self, typ) -> str | None:
        """The key type of a map or a set whose keys are tuples."""
        key = element(typ, "HashSet", "HashMap") or ""
        return key if key.startswith("(") else None

    def _packed(self, e, typ):
        """A tuple as the text that stands for it in a table: equal tuples give equal texts."""
        lets = []
        whole = self._named(e, lets)
        out, let = self._bind(e, "key", self._new(e, Call, name="String::new", args=()), mutable=True)
        steps = []

        def add(part, kind):
            for i, k in enumerate(split_tuple_types(kind)):
                item = self._new(e, TupleIndex, obj=self._again(part), index=i)
                if k.startswith("("):
                    add(item, k)
                elif k == "String":
                    steps.append(self._new(e, ExprStmt, expr=self._std(e, "key_text", self._new(e, InOutArg, expr=self._var(e, out)), item)))
                else:
                    word = self._choose(e, item, self._number(e, 1), self._number(e, 0)) if k == "bool" else self._new(e, Cast, expr=item, type="i64")
                    steps.append(self._do(e, self._var(e, out), "__push_word", word))
        add(whole, typ)
        return self._block(e, (*lets, let, *steps), self._var(e, out))

    def _unpacked(self, e, text, typ):
        """(statements, the tuple that the variable `text` stands for in a table)"""
        at, let_at = self._bind(e, "at", self._number(e, 0, "usize"), mutable=True)
        steps = [let_at]

        def take(kind):
            items = []
            for k in split_tuple_types(kind):
                if k.startswith("("):
                    items.append(take(k))
                    continue
                pos = self._new(e, InOutArg, expr=self._var(e, at))
                read = self._std(e, "key_text_at" if k == "String" else "key_word_at", self._var(e, text), pos)
                name, step = self._bind(e, "part", read)
                steps.append(step)
                part = self._var(e, name)
                items.append(part if k == "String" else self._new(e, Compare, op="!=", left=part, right=self._number(e, 0)) if k == "bool"
                             else self._new(e, Cast, expr=part, type=k))
            return self._new(e, TupleLit, items=tuple(items))
        whole = take(typ)
        return steps, whole

    def _tuple_keys(self, e, typ):
        """The keys of a table as the tuples that were put in."""
        out, let = self._bind(e, "out", self._empty(e, made("Vec", typ)), mutable=True)
        text = self._hidden(e, "text")
        steps, whole = self._unpacked(e, text, typ)
        keys = self._new(e, MethodCall, obj=e.obj, name="__keys", args=())
        loop = self._loop_over(e, text, keys, *steps, self._do(e, self._var(e, out), "push", whole))
        return self._block(e, (let, loop), self._var(e, out))

    # ---- characters ----
    def _is_char(self, e, scopes) -> bool:
        """Whether this u8 is a character of a text."""
        if isinstance(e, Lit):
            return e.char
        if isinstance(e, Var):
            info = scopes.lookup(e.name)
            return info is not None and info.decl_id in self.now.chars
        if isinstance(e, Index):
            return self.tf.expr_types.get(e.obj.node_id) in TEXT
        if isinstance(e, MethodCall):
            return e.name in ("to_upper", "to_lower", "clone") and self._is_char(e.obj, scopes)
        return isinstance(e, IfExpr) and e.then_expr is not None and self._is_char(e.then_expr, scopes)

    def _char_text(self, e):
        return self._new(e, Lit, value=chr(e.value)) if isinstance(e, Lit) and e.value < 128 else self._std(e, "text_of_byte", e)
