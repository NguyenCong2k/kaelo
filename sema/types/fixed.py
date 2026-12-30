"""Lists of fixed length: `[T; 16]`, which lies in the variable or struct itself.

It is a value like a struct: a new variable holds one of its own. What a list can do without changing its length is done by
a view of it, so everything here is about the length.
"""
from __future__ import annotations

from core.diagnostics import ErrorCode
from core.tree import Cast, Lit, MethodCall, Unary, render
from core.types import args_of, is_a
from syntax.types import shown
from sema.names import library

CHANGE_LENGTH = {"push", "pop", "insert", "remove", "swap_remove", "clear", "resize", "reserve", "truncate", "extend", "extend_from_slice",
                 "push_front", "pop_front", "retain"}
IN_PLACE = {"as_slice", "as_mut_slice", "__slice", "sort", "swap", "reverse"}  # these know where a list lies, whoever holds it
CHANGE_ITEMS = {"fill", "copy_from_slice"}


class _FixedMixin:
    def _known_number(self, e) -> int | None:
        """The value of a literal or of a constant, which may have been converted."""
        last = self._final(e)
        e = last.expr if isinstance(last, Cast) else last
        if isinstance(e, Lit):
            return e.value if type(e.value) is int else None
        found = self.tf.builtin_calls.get(e.node_id, {})
        return found["value"] if found.get("kind") == "constant" and type(found["value"]) is int else None

    def _check_fixed(self, e, typ, scopes) -> str:
        """`[a, b, c]` and `[x; 3]` where a `typ` of fixed length is wanted."""
        elem, count = args_of(typ)[0], int(args_of(typ)[1])
        if e.name == "__repeat":
            self._check_usize_arg(e.args[1], scopes, "the length of a list")
            given = self._known_number(e.args[1])
            if given is None:
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"this is a {typ}, so its length is known before the program runs", e.args[1],
                           suggested_fix=f"write '[{render(e.args[0])}; {count}]'")
        else:
            given = len(e.args)
        if given != count:
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"this list has {given} item{'s' * (given != 1)}, and a {typ} has {count}", e,
                       suggested_fix=f"write '[value; {count}]' for {count} times the same value")
        for item in e.args if e.name == "__list" else e.args[:1]:
            found = self.check_expr(item, scopes, expected=elem)
            if found != elem:
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"the list holds {elem}, and this is {found}", item,
                           suggested_fix=self._conversion(item, found, elem))
        if e.name == "__repeat" and count > 1 and self.owns(elem) and not self.can_clone(elem):
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"a {elem} cannot be copied, and this takes {count} of them", e.args[0],
                       suggested_fix="write each item: '[a, b, c]'")
        self.tf.builtin_calls[e.node_id] = {"kind": "array_of" if e.name == "__list" else "array_fill", "elem": elem, "len": count}
        return self._store(e, typ)

    def _check_known_index(self, e, typ):
        """A written position is compared with the length here, not when the program runs."""
        if not is_a(typ, "Array"):
            return
        count, index = int(args_of(typ)[1]), e.index
        from_end = isinstance(index, Unary) and index.op == "-" and self._known_number(index.operand)
        at = -from_end if from_end else self._known_number(index)
        if at is not None and not -count <= at < count:
            self.error(ErrorCode.E206_BAD_OPERAND, f"'{render(e.obj)}' has {count} item{'s' * (count != 1)}, and this is position {at}", index,
                       suggested_fix=f"positions count from 0, so the last one is {count - 1}")

    def _on_fixed(self, e: MethodCall, typ, scopes, in_old) -> str:
        """A method of a list of fixed length."""
        elem, count = args_of(typ)
        if e.name in CHANGE_LENGTH:
            self.error(ErrorCode.E206_BAD_OPERAND, f"'{e.name}' changes how many items there are, and a {typ} always has {count}", e,
                       suggested_fix=f"use '{shown(f'Vec[{elem}]')}' for a list that grows or shrinks")
        if part := self._of_named(e, typ, in_old):
            return self._replace(e, part, scopes, in_old)
        if e.name in IN_PLACE:
            return self._check_vec_method(e, elem, scopes)
        if e.name in ("as_ptr", "as_mut_ptr"):
            return library.check(self, e, scopes, typ)
        view = self._new(e, MethodCall, obj=e.obj, name="as_mut_slice" if e.name in CHANGE_ITEMS else "as_slice", args=())
        return self._replace(e, self._new(e, MethodCall, obj=view, name=e.name, args=e.args), scopes, in_old)
