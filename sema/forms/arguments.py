"""Arguments with a name, and those that are left out."""
from __future__ import annotations

from core.tree import NamedArg, Var
from core.diagnostics import ErrorCode


class _ArgumentMixin:
    @staticmethod
    def _holds(e, scopes):
        info = scopes.lookup(e.name) if isinstance(e, Var) else None
        return info.type if info else None

    # ---- arguments ----
    def _arranged(self, args, params, node, entry):
        """Arguments in parameter order, with names resolved and missing ones filled in; `params` are the last ones of the function `entry`."""
        if len(args) == len(params) and not any(isinstance(a, NamedArg) for a in args):
            return args
        names = [p.name.removesuffix("__given") for p in params]
        slots = dict.fromkeys(names)
        plain = [a for a in args if not isinstance(a, NamedArg)]
        hidden = [p.name for p in params if p.name.startswith("__")]
        if len(plain) > len(names):
            return args
        for name, a in zip((n for n in names if n not in hidden or len(plain) == len(names)), plain):
            slots[name] = a
        for a in args[len(plain):] if all(isinstance(a, NamedArg) for a in args[len(plain):]) else ():
            if a.name not in slots:
                self.error(ErrorCode.E210_BAD_CALL, f"there is no parameter '{a.name}'", a,
                           suggested_fix=f"the parameters are {', '.join(n for n in names if n not in hidden)}")
            if slots[a.name] is not None:
                self.error(ErrorCode.E210_BAD_CALL, f"'{a.name}' is given twice", a)
            slots[a.name] = a.expr
        for a in args:
            if isinstance(a, NamedArg) and slots.get(a.name) is not a.expr:
                self.error(ErrorCode.E210_BAD_CALL, "arguments with a name come after the others", a)
        for n, p, typ in zip(names, params, entry["param_types"][-len(params):]):
            if slots[n] is None and p.default is not None:
                slots[n] = self._default(p.default, typ, entry["module_id"], f"{entry['ast'].name}__{n}", node)
        if None in slots.values():
            if any(isinstance(a, NamedArg) for a in args):
                missing = ", ".join(f"'{n}'" for n, v in slots.items() if v is None)
                self.error(ErrorCode.E210_BAD_CALL, f"no value for the parameter {missing}", node)
            return args
        return tuple(slots.values())
