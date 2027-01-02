"""Arguments with a name, and those that are left out."""
from __future__ import annotations

from core.tree import InOutArg, Lit, NamedArg, Var
from core.diagnostics import ErrorCode
from sema.names.constants import default_helper_name


class _ArgumentMixin:
    # ---- arguments ----
    def _place_arguments(self, args, names, hidden):
        """Slots by parameter name, from positional and named arguments; None if there are more positional arguments than names."""
        slots = dict.fromkeys(names)
        plain = [a for a in args if not isinstance(a, NamedArg)]
        if len(plain) > len(names):
            return None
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
        return slots

    def _arranged(self, args, params, node, entry):
        """Arguments in parameter order, with names resolved and missing ones filled in; `params` are the last ones of the function `entry`."""
        if len(args) == len(params) and not any(isinstance(a, NamedArg) for a in args):
            return args
        names = [p.name.removesuffix("__given") for p in params]
        hidden = [p.name for p in params if p.name.startswith("__")]
        slots = self._place_arguments(args, names, hidden)
        if slots is None:
            return args
        for n, p, typ in zip(names, params, entry["param_types"][-len(params):]):
            if slots[n] is None and p.default is not None:
                identity = f"{entry['module_id']}:{entry.get('canonical') or entry['ast'].name}"
                helper = default_helper_name(identity, f"{entry['ast'].name}__{n}")
                slots[n] = self._default(p.default, typ, entry["module_id"], helper, node)
        if None in slots.values():
            if any(isinstance(a, NamedArg) for a in args):
                missing = ", ".join(f"'{n}'" for n, v in slots.items() if v is None)
                self.error(ErrorCode.E210_BAD_CALL, f"no value for the parameter {missing}", node)
            return args
        return tuple(slots.values())

    def _ordered_call(self, e, ordered, *, receiver=None, receiver_place=False, expected=None):
        """Named arguments evaluate once in source order, then pass in parameter order."""
        if not any(isinstance(a, NamedArg) for a in e.args):
            return None
        raws = [a.expr if isinstance(a, NamedArg) else a for a in e.args]
        types = {id(arg): typ for arg, typ in zip(ordered, expected or ())}
        lets: list = []
        repl: dict[int, object] = {}
        new_receiver = receiver
        if receiver is not None:
            if receiver_place:
                new_receiver = self._fixed(receiver, lets, raws)
            elif not isinstance(receiver, Lit) and (not isinstance(receiver, Var) or self._changed_by(raws, receiver)):
                name, let = self._bind(receiver, "self", receiver)
                lets.append(let)
                new_receiver = self._var(receiver, name)
        for i, raw in enumerate(raws):
            later = raws[i + 1:]
            if isinstance(raw, InOutArg):
                fixed = self._fixed(raw.expr, lets, later)
                if fixed is not raw.expr:
                    repl[id(raw)] = self._new(raw, InOutArg, expr=fixed)
            elif isinstance(raw, Lit) or isinstance(raw, Var) and not self._changed_by(later, raw):
                continue
            else:
                name, let = self._bind(raw, "arg", raw, typ=types.get(id(raw)))
                lets.append(let)
                repl[id(raw)] = self._var(raw, name)
        new_args = tuple(repl.get(id(arg), arg) for arg in ordered)
        return lets, new_args, new_receiver
