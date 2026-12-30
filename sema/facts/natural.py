"""Recognise a comparison that only says "smaller first" or "larger first".

Lists of numbers of 32 and 64 bits have a faster sort for these two orders than for an arbitrary comparison.
"""
from core.tree import Compare, IfExpr, LetStmt, Lit, MethodCall, Unary, Var

TESTS = {"<": lambda x, y: x < y, ">": lambda x, y: x > y, "<=": lambda x, y: x <= y,
         ">=": lambda x, y: x >= y, "==": lambda x, y: x == y, "!=": lambda x, y: x != y}
NUMBERS = ("i64", "u64", "usize", "f64", "i32", "u32", "f32")


class _Other(Exception):
    """The comparison does something else."""


def natural_order(body, a, b, elem):
    """"up", "down", or None. Only tests between the two parameters are allowed in the body, so its
    value depends on nothing but which one is smaller: three cases tell everything."""
    if elem not in NUMBERS:
        return None

    def side(e):
        """(the parameter, its sign)"""
        if isinstance(e, Unary) and e.op == "-" and elem in ("f64", "f32"):
            name, sign = side(e.operand)
            return name, -sign
        if isinstance(e, Var) and e.name in (a, b):
            return e.name, 1
        raise _Other

    def value(e, env):
        if isinstance(e, Lit) and type(e.value) in (int, bool):
            return e.value
        if isinstance(e, Unary) and e.op == "-" and isinstance(e.operand, Lit):
            return -value(e.operand, env)
        if isinstance(e, Var) and e.name in env and e.name not in (a, b):
            return env[e.name]
        if isinstance(e, IfExpr):
            yes = value(e.test, env)
            for let in e.then_stmts if yes else e.else_stmts:
                if not isinstance(let, LetStmt) or let.mutable or let.name in (a, b):
                    raise _Other
                env = {**env, let.name: value(let.value, env)}
            return value(e.then_expr if yes else e.else_expr, env)
        if isinstance(e, Compare) and e.op in TESTS:
            try:
                (x, sx), (y, sy) = side(e.left), side(e.right)
            except _Other:
                return TESTS[e.op](value(e.left, env), value(e.right, env))
        elif isinstance(e, MethodCall) and e.name == "cmp" and len(e.args) == 1:
            (x, sx), (y, sy) = side(e.obj), side(e.args[0])
        else:
            raise _Other
        if sx != sy:
            raise _Other
        x, y = sx * env[x], sy * env[y]
        return TESTS[e.op](x, y) if isinstance(e, Compare) else (x > y) - (x < y)

    try:
        below, same, above = (value(body, {a: x, b: 1}) for x in (0, 1, 2))
    except _Other:
        return None
    if same < 0 or (below < 0) == (above < 0):
        return None
    return "up" if below < 0 else "down"
