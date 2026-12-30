"""What several threads use at once: AtomicI64, AtomicBool, Mutex[T] and Channel[T]."""
from core.diagnostics import ErrorCode as E
from core.tree import Field, Var
from core.types import args_of, is_a, made
from sema.common import is_borrow_type

ATOMIC = {  # (type of the value, operation): how many values it takes
    ("i64", "load"): 0, ("i64", "store"): 1, ("i64", "compare_exchange"): 2, ("i64", "fetch_add"): 1, ("i64", "fetch_sub"): 1,
    ("i64", "fetch_min"): 1, ("i64", "fetch_max"): 1, ("bool", "load"): 0, ("bool", "store"): 1, ("bool", "swap"): 1,
}


def check(c, e, receiver, op, typ, bad, done):
    inner = args_of(typ)[0] if args_of(typ) else "bool" if typ == "AtomicBool" else "i64"
    if is_borrow_type(inner):
        c.error(E.E230_VIEW_KEPT, f"{typ} cannot store borrowed data", e, suggested_fix="store the text or the list itself")
    if not c.is_send_type(inner):
        c.error(E.E223_NON_SEND_TYPE, f"{inner} cannot cross threads", e)
    channel, mutex = is_a(typ, "Channel"), is_a(typ, "Mutex")
    if not receiver and op == "new":
        return done("chan_new", typ, "usize") if channel else done("mutex_new" if mutex else "atomic_new", typ, inner)
    if not receiver or not isinstance(e.obj, (Var, Field)):
        bad("this value needs a name first: 'let shared = ...'")
    if channel:
        if op == "send":
            return done("chan_send", "void", inner)
        if op == "receive":
            return done("chan_receive", made("Option", inner))
        if op == "close":
            return done("chan_close", "void")
        bad(f"a Channel has send, receive and close, and no '{op}'")
    if mutex:
        if op == "into_inner":
            return done("into_inner", inner)
        bad(f"a Mutex has no '{op}': open it with 'lock x = {e.obj.name} {{ ... }}'")
    given = ATOMIC.get((inner, op))
    if given is None:
        bad(f"{typ} has no '{op}'")
    return done("atomic_cmp" if given == 2 else "atomic_" + op.removeprefix("fetch_"),
                "void" if op == "store" else "bool" if given == 2 else inner, *[inner] * given)
