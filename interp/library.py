"""What the library does in the interpreter, and how much memory it would take."""
from __future__ import annotations

from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal
from fractions import Fraction
import math as _m
import re as _re
import struct as _st
from core.ops import BUILTIN_OPS
from core.types import args_of, is_owned_type

from interp import system
from sema.names.library import APIS
from sema.owners.places import is_place


def _r32(v):
    """Round to the nearest f32, with a single rounding step for integers."""
    if type(v) is int and abs(v) >> 24:
        shift = abs(v).bit_length() - 24
        q, rest = divmod(abs(v), 1 << shift)
        half = 1 << (shift - 1)
        q += rest > half or (rest == half and q & 1)
        v = q << shift if v > 0 else -(q << shift)
    try:
        return _st.unpack("<f", _st.pack("<f", float(v)))[0]
    except OverflowError:
        return _m.copysign(_m.inf, v)


# C math functions return NaN or an infinity where Python raises.
def _c_sqrt(x):
    return _m.sqrt(x) if x >= 0 or x == 0 else _m.nan


def _c_log(x):
    return _m.log(x) if x > 0 else -_m.inf if x == 0 else _m.nan


def _c_exp(x):
    try:
        return _m.exp(x)
    except OverflowError:
        return _m.inf


def _c_trig(f, x):
    return f(x) if _m.isfinite(x) else _m.nan


def _c_pow(x, y):
    try:
        return _m.pow(x, y)
    except (ValueError, OverflowError):
        odd = y == _m.floor(y) and _m.fmod(y, 2.0) != 0
        if x < 0 and y != _m.floor(y):
            return _m.nan
        return _m.copysign(_m.inf, x) if odd else _m.inf


def _c_whole(f, x):
    return _m.copysign(float(f(x)), x) if _m.isfinite(x) else x


def _larger(a, b):
    """The first of two equal ones, as 0.0 and -0.0 are, and a number before what is none."""
    return b if b > a or a != a else a


def _smaller(a, b):
    return b if b < a or a != a else a


_NUMBER = _re.compile(rb"[+-]?(?:(?:[0-9]+\.?[0-9]*|\.[0-9]+)(?:e[+-]?[0-9]+)?|inf|infinity|nan)", _re.I)


def _c_round(x: float) -> float:
    if _m.isnan(x) or _m.isinf(x) or x == 0.0:
        return x
    ax = abs(x)
    t = _m.trunc(ax)
    if ax - t >= 0.5:
        t += 1.0
    return _m.copysign(t, x)


def bits(name, x, width):
    if name == "popcnt":
        return x.bit_count()
    if not x:
        return width
    return (x & -x).bit_length() - 1 if name == "ctz" else width - x.bit_length()


FLOATS = {
    "sqrt": _c_sqrt, "abs": abs, "min": _smaller, "max": _larger, "round": _c_round, "pow": _c_pow, "exp": _c_exp, "ln": _c_log,
    "floor": lambda x: _c_whole(_m.floor, x), "ceil": lambda x: _c_whole(_m.ceil, x),
    "sin": lambda x: _c_trig(_m.sin, x), "cos": lambda x: _c_trig(_m.cos, x),
    "is_nan": _m.isnan, "is_inf": _m.isinf, "is_finite": _m.isfinite,
}


class Resource:
    def __init__(self, vm, size, blocks):
        self.vm = vm
        self.blocks = blocks
        self.size = size
        vm.live_bytes += size
        vm.alloc_count += blocks

    def free(self):
        self.vm.live_bytes -= self.size
        self.vm.free_count += self.blocks
        self.size = self.blocks = 0


class Cell(Resource):
    def __init__(self, vm, value):
        super().__init__(vm, 8, 1)
        self.value, self.holder = value, None  # the branch that has locked it

    def free(self):
        self.vm.destroy(self.value)
        super().free()


class Text(Resource):
    def __init__(self, vm, data=b""):
        self.data = bytearray(data)
        # Up to 24 bytes live beside the header, as in runtime.c.
        self.cap = max(24, len(data))
        super().__init__(vm, 48 + self.cap * (self.cap > 24), 1 + (self.cap > 24))

    def append(self, data):
        need = len(self.data) + len(data)
        if need > self.cap:
            old = self.cap if self.cap > 24 else 0
            if not old:
                self.vm.alloc_count += 1
                self.blocks += 1
            new_cap = self.cap
            while new_cap < need:
                new_cap *= 2
            self.size += new_cap - old
            self.vm.live_bytes += new_cap - old
            self.cap = new_cap
        self.data.extend(data)


def raw(x):
    return bytes(x.data) if isinstance(x, Text) else getattr(x, "variant", x)


def release(vm, pair):
    for x in pair:
        vm.destroy(x)


class Table(Resource):
    # A reference dictionary checks the independently implemented native probe table.
    def __init__(self, vm, n):
        self.cap = 4
        while self.cap < n:
            self.cap *= 2
        self.items = {}
        super().__init__(vm, 32 + 24 * self.cap, 2)

    def insert(self, k, v):
        if raw(k) in self.items:  # the equal key that is there stays
            kept, old = self.items[raw(k)]
            release(self.vm, (k, old))
            k = kept
        if (len(self.items) + 1) * 4 > 3 * self.cap:
            self.vm.alloc_count += 1
            self.vm.free_count += 1
            self.vm.live_bytes += 24 * self.cap
            self.size += 24 * self.cap
            self.cap *= 2
        self.items[raw(k)] = [k, v]

    def clear(self):
        for pair in reversed(self.items.values()):
            release(self.vm, pair)
        self.items.clear()

    def free(self):
        self.clear()
        super().free()


def _four(v, less):
    c1, c2 = less(v[1], v[0]), less(v[3], v[2])
    a, b = (v[1], v[0]) if c1 else (v[0], v[1])
    c, d = (v[3], v[2]) if c2 else (v[2], v[3])
    c3, c4 = less(c, a), less(d, b)
    left = a if c3 else c if c4 else b
    right = d if c4 else b if c3 else c
    if less(right, left):
        left, right = right, left
    return [c if c3 else a, left, right, b if c4 else d]


def _merge(v, less):
    """Both sorted halves of `v` as one list, from both ends; None if the order contradicts itself."""
    n, half = len(v), len(v) // 2
    out, left, right, last_left, last_right = [None] * n, 0, half, half - 1, n - 1
    for i in range(half):
        if less(v[right], v[left]):
            out[i], right = v[right], right + 1
        else:
            out[i], left = v[left], left + 1
        if less(v[last_right], v[last_left]):
            out[n - 1 - i], last_left = v[last_left], last_left - 1
        else:
            out[n - 1 - i], last_right = v[last_right], last_right - 1
    if n % 2:
        if left <= last_left:
            out[half], left = v[left], left + 1
        else:
            out[half], right = v[right], right + 1
    return out if (left, right) == (last_left + 1, last_right + 1) else None


def _insertion(a, start, less):
    for i in range(start, len(a)):
        x = a[i]
        while i > 0 and less(x, a[i - 1]):
            a[i] = a[i - 1]
            i -= 1
        a[i] = x
    return a


def _few(a, less):
    """Sort up to 32 elements as @N.few in codegen.glue does."""
    n = len(a)
    if n < 2:
        return a
    halves = []
    for part in (a[:n // 2], a[n // 2:]):
        size = 8 if n >= 16 else 4 if n >= 8 else 1
        first = _merge(_four(part[:4], less) + _four(part[4:8], less), less) if size == 8 else \
            _four(part[:4], less) if size == 4 else part[:1]
        if first is None:
            return _insertion(a, 1, less)
        halves += _insertion(first + part[size:], size, less)
    return _merge(halves, less) or _insertion(halves, 1, less)


def introsort(a, less):
    """The same comparisons and swaps as codegen.glue.sort_ir, on a Python list."""
    def swap(i, j):
        a[i], a[j] = a[j], a[i]

    def sift(p, root, n):
        while (child := 2 * root + 1) < n:
            if child + 1 < n and less(a[p + child], a[p + child + 1]):
                child += 1
            if not less(a[p + root], a[p + child]):
                return
            swap(p + root, p + child)
            root = child

    def run(p, n, depth, pred):
        while n > 32:
            if not depth:
                for i in range(n + n // 2 - 1, 0, -1):
                    if i >= n:
                        sift(p, i - n, n)
                    else:
                        swap(p, p + i)
                        sift(p, 0, i)
                return
            depth -= 1
            i, j, k = p + n // 4, p + n // 2, p + n // 4 + n // 2
            ij, ik, jk = less(a[i], a[j]), less(a[i], a[k]), less(a[j], a[k])
            swap(p, i if ij != ik else k if ij != jk else j)
            pivot = a[p]
            same = pred is not None and not less(a[pred], pivot)
            m = p
            for r in range(p + 1, p + n):
                left = not less(pivot, a[r]) if same else less(a[r], pivot)
                swap(r, m + 1)
                m += left
            swap(p, m)
            if not same:
                run(p, m - p, depth, pred)
            p, n, pred = m + 1, n - (m - p) - 1, m
        a[p:p + n] = _few(a[p:p + n], less)

    run(0, len(a), 64, None)


def sort_numbers(items, down=False):
    """-0.0 before 0.0, and what is not a number after all numbers, as in the runtime."""
    items.sort(key=lambda x: (x != x, 0.0 if x != x else x, _m.copysign(1, x) if x == 0 else 0), reverse=down)


def _number_text(x, typ: str) -> bytes:
    return (shortest(x, typ == "f32") if typ in ("f32", "f64") else str(int(x))).encode()


def shortest(x: float, single: bool) -> str:
    """The fewest digits that read back as `x`, and of those the nearest; runtime/decimal.c writes the same."""
    from interp.machine import _r32
    if x != x or x in (0.0, float("inf"), float("-inf")):
        return format(x, "g")
    if single:
        n = next(n for n in range(1, 10) if any(_r32(float(s)) == x for s in _near(x, n)))
        text = min((s for s in _near(x, n) if _r32(float(s)) == x), key=lambda s: (abs(Fraction(s) - Fraction(x)), Decimal(s).as_tuple().digits[-1] % 2))
    else:
        text = repr(x)
    sign, digits, exponent = Decimal(text).normalize().as_tuple()
    top, digits = exponent + len(digits) - 1, "".join(map(str, digits))
    if top < -4 or top >= max(len(digits), 6 if single else 15):
        digits = digits[0] + "." * (len(digits) > 1) + digits[1:] + f"e{top:+03}"
    elif exponent >= 0:
        digits += "0" * exponent
    else:
        digits = digits.rjust(1 - exponent, "0")
        digits = digits[:exponent] + "." + digits[exponent:]
    return "-" * sign + digits


def _near(x, n):
    """`x` with n digits, rounded down and up."""
    at = Decimal(x)
    step = Decimal(1).scaleb(at.adjusted() - n + 1)
    return [str(at.quantize(step, rounding=r, context=Context(prec=200))) for r in (ROUND_FLOOR, ROUND_CEILING)]


REACHES_OUT = {kind for effect, _, _, kind in APIS.values() if effect in ("fs", "env", "proc")} | {"read_line", "sleep"}

STDLIB_KINDS = frozenset(entry[3] for entry in APIS.values())


def evaluate(vm, e, tf, env, bi):
    kind = bi["kind"]
    op = kind[4:]
    if op in REACHES_OUT:
        vm.reach_out(op)
    return INTERP_LIB_OPS[kind](vm, e, tf, env, bi)


def _eval_box(vm, e, tf, env, op):
    arg = vm.eval_expr(e.args[0], tf, env)
    if not hasattr(vm, "handles"):
        vm.handles = {}
    if op == "box_into_raw":
        key = object()
        vm.handles[key] = Cell(vm, arg)
        return key
    if op == "with_cstr":
        data = raw(arg)
        if b"\0" in data:
            raise vm._runtime_error("a text for C cannot hold the byte 0", e)
        value = data + b"\0"
    else:
        if arg not in vm.handles:
            raise vm._runtime_error("invalid box", e)
        cell = vm.handles[arg]
        value = cell.value
        if op == "box_from_raw":
            cell.value = None
            cell.free()
            del vm.handles[arg]
            return value
    clo = e.args[1]
    env[clo.node_id] = value
    try:
        return vm.eval_expr(clo.body, tf, env)
    finally:
        updated = env.pop(clo.node_id)
        if op == "with_box_mut":
            cell.value = updated


def _eval_sort(vm, e, tf, env, bi):
    items_at, clo = e.args[0].expr, e.args[1]
    seq = vm.eval_expr(items_at, tf, env)
    n = vm._seq_len(seq)
    (pa, *_a), (pb, *_b) = bi["params"]

    def less(a, b):
        env[pa], env[pb] = vm._copy_value(a), vm._copy_value(b)
        return int(vm.eval_expr(clo.body, tf, env)) < 0
    items = [vm._seq_get(seq, i, e) for i in range(n)]
    if bi["natural"]:
        sort_numbers(items, bi["natural"] == "down")
    else:
        introsort(items, less)
    for i, item in enumerate(items):
        vm._seq_set(seq, i, item, e)
    env.pop(pa, None)
    env.pop(pb, None)
    return None


def _eval_set(vm, op, obj, args, typ, e):
    if op == "set_new":
        return Table(vm, args[0] if args else 0)
    if op == "set_clear":
        return obj.clear()
    if op == "set_keys":
        return _table_keys(vm, obj, typ, e)
    new = raw(args[0]) not in obj.items  # set_insert
    obj.insert(args[0], 1)
    return new


def _eval_atomic(op, obj, args):
    from interp.machine import wrap_int
    old_v = obj.value
    if op == "atomic_cmp":
        if old_v == args[0]:
            obj.value = args[1]
        return old_v == args[0]
    if op in ("atomic_swap", "atomic_store"):
        obj.value = args[0]
    elif op == "atomic_add":
        obj.value = wrap_int(old_v + args[0], "i64")
    elif op == "atomic_sub":
        obj.value = wrap_int(old_v - args[0], "i64")
    elif op == "atomic_min":
        obj.value = min(old_v, args[0])
    elif op == "atomic_max":
        obj.value = max(old_v, args[0])
    return None if op == "atomic_store" else old_v


def _as_value(vm, x, e):
    """What Python calls bytes, str, a tuple or a list of texts, as a value of the program."""
    from interp.machine import _KaeloVec
    if isinstance(x, str):
        return Text(vm, x.encode())
    if isinstance(x, tuple):
        return tuple(_as_value(vm, part, e) for part in x)
    if isinstance(x, int):
        return x
    made = _KaeloVec("u8" if isinstance(x, bytes) else "String", len(x))
    made.data = list(x) if isinstance(x, bytes) else [_as_value(vm, part, e) for part in x]
    return vm._resize(made, e)


def _eval_parse(op, typ, obj, args):
    from interp.machine import EnumValue
    if op == "str_parse_i64":
        s_b = raw(obj if obj is not None else args[0])
        try:
            s_txt = s_b.decode("ascii")
            if not s_txt or s_txt != s_txt.strip() or any(ch.isspace() for ch in s_txt):
                raise ValueError("ws")
            body = s_txt[1:] if s_txt[0] in "+-" else s_txt
            if not body or not body.isdigit():
                raise ValueError("digits")
            v = int(s_txt, 10)
            if v < -(1 << 63) or v > (1 << 63) - 1:
                raise ValueError("range")
            return EnumValue(typ, "Ok", [v])
        except ValueError:
            return EnumValue(typ, "Err", [1])
    if op == "str_parse_f64":
        s_b = raw(obj if obj is not None else args[0])
        try:
            if not _NUMBER.fullmatch(s_b):
                raise ValueError("not a number")
            v = float(s_b.decode("ascii"))
            return EnumValue(typ, "Ok", [v])
        except ValueError:
            return EnumValue(typ, "Err", [1])


def _eval_rng(vm, e, op, obj, args):
    MASK64 = (1 << 64) - 1
    obj[0] = (obj[0] + 0x9E3779B97F4A7C15) & MASK64
    z = obj[0]
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    r = (z ^ (z >> 31)) & MASK64
    if op == "rng_u64":
        return r
    if op == "rng_f64":
        return float(r >> 11) * (1.0 / 9007199254740992.0)
    lo, hi = int(args[0]), int(args[1])
    if hi <= lo:
        raise vm._runtime_error("range_i64(low, high) needs low < high", e)
    return lo + int(r % (hi - lo))


def _eval_text(vm, op, obj, args):
    from interp.machine import EnumValue
    from interp.machine import SliceView
    if op == "new": return Text(vm)
    if op == "from_str": return Text(vm, args[0])
    if op == "str_clone": return Text(vm, raw(obj))
    if op == "as_str": return raw(obj)
    if op == "as_bytes":
        b = list(raw(obj))
        return SliceView(b, 0, len(b), "u8")
    if op == "push_str": return obj.append(args[0])
    if op in ("push_i64", "push_u64", "push_f64", "push_f32"): return obj.append(_number_text(args[0], op[5:]))
    if op == "push_word": return obj.append((int(args[0]) & (1 << 64) - 1).to_bytes(8, "little"))
    if op == "word_at": return int.from_bytes(raw(obj)[args[0]:args[0] + 8], "little", signed=True)
    if op == "push_byte": return obj.append(bytes([int(args[0]) & 0xFF]))
    if op == "str_contains": return raw(args[0]) in raw(obj)
    if op == "str_starts_with": return raw(obj).startswith(raw(args[0]))
    if op == "str_ends_with": return raw(obj).endswith(raw(args[0]))
    if op in ("str_find", "str_find_last"):
        idx = (raw(obj).find if op == "str_find" else raw(obj).rfind)(raw(args[0]))
        if idx < 0:
            return EnumValue("Option[usize]", "None", [])
        return EnumValue("Option[usize]", "Some", [idx])
    if op == "len": return len(obj.items if isinstance(obj, Table) else obj.data if isinstance(obj, Text) else obj)
    if op == "cmp": return int(raw(obj) > raw(args[0])) - int(raw(obj) < raw(args[0]))
    if op == "eq": return raw(obj) == raw(args[0])


def _table_keys(vm, table, typ, e):
    from interp.machine import _KaeloVec
    vec = _KaeloVec(args_of(typ)[0], len(table.items))
    vec.data += (vm.duplicate(k, e) for k, _v in table.items.values())
    return vm._resize(vec, e)


def _eval_map(vm, e, op, typ, obj, args):
    from interp.machine import EnumValue
    from interp.machine import _KaeloVec
    if op == "map_new": return Table(vm, args[0] if args else 0)
    if op == "map_clear":
        obj.clear()
        return None
    if op == "map_keys":
        return _table_keys(vm, obj, typ, e)
    if op == "insert":
        obj.insert(args[0], args[1])
        return None
    if op == "contains": return raw(args[0]) in obj.items
    if op == "remove":
        pair = obj.items.pop(raw(args[0]), None)
        if pair is None: return False
        release(vm, pair)
        return True
    pair = obj.items.get(raw(args[0]))
    if pair is None: return EnumValue(typ, "None", [])
    return EnumValue(typ, "Some", [pair[1] if op == "look" else vm.duplicate(pair[1], e)])

# ---- standard-library operation handlers (one registry keyed by APIS operation kind) ----

def _op_eval_args(vm, e, tf, env):
    on = (e.obj,) if hasattr(e, "obj") else ()
    vals = vm.eval_all((*on, *getattr(e, "args", ())), tf, env)
    obj = vals.pop(0) if on else None
    return obj, vals


def _op_env_args(vm, e, tf, env, bi):
    from interp.machine import _KaeloVec
    typ = tf.expr_types[e.node_id]
    parts = [x.encode() for x in getattr(vm, "argv", ())]
    v = _KaeloVec("String", len(parts))
    v.data = [Text(vm, part) for part in parts]
    return vm._resize(v, e)


def _op_env_var(vm, e, tf, env, bi):
    import os
    from interp.machine import EnumValue
    typ = tf.expr_types[e.node_id]
    _, args = _op_eval_args(vm, e, tf, env)
    key = raw(args[0]).decode(errors="replace")
    if key not in os.environ:
        return EnumValue(typ, "None", [])
    return EnumValue(typ, "Some", [Text(vm, os.environ[key].encode())])


def _op_read_line(vm, e, tf, env, bi):
    import sys
    from interp.machine import EnumValue
    typ = tf.expr_types[e.node_id]
    line = sys.stdin.buffer.readline()
    if not line:
        return EnumValue(typ, "None", [])
    return EnumValue(typ, "Some", [Text(vm, system.text_lossy(line.removesuffix(b"\n").removesuffix(b"\r")).encode())])


def _op_eprintln(vm, e, tf, env, bi):
    import sys
    _, args = _op_eval_args(vm, e, tf, env)
    if vm.verbose:
        print(raw(args[0]).decode(errors="replace"), file=sys.stderr)
    return None


def _op_print(vm, e, tf, env, bi):
    op = bi["kind"][4:]
    _, args = _op_eval_args(vm, e, tf, env)
    vm.write(raw(args[0]).decode("utf-8", errors="replace"), line=op == "println_str")
    return None


def _op_ask(vm, e, tf, env, bi):
    op = bi["kind"][4:]
    _, args = _op_eval_args(vm, e, tf, env)
    return system.asks(op, raw(args[0]))


def _op_work(vm, e, tf, env, bi):
    from interp.machine import EnumValue
    op = bi["kind"][4:]
    typ = tf.expr_types[e.node_id]
    _, args = _op_eval_args(vm, e, tf, env)
    well, made = system.work(op, [[raw(w).decode() for w in vm._items(x)] if op == "proc_run" and i else bytes(vm._items(raw(x)))
                                  for i, x in enumerate(args)])
    return EnumValue(typ, "Ok" if well else "Err", [_as_value(vm, made, e)])


def _op_secret_differ(vm, e, tf, env, bi):
    _, args = _op_eval_args(vm, e, tf, env)
    return int(raw(args[0]) != raw(args[1]))


def _op_secret_wipe(vm, e, tf, env, bi):
    _op_eval_args(vm, e, tf, env)  # argument expressions can have side effects or trap; native lowers them too
    return None


def _op_exit(vm, e, tf, env, bi):
    _, args = _op_eval_args(vm, e, tf, env)
    raise SystemExit(int(args[0]))


def _op_sleep(vm, e, tf, env, bi):
    import time
    _, args = _op_eval_args(vm, e, tf, env)
    if vm.slept is not None:
        vm.slept += max(args[0], 0) + 1e-6  # a little longer, as always: so no rounding makes it shorter
        return None
    time.sleep(max(args[0], 0))
    return None


def _op_now(vm, e, tf, env, bi):
    import time
    ahead = vm.slept or 0
    return time.monotonic() + ahead


def _op_clock_ns(vm, e, tf, env, bi):
    import time
    ahead = vm.slept or 0
    return time.monotonic_ns() + int(ahead * 1e9)


def _op_clock_unix(vm, e, tf, env, bi):
    import time
    ahead = vm.slept or 0
    return int(time.time() + ahead)


def _op_clock_local(vm, e, tf, env, bi):
    import time
    ahead = vm.slept or 0
    return system.on_the_wall(time.time() + ahead)


def _op_random_unit(vm, e, tf, env, bi):
    return vm.random.random()


def _op_random_between(vm, e, tf, env, bi):
    _, args = _op_eval_args(vm, e, tf, env)
    return vm.random.randint(*args)


INTERP_OPS = {
    "env_args": _op_env_args,
    "env_var": _op_env_var,
    "println_str": _op_print,
    "print_str": _op_print,
    "eprintln": _op_eprintln,
    "read_line": _op_read_line,
    "fs_read": _op_work,
    "fs_write": _op_work,
    "fs_append": _op_work,
    "fs_list": _op_work,
    "fs_make_folder": _op_work,
    "fs_remove": _op_work,
    "fs_move": _op_work,
    "fs_copy": _op_work,
    "fs_size": _op_work,
    "fs_modified": _op_work,
    "fs_is_link": _op_ask,
    "fs_temp_folder": _op_work,
    "fs_is_folder": _op_ask,
    "read_bytes": _op_work,
    "write_bytes": _op_work,
    "fs_exists": _op_ask,
    "clock_ns": _op_clock_ns,
    "clock_unix": _op_clock_unix,
    "clock_local": _op_clock_local,
    "now": _op_now,
    "sleep": _op_sleep,
    "proc_run": _op_work,
    "exit": _op_exit,
    "random_unit": _op_random_unit,
    "random_between": _op_random_between,
    "secret_differ": _op_secret_differ,
    "secret_wipe": _op_secret_wipe,
}
if set(INTERP_OPS) != STDLIB_KINDS:
    raise RuntimeError(f"interp stdlib registry drift: missing={sorted(STDLIB_KINDS - set(INTERP_OPS))} extra={sorted(set(INTERP_OPS) - STDLIB_KINDS)}")


# ---- non-stdlib library operation handlers (keyed by the full builtin kind) ----

def _lib_args(vm, e, tf, env):
    on = (e.obj,) if hasattr(e, "obj") else ()
    args = vm.eval_all((*on, *getattr(e, "args", ())), tf, env)
    obj = args.pop(0) if on else None
    return obj, args


def _lib_eval_with_args(vm, e, tf, env, body):
    obj, args = _lib_args(vm, e, tf, env)
    return body(vm, e, tf, env, obj, args)


def _lib_c_text(vm, e, tf, env, bi):
    return raw(vm.eval_expr(e.args[0], tf, env)) + b"\0"


def _lib_box(vm, e, tf, env, bi):
    from interp.machine import _KaeloVec
    value = vm.eval_expr(e.args[0], tf, env)
    box = vm._resize(_KaeloVec(args_of(tf.expr_types[e.node_id])[0], 1), e)
    box.push(value)
    return box


def _lib_take(vm, e, tf, env, bi):
    typ = tf.expr_types[e.node_id]
    read, write = vm._locate(e.args[0], tf, env)
    value = read()
    if not is_owned_type(typ, vm.typed.owning_structs):
        return value
    if isinstance(value, list):
        taken = vm._struct(typ, list(value))
        value[:] = [vm.GIVEN] * len(value)
        return taken
    write(vm.GIVEN)
    return value


def _lib_copy(vm, e, tf, env, bi):
    from interp.machine import _EVAL
    value = _EVAL[type(e)](vm, e, tf, env)
    return Text(vm, raw(value)) if tf.expr_types[e.node_id] == "String" else vm.duplicate(value, e)


def _lib_pointer(vm, e, tf, env, bi):
    from interp.machine import _KaeloVec
    value = vm.eval_expr(e.obj, tf, env)
    if bi["kind"] == "lib_is_null":
        return value is None
    if isinstance(value, _KaeloVec) and not value.cap:
        return None
    return value


def _lib_addr(vm, e, tf, env, bi):
    from core.tree import InOutArg
    arg = e.args[0]
    return [vm.eval_expr(arg.expr if isinstance(arg, InOutArg) else arg, tf, env)]


def _lib_cptr_to_slice(vm, e, tf, env, bi):
    p, n = (vm.eval_expr(a, tf, env) for a in e.args)
    if p is None and n:
        raise vm._runtime_error("nothing lies behind this pointer: it is None", e)
    p = [] if p is None else p
    return vm._make_slice(p, 0, n, args_of(tf.expr_types[e.node_id])[0], e)


def _lib_from_cstr(vm, e, tf, env, bi):
    from interp.machine import EnumValue, _KaeloVec
    typ = tf.expr_types[e.node_id]
    p = vm.eval_expr(e.args[0], tf, env)
    if p is not None:
        buf = bytes(p.data if isinstance(p, _KaeloVec) else p).split(b"\0", 1)[0]
        try:
            buf.decode("utf-8")
            return EnumValue(typ, "Ok", [Text(vm, buf)])
        except UnicodeError:
            pass
    return EnumValue(typ, "Err", [1])


def _lib_box_raw(vm, e, tf, env, bi):
    return _eval_box(vm, e, tf, env, bi["kind"][4:])


def _lib_literal(vm, e, tf, env, bi):
    return e.value.encode("utf-8")


def _lib_sort_by(vm, e, tf, env, bi):
    return _eval_sort(vm, e, tf, env, bi)


def _lib_set_new(vm, e, tf, env, bi):
    _, args = _lib_args(vm, e, tf, env)
    return Table(vm, args[0] if args else 0)


def _lib_set_clear(vm, e, tf, env, bi):
    obj, _args = _lib_args(vm, e, tf, env)
    obj.clear()
    return None


def _lib_set_keys(vm, e, tf, env, bi):
    obj, _args = _lib_args(vm, e, tf, env)
    return _table_keys(vm, obj, tf.expr_types[e.node_id], e)


def _lib_set_insert(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    new = raw(args[0]) not in obj.items
    obj.insert(args[0], 1)
    return new


def _lib_shared_new(vm, e, tf, env, bi):
    _obj, args = _lib_args(vm, e, tf, env)
    return Cell(vm, args[0])


def _lib_into_inner(vm, e, tf, env, bi):
    obj, _args = _lib_args(vm, e, tf, env)
    value, obj.value = obj.value, None
    obj.free()
    return value


def _lib_chan(vm, e, tf, env, bi):
    from interp.machine import EnumValue
    from interp.crew import evaluate as with_channel
    obj, args = _lib_args(vm, e, tf, env)
    args = [vm._copy_value(a) for a in args]
    op = bi["kind"][4:]
    on = (obj,) if hasattr(e, "obj") else []
    return with_channel(vm, op, on + args, e, lambda *x: EnumValue(tf.expr_types[e.node_id], "Some" if x else "None", list(x)))


def _lib_atomic(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    return _eval_atomic(bi["kind"][4:], obj, args)


def _lib_try(vm, e, tf, env, bi):
    from interp.machine import EnumValue, _ReturnSignal
    _obj, args = _lib_args(vm, e, tf, env)
    res = args[0]
    ret_t = bi.get("return_type") or tf.ast.return_type
    if bi.get("is_option"):
        if res.variant == "None":
            raise _ReturnSignal(EnumValue(ret_t, "None", []))
        return res.fields[0]
    if res.variant == "Err":
        raise _ReturnSignal(EnumValue(ret_t, "Err", res.fields))
    return res.fields[0]


def _lib_variant(vm, e, tf, env, bi):
    obj, _args = _lib_args(vm, e, tf, env)
    if not is_place(e.obj):
        vm.destroy(obj)
    return obj.variant.lower() == bi["kind"].rpartition("_")[2]


def _lib_unwrap_or(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    default_v = args[0]
    if obj.variant in ("Some", "Ok"):
        vm.destroy(default_v)
        return obj.fields[0]
    vm.destroy(obj)
    return default_v


def _lib_utf8(vm, e, tf, env, bi):
    from interp.machine import EnumValue
    _obj, args = _lib_args(vm, e, tf, env)
    try:
        data = bytes(args[0])
        data.decode("utf-8")
    except (ValueError, OverflowError):
        return EnumValue(tf.expr_types[e.node_id], "Err", [1])
    return EnumValue(tf.expr_types[e.node_id], "Ok", [Text(vm, data)])


def _lib_text_fixed(vm, e, tf, env, bi):
    _obj, args = _lib_args(vm, e, tf, env)
    return Text(vm, f"{args[0]:.{args[1]}f}".encode())


def _lib_text_number(vm, e, tf, env, bi):
    _obj, args = _lib_args(vm, e, tf, env)
    return Text(vm, _number_text(args[0], bi["kind"][9:]))


def _lib_trim(vm, e, tf, env, bi):
    obj, _args = _lib_args(vm, e, tf, env)
    return raw(obj).strip()


def _lib_cut(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    if not 0 <= args[0] <= args[1] <= len(raw(obj)):
        raise vm._runtime_error(f"slice {args[0]}..{args[1]} is outside a text of {len(raw(obj))} bytes", e)
    if any(0 < i < len(raw(obj)) and raw(obj)[i] & 0xC0 == 0x80 for i in args):
        raise vm._runtime_error(f"slice {args[0]}..{args[1]} cuts a character in two", e)
    return raw(obj)[args[0]:args[1]]


def _lib_hole(vm, e, tf, env, bi):
    raise vm._runtime_error("this part is not written yet", e)


def _lib_panic(vm, e, tf, env, bi):
    _obj, args = _lib_args(vm, e, tf, env)
    raise vm._runtime_error("panic: " + raw(args[0]).decode("utf-8", "replace"), e)


def _lib_split(vm, e, tf, env, bi):
    from interp.machine import _KaeloVec
    obj, args = _lib_args(vm, e, tf, env)
    if not raw(args[0]):
        raise vm._runtime_error("split() needs a separator that is not empty", e)
    parts = raw(obj).split(raw(args[0]))
    v = _KaeloVec("String", len(parts))
    v.data = [Text(vm, part) for part in parts]
    return vm._resize(v, e)


def _lib_parse(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    return _eval_parse(bi["kind"][4:], tf.expr_types[e.node_id], obj, args)


def _lib_rng_seed(vm, e, tf, env, bi):
    _obj, args = _lib_args(vm, e, tf, env)
    return [int(args[0]) & ((1 << 64) - 1)]


def _lib_rng(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    return _eval_rng(vm, e, bi["kind"][4:], obj, args)


def _lib_text(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    return _eval_text(vm, bi["kind"][4:], obj, args)


def _lib_map_new(vm, e, tf, env, bi):
    _obj, args = _lib_args(vm, e, tf, env)
    return Table(vm, args[0] if args else 0)


def _lib_map_clear(vm, e, tf, env, bi):
    obj, _args = _lib_args(vm, e, tf, env)
    obj.clear()
    return None


def _lib_map_keys(vm, e, tf, env, bi):
    obj, _args = _lib_args(vm, e, tf, env)
    return _table_keys(vm, obj, tf.expr_types[e.node_id], e)


def _lib_map_insert(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    obj.insert(args[0], args[1])
    return None


def _lib_map_contains(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    return raw(args[0]) in obj.items


def _lib_map_remove(vm, e, tf, env, bi):
    obj, args = _lib_args(vm, e, tf, env)
    pair = obj.items.pop(raw(args[0]), None)
    if pair is None:
        return False
    release(vm, pair)
    return True


def _lib_map_get(vm, e, tf, env, bi):
    from interp.machine import EnumValue
    obj, args = _lib_args(vm, e, tf, env)
    pair = obj.items.get(raw(args[0]))
    if pair is None:
        return EnumValue(tf.expr_types[e.node_id], "None", [])
    return EnumValue(tf.expr_types[e.node_id], "Some", [pair[1] if bi["kind"] == "lib_look" else vm.duplicate(pair[1], e)])


def _lib_stdlib(vm, e, tf, env, bi):
    return INTERP_OPS[bi["kind"][4:]](vm, e, tf, env, bi)


INTERP_LIB_OPS = {
    **{kind: _lib_stdlib for kind in ("lib_env_args", "lib_env_var", "lib_println_str", "lib_print_str", "lib_eprintln",
       "lib_read_line", "lib_fs_read", "lib_fs_write", "lib_fs_append", "lib_fs_list", "lib_fs_make_folder", "lib_fs_remove",
       "lib_fs_move", "lib_fs_copy", "lib_fs_size", "lib_fs_modified", "lib_fs_is_link", "lib_fs_temp_folder", "lib_fs_is_folder",
       "lib_read_bytes", "lib_write_bytes", "lib_fs_exists", "lib_clock_ns", "lib_clock_unix", "lib_clock_local", "lib_now",
       "lib_sleep", "lib_proc_run", "lib_exit", "lib_random_unit", "lib_random_between", "lib_secret_differ", "lib_secret_wipe")},
    "lib_c_text": _lib_c_text,
    "lib_box": _lib_box,
    "lib_take": _lib_take,
    "lib_copy": _lib_copy,
    "lib_is_null": _lib_pointer,
    "lib_as_ptr": _lib_pointer,
    "lib_as_mut_ptr": _lib_pointer,
    "lib_addr": _lib_addr,
    "lib_cptr_to_slice": _lib_cptr_to_slice,
    "lib_from_cstr": _lib_from_cstr,
    "lib_box_into_raw": _lib_box_raw,
    "lib_box_from_raw": _lib_box_raw,
    "lib_with_box_mut": _lib_box_raw,
    "lib_with_cstr": _lib_box_raw,
    "lib_literal": _lib_literal,
    "lib_sort_by": _lib_sort_by,
    "lib_set_new": _lib_set_new,
    "lib_set_clear": _lib_set_clear,
    "lib_set_keys": _lib_set_keys,
    "lib_set_insert": _lib_set_insert,
    "lib_set_remove": _lib_map_remove,
    "lib_set_contains": _lib_map_contains,
    "lib_atomic_new": _lib_shared_new,
    "lib_mutex_new": _lib_shared_new,
    "lib_into_inner": _lib_into_inner,
    "lib_chan_new": _lib_chan,
    "lib_chan_send": _lib_chan,
    "lib_chan_receive": _lib_chan,
    "lib_chan_close": _lib_chan,
    "lib_atomic_load": _lib_atomic,
    "lib_atomic_store": _lib_atomic,
    "lib_atomic_cmp": _lib_atomic,
    "lib_atomic_swap": _lib_atomic,
    "lib_atomic_add": _lib_atomic,
    "lib_atomic_sub": _lib_atomic,
    "lib_atomic_min": _lib_atomic,
    "lib_atomic_max": _lib_atomic,
    "lib_try": _lib_try,
    "lib_opt_is_some": _lib_variant,
    "lib_opt_is_none": _lib_variant,
    "lib_res_is_ok": _lib_variant,
    "lib_res_is_err": _lib_variant,
    "lib_unwrap_or": _lib_unwrap_or,
    "lib_utf8": _lib_utf8,
    "lib_text_fixed": _lib_text_fixed,
    "lib_text_i64": _lib_text_number,
    "lib_text_u64": _lib_text_number,
    "lib_text_f64": _lib_text_number,
    "lib_text_f32": _lib_text_number,
    "lib_trim": _lib_trim,
    "lib_cut": _lib_cut,
    "lib_hole": _lib_hole,
    "lib_panic": _lib_panic,
    "lib_split": _lib_split,
    "lib_str_parse_i64": _lib_parse,
    "lib_str_parse_f64": _lib_parse,
    "lib_rng_seed": _lib_rng_seed,
    "lib_rng_u64": _lib_rng,
    "lib_rng_f64": _lib_rng,
    "lib_rng_range": _lib_rng,
    "lib_new": _lib_text,
    "lib_from_str": _lib_text,
    "lib_str_clone": _lib_text,
    "lib_as_str": _lib_text,
    "lib_as_bytes": _lib_text,
    "lib_push_str": _lib_text,
    "lib_push_i64": _lib_text,
    "lib_push_u64": _lib_text,
    "lib_push_f64": _lib_text,
    "lib_push_f32": _lib_text,
    "lib_push_word": _lib_text,
    "lib_push_byte": _lib_text,
    "lib_word_at": _lib_text,
    "lib_str_contains": _lib_text,
    "lib_str_starts_with": _lib_text,
    "lib_str_ends_with": _lib_text,
    "lib_str_find": _lib_text,
    "lib_str_find_last": _lib_text,
    "lib_len": _lib_text,
    "lib_cmp": _lib_text,
    "lib_eq": _lib_text,
    "lib_map_new": _lib_map_new,
    "lib_map_clear": _lib_map_clear,
    "lib_map_keys": _lib_map_keys,
    "lib_insert": _lib_map_insert,
    "lib_contains": _lib_map_contains,
    "lib_remove": _lib_map_remove,
    "lib_get": _lib_map_get,
    "lib_look": _lib_map_get,
}
LIB_KINDS = frozenset(kind for kind in BUILTIN_OPS if kind.startswith("lib_"))
if set(INTERP_LIB_OPS) != LIB_KINDS:
    raise RuntimeError(f"interp library registry drift: missing={sorted(LIB_KINDS - set(INTERP_LIB_OPS))} extra={sorted(set(INTERP_LIB_OPS) - LIB_KINDS)}")
