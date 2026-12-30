"""The loops of @gpu functions for the cards of AMD, Intel and others: LLVM written as OpenCL C.

Every driver of a card takes OpenCL C 1.2, and few take anything else. codegen/card.py makes one module of LLVM for all cards, with
all checks; clang optimizes it, and here each instruction becomes a line of C, and each block a label. So there is one set of rules
for what a program means on a card, and nothing in this file knows Kaelo.

A pointer of C says what kind of memory it leads to and one of LLVM need not, so `Kernel._spaces` finds out where each comes from. All
functions with pointers have to be part of the kernel by then. What has no counterpart raises `NotThere`: that loop is for the processor.
"""
from __future__ import annotations

import re
import struct
from functools import cached_property

TOKEN = re.compile(r'\s*([%@]?"[^"]*"|c"[^"]*"|[%@!#][\w.$-]+|[\w.+-]+|\.\.\.|[^\s\w])')
VALUE = re.compile(r'[%@"+\-{\[\d]|c"|f0x|(true|false|null|undef|poison|zeroinitializer|inf|q?nan|getelementptr|inttoptr|ptrtoint|addrspacecast|bitcast)$')
WORDS = {1: "uchar", 8: "uchar", 16: "ushort", 32: "uint", 64: "ulong"}
START = """#pragma OPENCL FP_CONTRACT OFF
#pragma OPENCL EXTENSION cl_khr_int64_extended_atomics : enable
#ifdef cl_khr_fp64
#pragma OPENCL EXTENSION cl_khr_fp64 : enable
#endif
#ifdef BY_DOUBLE  /* this card divides numbers of 32 bits less exactly than the processor */
#define DIV(a, b) ((float)((double)(a) / (double)(b)))
#define ROOT(a) ((float)sqrt((double)(a)))
#else
#define DIV(a, b) ((a) / (b))
#define ROOT(a) sqrt(a)
#endif
"""
# Numbers of 128 bits are pairs, `x` the lower half. Sums that have to fit only at their end need them.
PAIRS = """ulong2 w_add(ulong2 a, ulong2 b) { ulong low = a.x + b.x; return (ulong2)(low, a.y + b.y + (low < a.x)); }
ulong2 w_sub(ulong2 a, ulong2 b) { return (ulong2)(a.x - b.x, a.y - b.y - (a.x < b.x)); }
ulong2 w_mul(ulong2 a, ulong2 b) { return (ulong2)(a.x * b.x, mul_hi(a.x, b.x) + a.x * b.y + a.y * b.x); }
ulong2 w_shl(ulong2 a, uint n) { return n == 0 ? a : n < 64 ? (ulong2)(a.x << n, a.y << n | a.x >> (64 - n)) : (ulong2)(0, a.x << (n - 64)); }
ulong2 w_lshr(ulong2 a, uint n) { return n == 0 ? a : n < 64 ? (ulong2)(a.x >> n | a.y << (64 - n), a.y >> n) : (ulong2)(a.y >> (n - 64), 0); }
ulong2 w_ashr(ulong2 a, uint n) {
  ulong sign = (ulong)((long)a.y >> 63);
  return n == 0 ? a : n < 64 ? (ulong2)(a.x >> n | a.y << (64 - n), (ulong)((long)a.y >> n)) : (ulong2)((ulong)((long)a.y >> (n - 64)), sign);
}
uchar w_ult(ulong2 a, ulong2 b) { return a.y < b.y || a.y == b.y && a.x < b.x; }
uchar w_slt(ulong2 a, ulong2 b) { return (long)a.y < (long)b.y || a.y == b.y && a.x < b.x; }
uchar w_eq(ulong2 a, ulong2 b) { return a.x == b.x && a.y == b.y; }
ulong2 w_urem(ulong2 a, ulong2 b) {
  ulong2 left = 0;
  for (int i = 127; i >= 0; i--) {
    uchar out = left.y >> 63;
    left = w_shl(left, 1);
    left.x |= w_lshr(a, i).x & 1;
    if (out || !w_ult(left, b)) left = w_sub(left, b);
  }
  return left;
}
ulong2 w_udiv(ulong2 a, ulong2 b) {
  ulong2 left = 0, times = 0;
  for (int i = 127; i >= 0; i--) {
    uchar out = left.y >> 63;
    left = w_shl(left, 1);
    left.x |= w_lshr(a, i).x & 1;
    if (out || !w_ult(left, b)) { left = w_sub(left, b); times = w_add(times, w_shl((ulong2)(1, 0), i)); }
  }
  return times;
}
ulong2 w_size(ulong2 a) { return (long)a.y < 0 ? w_sub((ulong2)(0, 0), a) : a; }
ulong2 w_sdiv(ulong2 a, ulong2 b) { ulong2 r = w_udiv(w_size(a), w_size(b)); return (long)(a.y ^ b.y) < 0 ? w_sub((ulong2)(0, 0), r) : r; }
ulong2 w_srem(ulong2 a, ulong2 b) { ulong2 r = w_urem(w_size(a), w_size(b)); return (long)a.y < 0 ? w_sub((ulong2)(0, 0), r) : r; }
"""
COMPARES = {"oeq": "{a} == {b}", "ogt": "{a} > {b}", "oge": "{a} >= {b}", "olt": "{a} < {b}", "ole": "{a} <= {b}", "one": "{a} < {b} || {a} > {b}",
            "ord": "{a} == {a} && {b} == {b}", "ueq": "!({a} < {b} || {a} > {b})", "ugt": "!({a} <= {b})", "uge": "!({a} < {b})", "ult": "!({a} >= {b})",
            "ule": "!({a} > {b})", "une": "{a} != {b}", "uno": "{a} != {a} || {b} != {b}", "true": "1", "false": "0"}
SIGNS = {"eq": "==", "ne": "!=", "gt": ">", "ge": ">=", "lt": "<", "le": "<="}
OF_FLOATS = {"fabs": "fabs", "floor": "floor", "ceil": "ceil", "trunc": "trunc", "rint": "rint", "nearbyint": "rint", "roundeven": "rint", "round": "round",
             "fma": "fma", "copysign": "copysign", "maxnum": "fmax"}
SAYS_NOTHING = ("lifetime.", "assume", "experimental.noalias", "dbg.", "donothing")


class NotThere(Exception):
    """OpenCL C has no such thing."""


class Text:
    """Reads one line of LLVM from left to right."""
    def __init__(self, line):
        self.tokens, self.at, self.aligned = TOKEN.findall(line), 0, []

    def peek(self, ahead=0):
        return self.tokens[self.at + ahead] if self.at + ahead < len(self.tokens) else ""

    def next(self):
        self.at += 1
        if self.at > len(self.tokens):
            raise NotThere("a line that goes on where it should end: " + "".join(self.tokens)[:200])
        return self.tokens[self.at - 1]

    def skip(self, token) -> bool:
        if self.peek() == token:
            self.at += 1
            return True
        return False

    def bracket(self):
        """Goes past one that opens here."""
        depth = 0
        while token := self.next():
            depth += (token in "([{<") - (token in ")]}>")
            if not depth:
                return

    def begins_type(self) -> bool:
        return self.peek() in ("ptr", "float", "double", "half", "void", "{", "[", "<", "label", "metadata") or self.peek()[0:1] == "%" or bool(re.fullmatch(r"i\d+", self.peek()))

    def type(self):
        """A type: "ptr" and its kind, "i32", ("struct", parts), ("array", count, part), "%name"."""
        token = self.next()
        if token == "ptr":
            if self.skip("addrspace"):
                self.next()
                kind = self.next()
                self.next()
                return "ptr" + kind
            return "ptr0"
        if token == "{":
            parts = []
            while not self.skip("}"):
                parts.append(self.type())
                self.skip(",")
            return ("struct", tuple(parts))
        if token == "[":
            count = int(self.next())
            self.next()
            part = self.type()
            self.next()
            return ("array", count, part)
        if token == "<" or token == "half":
            raise NotThere("a vector")
        return token

    def value(self):
        """What stands after its type: a name, a number, or a constant with parts."""
        token = self.next()
        if token in "{[":
            parts = []
            while not self.skip("}" if token == "{" else "]"):
                parts.append(self.operand())
                self.skip(",")
            return ("parts", tuple(parts))
        if token in ("getelementptr", "inttoptr", "ptrtoint", "addrspacecast", "bitcast"):
            raise NotThere("a computed constant")
        return token

    def words(self):
        """Past the words that only tell the optimizer something."""
        while self.peek() and not self.begins_type():
            self.word()

    def word(self):
        if self.next() == "align":
            self.aligned.append(int(self.next()))
        elif self.peek() == "(":
            self.bracket()

    def operand(self):
        self.words()
        t = self.type()
        while self.peek() and not VALUE.match(self.peek()):
            self.word()
        return t, self.value()


class Module:
    def __init__(self, text):
        self.types, self.constants, self.functions = {}, {}, {}
        self.fresh()
        body = None
        for line in text.splitlines():
            line = re.sub(r"\s+;.*$|,? ?!\w.*$| #\d+$", "", line)
            if body is not None:
                if line == "}":
                    body = None
                elif line.strip():
                    body.append(line)
            elif line.startswith("define "):
                name = re.search(r"@([\w.$-]+)\(", line)[1]
                body = []
                self.functions[name] = (line, body)
            elif m := re.match(r'(%(?:[\w.$-]+|"[^"]*")) = type (.*)', line):
                self.types[m[1]] = Text(m[2]).type()
            elif m := re.match(r"(@[\w.$-]+) = .*?\bconstant (.*)", line):
                self.constants[m[1]] = m[2]

    def fresh(self):
        """Another kernel begins, with C types of its own: `made` names them, `shapes` says what they are."""
        self.made, self.shapes = {}, []

    def define(self, key, what) -> str:
        if key not in self.made:
            self.made[key] = f"T{len(self.made)}"
            self.shapes.append(f"typedef struct {{ {what} }} __attribute__((may_alias{', packed' if key[0] == 'loose' else ''})) {self.made[key]};")
        return self.made[key]

    def shape(self, t):
        while isinstance(t, str) and t[0] == "%":
            t = self.types[t]
        return t

    def layout(self, t):
        """(size, alignment) of a type in memory."""
        t = self.shape(t)
        if isinstance(t, str):
            size = 8 if t == "double" or t[:3] == "ptr" else 4 if t == "float" else (int(t[1:]) + 7) // 8
            if size not in (1, 2, 4, 8, 16):
                raise NotThere("a number of odd size in memory")
            return size, size
        if t[0] == "array":
            size, align = self.layout(t[2])
            return size * t[1], align
        at, most = 0, 1
        for part in t[1]:
            size, align = self.layout(part)
            at, most = -(-at // align) * align + size, max(most, align)
        return -(-at // most) * most, most

    def offset(self, t, nth):
        """Where part `nth` of a struct begins."""
        at = 0
        for i, part in enumerate(self.shape(t)[1]):
            size, align = self.layout(part)
            at = -(-at // align) * align
            if i == nth:
                return at
            at += size

    def c(self, t) -> str:
        """The type in C."""
        t = self.shape(t)
        if isinstance(t, str):
            if t in ("float", "double"):
                return t
            if t[:3] == "ptr":
                raise NotThere("an address among other values")
            width = int(t[1:])
            if width > 64 and width != 128:
                raise NotThere(f"a number of {width} bits")
            return "ulong2" if width == 128 else next(c for bits, c in WORDS.items() if bits >= width)
        return self.define(t, f"{self.c(t[2])} a[{t[1]}];" if t[0] == "array" else " ".join(f"{self.c(p)} f{i};" for i, p in enumerate(t[1])))

    def bytes(self, t, v) -> bytes:
        """A constant as it lies in memory."""
        t = self.shape(t)
        size = self.layout(t)[0]
        if v in ("zeroinitializer", "undef", "poison", "null"):
            return bytes(size)
        if isinstance(t, tuple):
            if isinstance(v, str):  # c"..."
                return re.sub(rb"\\([0-9A-Fa-f]{2})", lambda m: bytes([int(m[1], 16)]), v[2:-1].encode("latin-1"))
            out = b""
            for i, (part, x) in enumerate(v[1]):
                if t[0] == "struct":
                    out = out.ljust(self.offset(t, i), b"\0")
                out += self.bytes(part, x)
            return out.ljust(size, b"\0")
        if t in ("float", "double"):
            return struct.pack("<f" if t == "float" else "<d", number(v))
        return (int({"true": "1", "false": "0"}.get(v, v)) & (1 << 8 * size) - 1).to_bytes(size, "little")

    def constant(self, name) -> str:
        text = Text(self.constants[name])
        t = text.type()
        raw = self.bytes(t, text.value())
        raw = raw.ljust(-(-len(raw) // 8) * 8 or 8, b"\0")
        words = ", ".join(f"0x{int.from_bytes(raw[i:i + 8], 'little'):x}UL" for i in range(0, len(raw), 8))
        return f"constant ulong {plain(name)}[{len(raw) // 8}] = {{{words}}};"


def number(v) -> float:
    if m := re.fullmatch(r"f?0x([0-9A-F]+)", v):  # all bits of a number, of 64 of them or of 32
        return struct.unpack(">d" if len(m[1]) > 8 or v[0] == "0" else ">f", bytes.fromhex(m[1].zfill(8 if len(m[1]) <= 8 and v[0] == "f" else 16)))[0]
    if "inf" in v or "nan" in v or "x" in v:
        if m := re.fullmatch(r"([+-]?)inf", v):
            return float(m[1] + "inf")
        if m := re.fullmatch(r"([+-]?)q?nan", v):
            return struct.unpack(">d", bytes([0xff if m[1] == "-" else 0x7f, 0xf8, 0, 0, 0, 0, 0, 0]))[0]
        raise NotThere("the number " + v)
    return float(v)


def plain(name) -> str:
    """A name of LLVM as one of C, never two as the same."""
    return ("v_" if name[0] == "%" else "g_") + re.sub(r"[^A-Za-z0-9]", lambda m: {"_": "__", ".": "_o"}.get(m[0]) or f"_{ord(m[0]):02x}", name[1:].strip('"'))


class Kernel:
    """One function as C."""
    def __init__(self, module, name):
        self.m, self.name = module, name
        head, body = module.functions[name]
        self.loop = " ptx_kernel " in head
        text = Text(head.split(name, 1)[1])
        text.next()
        self.takes, self.given = [], re.search(r"byval\((%[^)]*)\)", head)  # what the kernel gets as a whole, not its address
        while not text.skip(")"):
            t, v = text.operand()
            self.takes.append((t, v))
            text.skip(",")
        before = Text(head[7:head.index("@" + name)])
        before.words()
        self.gives = before.type()
        self.blocks, label = {}, None
        for line in body:
            if m := re.match(r'([\w.$-]+|"[^"]*"):', line):
                label = m[1]
                if label in self.blocks:
                    raise NotThere(f"duplicate block label {label}")
                self.blocks[label] = []
            else:
                if label is None:  # LLVM numbers the first block like a value
                    label = str(sum(v[1:].isdigit() for _, v in self.takes))
                    self.blocks[label] = []
                lines = self.blocks[label]
                if lines and lines[-1].lstrip().startswith("switch") and "]" not in lines[-1]:
                    lines[-1] += " " + line
                else:
                    lines.append(line)
        self.types = {v: t for t, v in self.takes}
        self.phis = {}
        self.code = {}
        for label, lines in self.blocks.items():
            self.phis[label], self.code[label] = [], []
            for line in lines:
                m = re.match(r'\s*(%(?:[\w.$-]+|"[^"]*")) = (.*)', line)
                name, text = (m[1], Text(m[2])) if m else (None, Text(line))
                op = text.next()
                while op in ("tail", "musttail", "notail"):
                    op = text.next()
                if op == "phi":
                    text.words()
                    t, ways = text.type(), {}
                    while text.skip("["):
                        v = text.value()
                        text.next()
                        ways[text.next()[1:]] = v
                        text.next()
                        text.skip(",")
                    self.phis[label].append((name, t, ways))
                    self.types[name] = t
                else:
                    self.code[label].append((name, op, self._read(op, text)))
        self.lines, self.used = [], set()

    def _read(self, op, text):
        """The parts of an instruction."""
        if op in ("load", "alloca"):
            volatile = False
            while not text.begins_type():
                volatile |= text.next() == "volatile"
            t = text.type()
            at, align = None, None
            while text.skip(","):
                if text.skip("align"):
                    align = int(text.next())
                elif text.skip("addrspace"):
                    text.bracket()
                else:
                    at = text.operand()
            return t, at, align, volatile
        if op == "store":
            what = text.operand()
            text.next()
            return what, text.operand(), int(text.tokens[-1]) if "align" in text.tokens else None
        if op == "getelementptr":
            text.words()
            t, rest = text.type(), []
            while text.skip(","):
                rest.append(text.operand())
            return t, rest
        if op == "call":
            text.words()
            gives = text.type()
            if text.peek() == "(":
                text.bracket()
            callee, rest = text.next(), []
            text.next()
            while not text.skip(")"):
                if text.peek() == "":
                    raise NotThere("the call of " + callee)
                if text.peek() == "metadata":
                    return gives, callee, []
                rest.append(text.operand())
                text.skip(",")
            return gives, callee, (*rest, min(text.aligned, default=1)) if callee.startswith("@llvm.mem") else rest
        if op == "br":
            if text.skip("label"):
                return None, text.next()[1:], None
            test = text.operand()
            text.at += 2
            yes = text.next()[1:]
            text.at += 2
            return test, yes, text.next()[1:]
        if op == "switch":
            what = text.operand()
            text.at += 2
            other, cases = text.next()[1:], []
            text.next()
            while not text.skip("]"):
                case = text.operand()
                text.at += 2
                cases.append((case, text.next()[1:]))
            return what, other, cases
        if op == "ret":
            return None if text.skip("void") else text.operand()
        if op in ("icmp", "fcmp"):
            while text.peek(1) and not (text.peek() in COMPARES or text.peek() in SIGNS or text.peek()[1:] in SIGNS and text.peek()[0] in "us"):
                text.next()
            how = text.next()
            a = text.operand()
            text.next()
            return how, a, (a[0], text.value())
        if op in ("extractvalue", "insertvalue"):
            rest = [text.operand()]
            text.next()
            if op == "insertvalue":
                rest.append(text.operand())
                text.next()
            path = []
            while text.peek().isdigit():
                path.append(int(text.next()))
                text.skip(",")
            return rest, path
        if op == "select":
            rest = [text.operand()]
            while text.skip(","):
                rest.append(text.operand())
            return rest
        if op == "unreachable":
            return None
        a = text.operand()
        if text.skip("to"):
            return a, text.type()
        if text.skip(","):
            return a, (a[0], text.value())
        return a, None

    # ---- where addresses lead
    @cached_property
    def spaces(self):
        """name of a pointer -> "global", "private" or "constant"."""
        found, waiting = {}, []
        kinds = {"ptr1": "global", "ptr4": "constant", "ptr5": "private"}
        for t, v in self.takes:
            if t[:3] == "ptr":
                found[v] = "private" if t == "ptr0" else kinds.get(t)
        for label in self.blocks:
            for name, t, ways in self.phis[label]:
                if t[:3] == "ptr":
                    waiting.append((name, list(ways.values())))
            for name, op, parts in self.code[label]:
                if op == "alloca":
                    found[name] = "private"
                elif op == "getelementptr":
                    waiting.append((name, [parts[1][0][1]]))
                elif op in ("addrspacecast", "freeze") and parts[0][0][:3] == "ptr":
                    waiting.append((name, [parts[0][1]]))
                elif op == "select" and parts[1][0][:3] == "ptr":
                    waiting.append((name, [parts[1][1], parts[2][1]]))
        for name in self.m.constants:
            found[name] = "constant"
        changed = True
        while changed:
            changed = False
            for name, sources in waiting:
                kinds = {found[s] for s in sources if s in found}
                if len(kinds) > 1:
                    raise NotThere("an address that leads to one kind of memory or to another")
                if kinds and name not in found:
                    found[name], changed = kinds.pop(), True
        return found

    def space(self, v) -> str:
        if v not in self.spaces:
            raise NotThere("an address from memory")
        return self.spaces[v]

    # ---- values
    def c_type(self, t, name=None) -> str:
        return f"{self.space(name)} uchar *" if isinstance(t, str) and t[:3] == "ptr" else self.m.c(t)

    def value(self, t, v) -> str:
        if isinstance(v, str) and v[0] in "%@":
            if v[0] == "@":
                self.used.add(v)
                return f"((constant uchar *){plain(v)})"
            return plain(v)
        t = self.m.shape(t)
        if isinstance(t, str) and t[:3] == "ptr":
            return "0"
        if isinstance(t, tuple):
            if v in ("zeroinitializer", "undef", "poison"):
                return f"({self.m.c(t)}){{0}}" if isinstance(self.m.shape(t[1][0] if t[0] == "struct" else t[2]), str) else f"({self.m.c(t)}){{{{0}}}}"
            inner = ", ".join(self.value(*x) for x in v[1])
            return f"({self.m.c(t)}){{{{{inner}}}}}" if t[0] == "array" else f"({self.m.c(t)}){{{inner}}}"
        if v in ("undef", "poison", "zeroinitializer"):
            v = "0" if t[0] == "i" else "0.0"
        if t == "float":
            return f"as_float(0x{int.from_bytes(struct.pack('<f', number(v)), 'little'):x}u)"
        if t == "double":
            return f"as_double(0x{int.from_bytes(struct.pack('<d', number(v)), 'little'):x}UL)"
        width = int(t[1:])
        v = int({"true": "1", "false": "0"}.get(v, v)) & (1 << width) - 1
        if width == 128:
            return f"(ulong2)({v & (1 << 64) - 1}UL, {v >> 64}UL)"
        return f"{v}UL" if width > 32 else f"{v}u" if width > 16 else f"({self.m.c(t)}){v}"

    def width(self, t) -> int:
        t = self.m.shape(t)
        if not isinstance(t, str) or not re.fullmatch(r"i\d+", t):
            raise NotThere("a computation with something that is no number")
        return int(t[1:])

    def is_pair(self, t) -> bool:
        return self.m.shape(t) == "i128"

    def room(self, t) -> int:
        if self.width(t) > 64:
            raise NotThere(f"this computation with a number of {self.width(t)} bits")
        return next(bits for bits in (8, 16, 32, 64) if bits >= self.width(t))

    def fit(self, t, text) -> str:
        """Only the bits that the type has: a value of C always lies in a variable with zeros above them."""
        width, room = self.width(t), self.room(t)
        return f"({self.m.c(t)})({text})" if width == room else f"({self.m.c(t)})(({text}) & 0x{(1 << width) - 1:x}{'UL' if width > 32 else 'u'})"

    def signed(self, t, v) -> str:
        width, room = self.width(t), self.room(t)
        name = {8: "char", 16: "short", 32: "int", 64: "long"}[room]
        x = self.value(t, v)
        return f"(({name}){x})" if width == room else f"((({name})({x} << {room - width})) >> {room - width})"

    def wide(self, t, v) -> str:
        """As an unsigned number that C does not make a signed one before it computes with it."""
        return f"((uint){self.value(t, v)})" if self.room(t) < 32 else self.value(t, v)

    def place(self, t, v, align, volatile=False) -> str:
        """What lies at an address."""
        c, kind = self.m.c(t), self.space(v)
        x = self.value("ptr0", v)
        if align and align < self.m.layout(t)[1]:
            return f"(({'volatile ' * volatile}{kind} {self.m.define(('loose', c), c + ' v;')} *){x})->v"
        return f"*({'volatile ' * volatile}{kind} {'' if c[0] == 'T' else 'A_'}{c} *){x}"

    # ---- instructions
    def set(self, name, t, text):
        self.types[name] = t
        self.lines.append(f"  {plain(name)} = {text};")

    def go(self, here, there) -> str:
        """To another block; what its phis are by then."""
        if any(here not in ways for _, _, ways in self.phis[there]):
            raise NotThere(f"phi in {there} has no entry for {here}")
        moves = [(name, t, ways[here]) for name, t, ways in self.phis[there] if ways[here] != name and ways[here] not in ("undef", "poison")]
        names = {name for name, _, _ in moves}
        out, later = [], []
        for i, (name, t, v) in enumerate(moves):
            if v in names:
                out.append(f"{self.c_type(t, name)} t{i} = {self.value(t, v)};")
                later.append(f"{plain(name)} = t{i};")
            else:
                later.append(f"{plain(name)} = {self.value(t, v)};")
        return f"{{ {' '.join([*out, *later, f'goto {self.label(there)};'])} }}"

    def label(self, name) -> str:
        return "b" + plain("%" + name)[1:]

    def write(self) -> str:
        out = []
        for label in self.blocks:
            self.lines = [f"{self.label(label)}:;"]
            for name, op, parts in self.code[label]:
                getattr(self, "do_" + op, None) or self._none(op)
                getattr(self, "do_" + op)(name, parts, label)
            out += self.lines
        names = {name: t for name, t in self.types.items() if name not in {v for _, v in self.takes}}
        declared = [f"  {self.c_type(t, name)}{'' if self.is_pointer(t) else ' '}{plain(name)};" for name, t in names.items()]
        takes = [f"{self.c_type(t, v)} {plain(v)}" for t, v in self.takes]
        if self.given:
            nth = next(i for i, (t, _) in enumerate(self.takes) if t == "ptr0")
            takes[nth] = f"{self.m.define(('given',), f'ulong w[{-(-self.m.layout(self.given[1])[0] // 8)}];')} given"
            declared.append(f"  private uchar *{plain(self.takes[nth][1])} = (private uchar *)&given;")
        head = f"kernel void {self.name}(global ulong *stopped, ulong order, " if self.loop else f"{'void' if self.gives == 'void' else self.m.c(self.gives)} {plain('@' + self.name)}("
        return "\n".join([f"{head}{', '.join(takes)}) {{", *declared, *self.allocas, *out, "}"])

    def is_pointer(self, t) -> bool:
        return isinstance(t, str) and t[:3] == "ptr"

    def _none(self, op):
        raise NotThere(f"the instruction {op}")

    @cached_property
    def allocas(self):
        return []

    def do_alloca(self, name, parts, _label):
        t, _, align, _ = parts
        size = self.m.layout(t)[0]
        self.allocas.append(f"  ulong m{plain(name)}[{max(-(-size // 8), 1)}]{f' __attribute__((aligned({align})))' if (align or 0) > 8 else ''};")
        self.set(name, "ptr0", f"(private uchar *)m{plain(name)}")

    def do_load(self, name, parts, _label):
        t, (_, at), align, volatile = parts
        if at == "@kaelort_stopped":
            return self.set(name, t, "*(volatile global ulong *)stopped")
        text = self.place(t, at, align, volatile)
        self.set(name, t, text + " & 1" if t == "i1" else text)

    def do_store(self, _name, parts, _label):
        (t, v), (_, at), align = parts
        self.lines.append(f"  {self.place(t, at, align)} = {self.value(t, v)};")

    def do_getelementptr(self, name, parts, _label):
        t, ((p, base), *rest) = parts
        at, offset = 0, []
        for i, (it, v) in enumerate(rest):
            shape = self.m.shape(t)
            if i and shape[0] == "struct":
                at += self.m.offset(t, int(v))
                t = shape[1][int(v)]
                continue
            if i:
                t = shape[2]
            size = self.m.layout(t)[0]
            if v[0] == "%":
                offset.append(self.signed(it, v) if self.width(it) == 64 and size == 1 else f"(long){self.signed(it, v)} * {size}")
            else:
                at += int(v) * size
        self.set(name, p, " + ".join([self.value(p, base), *offset, *[f"({at}L)"] * bool(at)]))

    def do_addrspacecast(self, name, parts, _label):
        self.set(name, parts[1], self.value(*parts[0]))

    def do_freeze(self, name, parts, _label):
        self.set(name, parts[0][0], self.value(*parts[0]))

    def do_br(self, _name, parts, label):
        test, yes, no = parts
        self.lines.append(f"  {self.go(label, yes)}" if test is None else f"  if ({self.value(*test)}) {self.go(label, yes)} else {self.go(label, no)}")

    def do_switch(self, _name, parts, label):
        what, other, cases = parts
        self.lines.append(f"  switch ({self.value(*what)}) {{ {' '.join(f'case {self.value(*case)}: {self.go(label, to)}' for case, to in cases)} default: {self.go(label, other)} }}")

    def do_ret(self, _name, parts, _label):
        self.lines.append("  return;" if parts is None else f"  return {self.value(*parts)};")

    def do_unreachable(self, _name, _parts, _label):
        self.lines.append("  return;" if self.gives == "void" else f"  return {self.value(self.gives, 'poison')};")

    def do_icmp(self, name, parts, _label):
        how, (t, a), (_, b) = parts
        if self.is_pointer(t):
            return self.set(name, "i1", f"(ulong){self.value(t, a)} {SIGNS[how[-2:]]} (ulong){self.value(t, b)}")
        if self.is_pair(t):
            return self.set(name, "i1", self.compare_pairs(how, self.value(t, a), self.value(t, b)))
        of = self.signed if how[0] == "s" else self.value
        self.set(name, "i1", f"{of(t, a)} {SIGNS[how[-2:]]} {of(t, b)}")

    def compare_pairs(self, how, a, b) -> str:
        if how in ("eq", "ne"):
            return f"{'!' * (how == 'ne')}w_eq({a}, {b})"
        turned = how[1:] in ("gt", "le")
        return f"{'!' * (how[1:] in ('ge', 'le'))}w_{how[0]}lt({', '.join((b, a) if turned else (a, b))})"

    def do_fcmp(self, name, parts, _label):
        how, a, b = parts
        self.set(name, "i1", COMPARES[how].format(a=self.value(*a), b=self.value(*b)))

    def do_select(self, name, parts, _label):
        test, a, b = parts
        self.set(name, a[0], f"{self.value(*test)} ? {self.value(*a)} : {self.value(*b)}")

    def path(self, t, path) -> tuple:
        text = ""
        for nth in path:
            shape = self.m.shape(t)
            text += f".f{nth}" if shape[0] == "struct" else f".a[{nth}]"
            t = shape[1][nth] if shape[0] == "struct" else shape[2]
        return t, text

    def do_extractvalue(self, name, parts, _label):
        ((t, v),), path = parts
        part, text = self.path(t, path)
        self.set(name, part, self.value(t, v) + text)

    def do_insertvalue(self, name, parts, _label):
        ((t, v), what), path = parts
        if v in ("undef", "poison"):
            self.types[name] = t
        else:
            self.set(name, t, self.value(t, v))
        self.lines.append(f"  {plain(name)}{self.path(t, path)[1]} = {self.value(*what)};")

    def _of_numbers(sign, signed=False):
        pairs = {"+": "add", "-": "sub", "*": "mul", "/": "sdiv" if signed else "udiv", "%": "srem" if signed else "urem"}.get(sign)

        def do(self, name, parts, _label):
            (t, a), (_, b) = parts
            if self.is_pair(t):
                a, b = self.value(t, a), self.value(t, b)
                return self.set(name, t, f"w_{pairs}({a}, {b})" if pairs else f"{a} {sign} {b}")
            of = self.signed if signed else self.wide
            self.set(name, t, self.fit(t, f"{of(t, a)} {sign} {of(t, b)}"))
        return do
    do_add, do_sub, do_mul, do_udiv, do_urem = map(_of_numbers, "+-*/%")
    do_and, do_or, do_xor = map(_of_numbers, "&|^")
    do_sdiv, do_srem = _of_numbers("/", True), _of_numbers("%", True)

    def _shift(sign, signed=False):
        def do(self, name, parts, _label):
            (t, a), (_, b) = parts
            if self.is_pair(t):
                return self.set(name, t, f"w_{'shl' if sign == '<<' else 'ashr' if signed else 'lshr'}({self.value(t, a)}, (uint)({self.value(t, b)}).x)")
            self.set(name, t, self.fit(t, f"{self.signed(t, a) if signed else self.wide(t, a)} {sign} {self.value(t, b)}"))
        return do
    do_shl, do_lshr, do_ashr = _shift("<<"), _shift(">>"), _shift(">>", True)

    def _of_floats(sign):
        def do(self, name, parts, _label):
            (t, a), (_, b) = parts
            a, b = self.value(t, a), self.value(t, b)
            self.set(name, t, f"DIV({a}, {b})" if sign == "/" and t == "float" else f"fmod({a}, {b})" if sign == "%" else f"{a} {sign} {b}")
        return do
    do_fadd, do_fsub, do_fmul, do_fdiv, do_frem = map(_of_floats, "+-*/%")

    def do_fneg(self, name, parts, _label):
        self.set(name, parts[0][0], f"-{self.value(*parts[0])}")

    def do_zext(self, name, parts, _label):
        x = self.value(*parts[0])
        self.set(name, parts[1], f"(ulong2)({x}, 0)" if self.is_pair(parts[1]) else f"({self.m.c(parts[1])}){x}")

    def do_uitofp(self, name, parts, _label):
        self.room(parts[0][0])
        self.set(name, parts[1], f"({parts[1]}){self.value(*parts[0])}")

    def do_trunc(self, name, parts, _label):
        self.set(name, parts[1], self.fit(parts[1], self.value(*parts[0]) + ".x" * self.is_pair(parts[0][0])))

    def do_sext(self, name, parts, _label):
        x = self.signed(*parts[0])
        self.set(name, parts[1], f"(ulong2)((ulong)(long){x}, (ulong)((long){x} >> 63))" if self.is_pair(parts[1]) else self.fit(parts[1], x))

    def do_sitofp(self, name, parts, _label):
        self.set(name, parts[1], f"({parts[1]}){self.signed(*parts[0])}")

    def do_fptosi(self, name, parts, _label):
        self.set(name, parts[1], self.fit(parts[1], f"(long){self.value(*parts[0])}"))

    def do_fptoui(self, name, parts, _label):
        self.set(name, parts[1], self.fit(parts[1], f"(ulong){self.value(*parts[0])}"))

    def do_fpext(self, name, parts, _label):
        self.set(name, parts[1], f"({parts[1]}){self.value(*parts[0])}")
    do_fptrunc = do_fpext

    def do_bitcast(self, name, parts, _label):
        self.set(name, parts[1], f"as_{self.c_type(parts[1])}({self.value(*parts[0])})")

    def do_ptrtoint(self, name, parts, _label):
        self.set(name, parts[1], self.fit(parts[1], f"(ulong){self.value(*parts[0])}"))

    # ---- calls
    def do_call(self, name, parts, _label):
        gives, callee, given = parts
        if callee == "@card_stop":
            self.lines.append(f"  {{ atom_min((volatile global ulong *)stopped, order | get_global_id(0) << 16 | (ulong){self.value(*given[0])}); return; }}")
        elif callee == "@card_round":
            self.set(name, gives, "get_global_id(0)")
        elif callee == "@card_order":
            self.set(name, gives, "order")
        elif callee[1:] in self.m.functions:
            text = f"{plain(callee)}({', '.join(self.value(*g) for g in given)})"
            self.set(name, gives, text) if name else self.lines.append(f"  {text};")
        elif callee.startswith("@llvm."):
            what = callee[6:]
            if not what.startswith(SAYS_NOTHING):
                self.of_llvm(name, gives, what, given)
        else:
            raise NotThere("a call of " + callee)

    def of_llvm(self, name, t, what, given):
        if what.startswith(("memcpy", "memmove", "memset")):
            return self.move(what, given)
        kind, _, rest = what.partition(".")
        v = [self.value(*g) for g in given]
        if kind in OF_FLOATS:
            return self.set(name, t, f"{OF_FLOATS[kind]}({', '.join(v)})")
        if kind == "sqrt":
            return self.set(name, t, f"{'ROOT' if t == 'float' else 'sqrt'}({v[0]})")
        if kind in ("fmuladd", "canonicalize"):
            return self.set(name, t, f"{v[0]} * {v[1]} + {v[2]}" if kind == "fmuladd" else v[0])
        if kind == "expect":
            return self.set(name, t, v[0])
        if kind in ("fptosi", "fptoui") and rest.startswith("sat") and self.width(t) == self.room(t):
            c = self.m.c(t)
            return self.set(name, t, f"{v[0]} != {v[0]} ? ({c})0 : ({c})convert_{c[1:] if kind == 'fptosi' else c}_sat({v[0]})")
        t0 = given[0][0]
        if self.is_pair(t0):
            return self.of_pairs(name, t, kind, rest, v)
        width, room = self.width(t0), self.room(t0)
        s = [self.signed(*g) if self.m.shape(g[0]) == t0 else "" for g in given]
        if kind in ("umin", "umax", "smin", "smax"):
            a, b = v[:2] if kind[0] == "u" else s[:2]
            text = f"{a} {'<' if kind[1:] == 'min' else '>'} {b} ? {v[0]} : {v[1]}"
        elif kind == "abs":
            text = self.fit(t, f"{s[0]} < 0 ? 0u - {self.wide(*given[0])} : {self.wide(*given[0])}")
        elif kind == "ctpop":
            text = f"popcount({v[0]})"
        elif kind == "ctlz":
            text = f"clz({v[0]}) - {room - width}"
        elif kind == "cttz":
            text = f"{v[0]} ? popcount(({self.m.c(t0)})(({v[0]} & (0u - {self.wide(*given[0])})) - 1)) : ({self.m.c(t0)}){width}"
        elif kind in ("ucmp", "scmp"):
            a, b = v[:2] if kind[0] == "u" else s[:2]
            text = self.fit(t, f"({a} > {b}) - ({a} < {b})")
        elif kind in ("fshl", "fshr") and width == room:
            by = f"({v[2]} & {width - 1})"
            a, b = (f"({v[0]} << {by}", f"{v[1]} >> ({width} - {by}))") if kind == "fshl" else (f"({v[1]} >> {by}", f"{v[0]} << ({width} - {by}))")
            text = self.fit(t, f"{by} ? {a} | {b} : {v[kind == 'fshr']}")
        elif kind == "bswap" and width in (16, 32, 64):
            n = width // 8
            text = f"as_{self.m.c(t)}(as_uchar{n}({v[0]}).s{'76543210'[8 - n:]})"
        elif rest.startswith("sat") and kind in ("uadd", "usub", "sadd", "ssub") and width == room:
            of = v if kind[0] == "u" else s
            text = f"({self.m.c(t)}){kind[1:]}_sat({of[0]}, {of[1]})"
        elif rest.startswith("with.overflow"):
            return self.with_overflow(name, t, kind, t0, v, s, given)
        else:
            raise NotThere("llvm." + what)
        self.set(name, t, text)

    def of_pairs(self, name, t, kind, rest, v):
        a, b, *_ = *v, ""
        if kind in ("umin", "umax", "smin", "smax"):
            return self.set(name, t, f"{self.compare_pairs(kind[0] + ('lt' if kind[1:] == 'min' else 'gt'), a, b)} ? {a} : {b}")
        if kind == "abs":
            return self.set(name, t, f"w_size({a})")
        if rest.startswith("with.overflow") and kind in ("sadd", "ssub", "uadd", "usub"):
            self.types[name] = t
            x, minus = plain(name), kind[1:] == "sub"
            over = f"w_ult({a}, {b})" if minus else f"w_ult({x}.f0, {a})"
            if kind[0] == "s":
                over = f"((({a}).y ^ {f'({b}).y' if minus else f'{x}.f0.y'}) & (({a if minus else b}).y ^ {x}.f0.y)) >> 63"
            self.lines += [f"  {x}.f0 = w_{kind[1:]}({a}, {b});", f"  {x}.f1 = {over};"]
            return None
        raise NotThere(f"{kind} of numbers of 128 bits")

    def with_overflow(self, name, t, kind, t0, v, s, given):
        """{the result, whether it does not fit}"""
        width, room, x = self.width(t0), self.room(t0), plain(name)
        a, b = v
        sign = {"add": "+", "sub": "-", "mul": "*"}[kind[1:]]
        self.types[name] = t
        self.lines.append(f"  {x}.f0 = {self.fit(t0, f'{self.wide(*given[0])} {sign} {self.wide(*given[1])}')};")
        r = f"{x}.f0"
        if sign == "*":
            if width <= 32:
                all_of = f"(long){s[0]} * (long){s[1]}" if kind[0] == "s" else f"(ulong){a} * (ulong){b}"
                least, most = (f"-{1 << width - 1}L", f"{(1 << width - 1) - 1}L") if kind[0] == "s" else ("", f"{(1 << width) - 1}UL")
                over = f"{all_of} > {most}" + (f" || {all_of} < {least}" if least else "")
            elif width == 64:
                over = f"mul_hi({a}, {b}) != 0" if kind[0] == "u" else f"mul_hi({s[0]}, {s[1]}) != ((long){r} >> 63)"
            else:
                raise NotThere("a product of odd size")
        elif kind[0] == "u":
            over = f"{r} < {a}" if sign == "+" else f"{a} < {b}"
        else:
            over = f"((({a} ^ {r}) & ({b if sign == '+' else a} ^ {r if sign == '+' else b})) >> {width - 1}) & 1"
        self.lines.append(f"  {x}.f1 = {over};")

    def move(self, what, given):
        (_, to), (t, source), (_, size), *_, aligned = given
        n = self.value("i64", size)
        kind, each = self.space(to), "ulong" if size.isdigit() and not int(size) % 8 and not aligned % 8 and not what.startswith("memset") else "uchar"
        to = f"(({kind} A_{each} *){self.value('ptr0', to)})"
        step = {"ulong": 8, "uchar": 1}[each]
        if what.startswith("memset"):
            self.lines.append(f"  for (ulong k = 0; k < {n}; k++) {to}[k] = {self.value(t, source)};")
            return
        other = self.space(source)
        source = f"(({other} const A_{each} *){self.value('ptr0', source)})"
        upwards = f"for (ulong k = 0; k < {n} / {step}; k++) {to}[k] = {source}[k];"
        if what.startswith("memmove") and kind == other:
            self.lines.append(f"  if ((ulong){to} <= (ulong){source}) {upwards} else for (ulong k = {n} / {step}; k--;) {to}[k] = {source}[k];")
        else:
            self.lines.append("  " + upwards)


def translate(text) -> tuple[str, dict]:
    """The kernels of an optimized module of LLVM as OpenCL C, each only there if `ONLY_` and its name are defined; and what stands in the way of others."""
    module, parts, missing = Module(text), [], {}
    for name, (head, _) in module.functions.items():
        if " ptx_kernel " not in head:
            continue
        module.fresh()
        try:
            wanted, helpers, constants = [name], [], set()
            for one in wanted:
                k = Kernel(module, one)
                body = k.write()
                wanted += [c[1:] for lines in k.code.values() for _, op, p in lines if op == "call" and (c := p[1])[1:] in module.functions and c[1:] not in wanted]
                helpers.insert(0, body)
                constants |= k.used
            parts.append("\n".join([f"#ifdef ONLY_{name}", *module.shapes, *map(module.constant, sorted(constants)), *helpers, "#endif"]))
        except NotThere as why:
            missing[name] = str(why)
    numbers = [f"typedef {c} __attribute__((may_alias)) A_{c};" for c in ("uchar", "ushort", "uint", "ulong", "ulong2", "float")]
    double = ["#ifdef cl_khr_fp64", "typedef double __attribute__((may_alias)) A_double;", "#endif"]
    return "\n".join([START, *[PAIRS] * any(re.search(r"\bw_", p) for p in parts), *numbers, *double, *parts, ""]), missing
