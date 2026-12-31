"""Calls of C functions, and the C functions that @export_c makes."""
from __future__ import annotations

import re

from core.c_abi import Passed, c_ext, signature
from core.layout import ll_type, public
from core.types import slice_elem
from .base import EMPTY


SHIM = "kaelort_c_"  # in front of the name of a C function: a constant with its address


def _parameters(ex: dict, result, takes) -> list[str]:
    params = [result.result_place] if result and not result.pieces else []
    for t, mode, p in zip(ex["param_types"], ex["param_modes"], takes):
        params += ["ptr", "i64"] if slice_elem(t) is not None else ["ptr"] if mode == "inout" else p.parameters if p else \
            [f"{ll_type(t)} {c_ext(t)}".strip()]
    return params + ["..."] * ex["variadic"]


def declaration(name: str, ex: dict, typed, target: str | None = None) -> str:
    """The LLVM line that declares a C function."""
    gives = ex["return_type"]
    result, takes = signature(gives, zip(ex["param_types"], ex["param_modes"]), target or typed.build.target, typed.structs)
    if ex["through"]:
        return f"@{SHIM}{name} = external constant ptr"
    out = result.result if result else c_ext(gives) + ll_type(gives) if gives else "void"
    return f"declare {out} @{name}({', '.join(_parameters(ex, result, takes))})"


def shims(externs) -> list[str]:
    """C that shows the linker what only C can name, by its address: a text for each header."""
    out = {}
    for symbol, ex in externs.items():
        name, reads = ex["ast"].name, ex["ast"].reads
        if ex["through"]:
            out[ex["through"]] = out.get(ex["through"], ex["through"]) + (
                f"static {reads} {SHIM}read_{name}(void) {{ return {name}; }}\nvoid *const {SHIM}{symbol} = (void *)&{SHIM}read_{name};\n" if reads else
                f"extern __typeof__({name}) {name};\nvoid *const {SHIM}{symbol} = (void *)&{name};\n")
    return list(out.values())


class CMixin:
    """C takes and returns a structure in pieces, or by its address; `core/c_abi.py` knows which."""

    c_texts = ()  # copies of texts for the call that is being made

    def c_address(self, name) -> str:
        return self.load("ptr", f"@{SHIM}{name}", 8) if self.typed.externs[name]["through"] else f"@{name}"

    def _c_room(self, p: Passed) -> str:
        """Memory for a structure and for the pieces it is cut into, which may be wider."""
        slot, words = self.fresh_tmp("c"), f"[{(p.size + 7) // 8} x i64]"
        self.add_entry_alloca(f"{slot} = alloca {words}, align {max(8, p.align)}")
        if p.pieces:
            self.store(words, EMPTY, slot, 8)
        return slot

    def _c_word(self, slot, i) -> str:
        return self.let(f"getelementptr inbounds i8, ptr {slot}, i64 {8 * i}") if i else slot

    def _cut(self, p: Passed, t, value) -> list[str]:
        slot = self._c_room(p)
        self.put(t, value, slot)
        return [self.load(piece, self._c_word(slot, i), 8) for i, piece in enumerate(p.pieces)]

    def _join(self, p: Passed, t, pieces) -> str:
        slot = self._c_room(p)
        for i, (piece, value) in enumerate(zip(p.pieces, pieces)):
            self.store(piece, value, self._c_word(slot, i), 8)
        return self.get(t, slot)

    def _lower_extern_c_call(self, name: str, ex: dict, given) -> str:
        gives = ex["return_type"]
        result, takes = signature(gives, zip(ex["param_types"], ex["param_modes"]), self.target, self.structs)
        args, place, outer, self.c_texts = [], None, self.c_texts, []
        if result and not result.pieces:
            place = self._c_room(result)
            args.append(f"{result.result_place} {place}")
        for t, mode, p, arg in zip(ex["param_types"], ex["param_modes"], takes, given):
            if slice_elem(t) is not None:
                start, length = self.lower_slice_value(arg)
                args += [f"ptr {start}", f"i64 {length}"]
            elif mode == "inout":
                args.append(f"ptr {self.address(arg)}")
            elif p is None:
                value = self.lower_expr(arg)
                args.append(f"{self.ll_type(t)} {c_ext(t)}{value}")
            elif p.pieces:
                args += [f"{piece} {x}" for piece, x in zip(p.pieces, self._cut(p, t, self.lower_expr(arg)))]
            else:
                value, slot = self.lower_expr(arg), self._c_room(p)
                self.put(t, value, slot)
                args.append(f"{p.parameters[0]} {slot}")
        args += [f"{self.ll_type(self.tf.expr_types[arg.node_id])} {self.lower_expr(arg)}" for arg in given[len(takes):]]
        shape = ex["variadic"] and ", ".join(re.sub(r"^ptr .*| (?:sign|zero)ext$", lambda m: "ptr" * m[0].startswith("ptr"), p)
                                             for p in _parameters(ex, result, takes))
        out = result.result if result else c_ext(gives) + self.ll_type(gives) if gives else "void"
        call = f"call {out} {f'({shape}) ' if shape else ''}{self.c_address(name)}({', '.join(args)})"
        got = self.emit(call) if out == "void" else self.let(call, "c")
        for text in self.c_texts:
            self.emit(f"call void @kaelort_free(ptr {text})")
        self.c_texts = outer
        if out == "void":
            return self.get(gives, place) if result else ""
        if result is None:
            return got
        return self._join(result, gives, [got] if len(result.pieces) == 1 else
                          [self.let(f"extractvalue {out} {got}, {i}") for i in range(len(result.pieces))])

    def needs_c_wrapper(self, tf) -> bool:
        """C passes a structure in another way than Kaelo does; and where the caller takes stops, somebody has to stand between."""
        if self.config.takes_stops and any(a.name == "export_c" for a in tf.ast.attributes):
            return True
        takes = [tf.param_types.get(p.node_id, p.type) for p in tf.ast.params if p.mode != "inout"]
        return any(a.name == "export_c" for a in tf.ast.attributes) and any(t in self.structs for t in (tf.ast.return_type, *takes))

    def generate_c_wrapper(self) -> list[str]:
        """C arguments in, a call of kaelo_NAME__impl, a C result out."""
        fn, gives = self.fn, self.fn.return_type
        types = [self.tf.param_types.get(p.node_id, p.type) for p in fn.params]
        result, takes = signature(gives, [(t, p.mode) for t, p in zip(types, fn.params)], self.target, self.structs)
        g = type(self)(self.tf, self.typed, self.config, self.result, self.contract_plan)
        g.lines, g.started = ["entry:"], True
        params, args = [], []
        if result and not result.pieces:
            params.append(f"{result.result_place} %result")
        for p, t, c in zip(fn.params, types, takes):
            name = f"%a{p.node_id}"
            if slice_elem(t) is not None:
                params += [f"ptr {'noalias' if p.mode == 'inout' else 'readonly nocapture'} {name}", f"i64 {name}_len"]
                args += [f"ptr {name}", f"i64 {name}_len"]
            elif p.mode == "inout":
                params.append(f"ptr noalias align {self.align_of(t)} {name}")
                args.append(f"ptr {name}")
            elif c is None:
                params.append(f"{self.ll_type(t)} {c_ext(t)}{name}")
                args.append(params[-1])
            else:
                pieces = [f"{name}_{i}" for i in range(len(c.pieces))]
                params += [f"{piece} {x}" for piece, x in zip(c.pieces, pieces)] or [f"{c.parameters[0]} {name}"]
                args.append(f"{g.register(t)} {g._join(c, t, pieces) if pieces else g.get(t, name)}")
        value = g._emit_call(self.internal_symbol(self.canonical, True), gives, args)
        out = "void"
        if result and not result.pieces:
            g.put(gives, value, "%result")
        elif result:
            out, pieces = result.result, g._cut(result, gives, value)
            value = pieces[0]
            if len(pieces) > 1:
                value = "undef"
                for i, (piece, x) in enumerate(zip(result.pieces, pieces)):
                    value = g.let(f"insertvalue {out} {value}, {piece} {x}, {i}")
        elif gives:
            out = c_ext(gives) + self.ll_type(gives)
        gives = "void" if out == "void" else out.split()[-1] if result is None else out
        says = ["", f"; what C calls for {self.canonical}"]
        if not self.config.takes_stops:
            g.emit("ret void" if out == "void" else f"ret {gives} {value}")
            return [*says, f"define {public(self.target)}{out} @kaelo_{self.canonical}({', '.join(params)}) #0 {{", *g.lines, "}"]
        # All that goes in and out lies in one place, so that `kaelort_take` in runtime.c can make this call without knowing what it is.
        params = [re.sub(r"\b(?:noalias|readonly|nocapture) ", "", p) for p in params]
        kinds = [re.match(r"\[[^]]*\]|<[^>]*>|\{[^}]*\}|\S+", p)[0] for p in params] + ["i8" if out == "void" else gives]
        names, frame, work = [p.rpartition(" ")[2] for p in params], f"{{ {', '.join(kinds)} }}", f"@kaelo_{self.canonical}__work"

        def field(i):
            return [f"  %frame{i} = getelementptr inbounds {frame}, ptr %frame, i32 0, i32 {i}"]
        last = len(names)
        return [*says, f"define internal void {work}(ptr %frame) #0 {{", g.lines[0],
                *(x for i, name in enumerate(names) for x in (*field(i), f"  {name} = load {kinds[i]}, ptr %frame{i}")), *g.lines[1:],
                *([] if out == "void" else [*field(last), f"  store {gives} {value}, ptr %frame{last}"]), "  ret void", "}", "",
                f"define {public(self.target)}{out} @kaelo_{self.canonical}({', '.join(params)}) #0 {{", "entry:", f"  %frame = alloca {frame}",
                f"  store {frame} zeroinitializer, ptr %frame",
                *(x for i, name in enumerate(names) for x in (*field(i), f"  store {kinds[i]} {name}, ptr %frame{i}")),
                f"  call i32 @kaelort_take(ptr {work}, ptr %frame)",
                *(["  ret void"] if out == "void" else [*field(last), f"  %value = load {gives}, ptr %frame{last}", f"  ret {gives} %value"]), "}"]
