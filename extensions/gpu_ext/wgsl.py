"""WebGPU / WGSL compute shader + JSON binding descriptor generator for Kaelo @gpu kernels."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from core.tree import (
    AssignStmt, Binary, BoolOp, BreakStmt, Call, Cast, Compare, CompoundAssignStmt, ContinueStmt, ExprStmt,
    Field, ForStmt, IfExpr, IfStmt, Index, LetStmt, Lit, MethodCall, ParallelForStmt, RangeExpr, ReturnStmt, StructLit,
    Unary, Var, WhileStmt,
)
from core.diagnostics import Diagnostic
from core.types import slice_elem

WGSL_SCALAR = {
    "f32": "f32",
    "i32": "i32",
    "u32": "u32",
    "usize": "u32",  # buffer lengths and indices are 32-bit in WebGPU
    "bool": "bool",
}

WGSL_NUMBERS = {
    **{name: name for name in ("sqrt", "abs", "min", "max", "floor", "ceil", "sin", "cos", "pow", "exp")}, "ln": "log",
    "round": "kaelo_round",  # WGSL round() is half-to-even
    "popcnt": "countOneBits", "ctz": "countTrailingZeros", "clz": "countLeadingZeros",
}


# The keywords and reserved words of the WGSL specification, and the built-in names that a kernel here may use.
WGSL_RESERVED = frozenset("""alias break case const const_assert continue continuing default diagnostic discard else enable false fn for if let loop
override requires return struct switch true var while NULL Self abstract active alignas alignof as asm asm_fragment async attribute auto
await become cast catch class co_await co_return co_yield coherent column_major common compile compile_fragment concept const_cast
consteval constexpr constinit crate debugger decltype delete demote demote_to_helper do dynamic_cast enum explicit export extends extern
external fallthrough filter final finally friend from fxgroup get goto groupshared highp impl implements import inline instanceof
interface layout lowp macro macro_rules match mediump meta mod module move mut mutable namespace new nil noexcept noinline
nointerpolation non_coherent noncoherent noperspective null nullptr of operator package packoffset pass patch pixelfragment precise
precision premerge priv protected pub public readonly ref regardless register reinterpret_cast require resource restrict self set shared
sizeof smooth snorm static static_assert static_cast std subroutine super target template this thread_local throw trait try type typedef
typeid typename typeof union unless unorm unsafe unsized use using varying virtual volatile wgsl where with writeonly yield
array atomic bool f32 f16 i32 u32 vec2 vec3 vec4 mat2x2 mat3x3 mat4x4 ptr sampler texture buffer form main
abs min max clamp floor ceil round sin cos pow exp log sqrt sign trunc select""".split())


def _plain(name: str) -> str:
    """A name of the program as WGSL accepts it."""
    return name + "_" if name in WGSL_RESERVED or name.startswith("_") else name

ROUND_HELPER = """fn kaelo_round(x: f32) -> f32 {
    let t = trunc(x);
    return select(t, t + sign(x), abs(x - t) >= 0.5);
}
"""


def _wgsl_type(t: str, structs: dict) -> str:
    if t in WGSL_SCALAR:
        return WGSL_SCALAR[t]
    if t in structs:
        return t
    raise ValueError(f"WGSL has no {t}; use f32, i32, u32, usize or bool in kernels for this backend")


def _storage_type(t: str, structs: dict) -> str:
    """Type of buffer data. Its layout is shared with the host, so sizes must match."""
    if t == "bool":
        raise ValueError("WGSL buffers cannot hold bool; use i32 or u32")
    if t == "usize":
        raise ValueError("a usize element is 8 bytes on the host but 4 in WGSL; use u32")
    if t in structs:
        for _fn, ft in structs[t]:
            _storage_type(ft, structs)
    return _wgsl_type(t, structs)


def _is_range_literal(e):
    return isinstance(e, Lit) and isinstance(e.value, int) and not isinstance(e.value, bool)


class _WgslFuncEmitter:
    def __init__(self, tf, typed, is_kernel: bool, globals_: dict[int, str]):
        self.tf = tf
        self.fn = tf.ast
        self.typed = typed
        self.structs = typed.structs
        self.is_kernel = is_kernel
        self.globals = globals_  # kernel parameter -> WGSL expression
        self.lines: list[str] = []
        self.ind = "    "
        self.n = 0
        self.loops: list[str | None] = []
        self.names: dict[int, str] = {}
        self.outside = {text.partition(".")[0].strip("(") for text in globals_.values()}  # a variable of the same name would hide them

    def name(self, decl, raw: str) -> str:
        """A name for this variable only: in Kaelo a second 'let x' may follow the first one."""
        if decl not in self.names:
            plain = _plain(raw)
            name, n = plain, 1
            while name in self.names.values() or name in self.outside:
                n += 1
                name = f"{plain}_{n}"
            self.names[decl] = name
        return self.names[decl]

    def fresh(self, prefix: str) -> str:
        self.n += 1
        return f"kaelo_{prefix}{self.n}"

    def line(self, text: str):
        self.lines.append(self.ind + text)

    def captured(self, build):
        """Run build() and return its value with the statements it needed."""
        saved, self.lines = self.lines, []
        old, self.ind = self.ind, self.ind + "    "
        value = build()
        out, self.lines, self.ind = self.lines, saved, old
        return value, out

    def _wty(self, t: str) -> str:
        return _wgsl_type(t, self.structs)

    def expr(self, e) -> str:
        typ = self.tf.expr_types.get(e.node_id, "")
        if isinstance(e, Lit):
            if isinstance(e.value, bool):
                return "true" if e.value else "false"
            if typ in ("f32", "f64"):
                s = repr(float(e.value))
                if "." not in s and "e" not in s and "E" not in s:
                    s += ".0"
                return f"f32({s})"
            wt = self._wty(typ)
            return f"{wt}({int(e.value)})"
        if isinstance(e, Var):
            decl = self.tf.resolved.get(e.node_id)
            return self.globals.get(decl) or self.name(decl, e.name)
        if isinstance(e, Unary) and e.op == "-" and _is_range_literal(e.operand):
            return f"{self._wty(typ)}({-int(e.operand.value)})"
        if isinstance(e, Unary):
            v = self.expr(e.operand)
            if e.op == "not":
                return f"(!({v}))"
            return f"({e.op}({v}))"
        if isinstance(e, Binary):
            op = {"+%": "+", "-%": "-", "*%": "*"}.get(e.op, e.op)
            right = self.expr(e.right)
            if op in ("<<", ">>"):
                right = f"u32({right})"  # WGSL shift amounts are always u32
            return f"({self.expr(e.left)} {op} {right})"
        if isinstance(e, Compare):
            return f"({self.expr(e.left)} {e.op} {self.expr(e.right)})"
        if isinstance(e, BoolOp):
            op = "&&" if e.op == "and" else "||"
            left = self.expr(e.left)
            right, need = self.captured(lambda: self.expr(e.right))
            if not need:
                return f"({left} {op} {right})"
            res = self.fresh("b")
            self.line(f"var {res}: bool = {left};")
            self.line(f"if ({res if e.op == 'and' else '!' + res}) {{")
            self.lines.extend(need)
            self.line(f"    {res} = {right};")
            self.line("}")
            return res
        if isinstance(e, Cast):
            return f"{self._wty(typ)}({self.expr(e.expr)})"
        if isinstance(e, Field):
            ot = self.tf.expr_types[e.obj.node_id]
            if e.name == "len" and slice_elem(ot) is not None:
                if isinstance(e.obj, Var) and self.tf.resolved.get(e.obj.node_id) in self.globals:
                    return self.globals[self.tf.resolved[e.obj.node_id], "len"]
                raise ValueError("WGSL helpers cannot take slices; index the buffer in the kernel")
            return f"{self.expr(e.obj)}.{_plain(e.name)}"
        if isinstance(e, Index):
            return f"{self.expr(e.obj)}[{self.expr(e.index)}]"
        if isinstance(e, StructLit):
            fields = self.structs[typ]
            vals = {fi.name: self.expr(fi.value) for fi in e.fields}
            args = ", ".join(vals[fn] for fn, _ft in fields)
            return f"{typ}({args})"
        if isinstance(e, IfExpr):
            if e.then_expr is None or e.else_expr is None:
                raise ValueError("every branch of an if expression in a kernel must produce a value")
            # A real branch: select() would evaluate both sides, including bad indices.
            test = self.expr(e.test)
            res = self.fresh("v")
            self.line(f"var {res}: {self._wty(typ)};")
            for head, stmts, tail in ((f"if ({test}) {{", e.then_stmts, e.then_expr),
                                      ("} else {", e.else_stmts, e.else_expr)):
                self.line(head)

                def branch(stmts=stmts, tail=tail):
                    for st in stmts:
                        self.stmt(st, self.ind)
                    self.line(f"{res} = {self.expr(tail)};")
                self.lines.extend(self.captured(branch)[1])
            self.line("}")
            return res
        if isinstance(e, MethodCall) and e.node_id not in self.tf.method_calls:
            if e.name not in WGSL_NUMBERS:
                raise ValueError(f"WGSL has no .{e.name}()")
            return f"{WGSL_NUMBERS[e.name]}({', '.join(self.expr(x) for x in (e.obj, *e.args))})"
        if isinstance(e, Call):
            target = self.tf.call_targets.get(e.node_id, e.name)
            return f"kaelo_dev_{target}({', '.join(self.expr(a) for a in e.args)})"
        raise ValueError(f"unsupported expression {type(e).__name__} in WGSL")

    def stmt(self, s, ind: str):
        old, self.ind = self.ind, ind
        try:
            self._stmt(s, ind)
        except ValueError as why:  # the innermost statement is where it stands
            why.span = getattr(why, "span", None) or s.span
            raise
        self.ind = old

    def _jump(self, s, word: str):
        label = s.label
        if label is not None and self.loops and self.loops[-1] != label:
            raise ValueError(f"WGSL cannot {word} to the outer loop '{label}'")
        self.line(word + ";")

    def _stmt(self, s, ind: str):
        if isinstance(s, LetStmt):
            t = self.tf.decl_types[s.node_id]
            kw = "var" if s.mutable else "let"
            value = self.expr(s.value)
            self.lines.append(f"{ind}{kw} {self.name(s.node_id, s.name)}: {self._wty(t)} = {value};")
        elif isinstance(s, AssignStmt):
            value = self.expr(s.value)
            self.lines.append(f"{ind}{self.expr(s.target)} = {value};")
        elif isinstance(s, CompoundAssignStmt):
            value = self.expr(s.value)
            if s.op in ("<<", ">>"):
                value = f"u32({value})"
            self.lines.append(f"{ind}{self.expr(s.target)} {s.op}= {value};")
        elif isinstance(s, ExprStmt):
            self.lines.append(f"{ind}{self.expr(s.expr)};")
        elif isinstance(s, ReturnStmt):
            if s.value is None:
                self.lines.append(f"{ind}return;")
            else:
                value = self.expr(s.value)
                self.lines.append(f"{ind}return {value};")
        elif isinstance(s, IfStmt):
            test = self.expr(s.test)
            self.lines.append(f"{ind}if ({test}) {{")
            for st in s.then_body:
                self.stmt(st, ind + "    ")
            if s.else_body:
                self.lines.append(f"{ind}}} else {{")
                for st in s.else_body:
                    self.stmt(st, ind + "    ")
            self.lines.append(f"{ind}}}")
        elif isinstance(s, ForStmt):
            if not isinstance(s.iterable, RangeExpr):
                raise ValueError("WGSL inner for-loop supports integer ranges")
            vt = self.tf.loop_var_types.get(s.node_id, "usize")
            wt = self._wty(vt)
            lo = self.expr(s.iterable.start)
            hi = self.expr(s.iterable.end)
            if s.iterable.inclusive:
                raise ValueError("an inner for-loop on the GPU is written 'a..b', without the last number")
            v, end = self.name(s.node_id, s.var), self.fresh("end")
            self.lines.append(f"{ind}let {end}: {wt} = {hi};")  # the bound is evaluated once
            self.lines.append(f"{ind}for (var {v}: {wt} = {lo}; {v} < {end}; {v} = {v} + {wt}(1)) {{")
            self.loops.append(s.label)
            for st in s.body:
                self.stmt(st, ind + "    ")
            self.loops.pop()
            self.lines.append(f"{ind}}}")
        elif isinstance(s, WhileStmt):
            test, need = self.captured(lambda: self.expr(s.test))
            self.lines.append(f"{ind}loop {{")
            self.lines.extend(need)
            self.lines.append(f"{ind}    if (!({test})) {{ break; }}")
            self.loops.append(s.label)
            for st in s.body:
                self.stmt(st, ind + "    ")
            self.loops.pop()
            self.lines.append(f"{ind}}}")
        elif isinstance(s, BreakStmt):
            self._jump(s, "break")
        elif isinstance(s, ContinueStmt):
            self._jump(s, "continue")
        elif isinstance(s, ParallelForStmt):
            lo = self.expr(s.iterable.start)
            hi = self.expr(s.iterable.end)
            v = self.name(s.node_id, s.var)
            self.lines.append(f"{ind}let {v}: u32 = _gid.x + u32({lo});")
            self.lines.append(f"{ind}if ({v} >= u32({hi})) {{ return; }}")
            for st in s.body:
                self.stmt(st, ind)
        else:
            raise ValueError(f"unsupported statement {type(s).__name__} in WGSL")


def _collect_helpers(typed, gpu_fns: list[str]) -> list[str]:
    seen = set(gpu_fns)
    order: list[str] = []

    def visit(cname: str):
        tf = typed.functions.get(cname)
        if tf is None:
            return
        for tgt in tf.call_targets.values():
            if tgt not in seen and tgt in typed.functions:
                seen.add(tgt)
                visit(tgt)
                order.append(tgt)

    for g in gpu_fns:
        visit(g)
    return order


def generate_wgsl(typed, gpu_fns: list[str], workgroup_size: int = 64) -> tuple[str, dict[str, Any]]:
    lines = ["// Kaelo WebGPU WGSL Compute Shader (auto-generated from TypedIR)", ""]
    helpers = _collect_helpers(typed, gpu_fns)
    used: set[str] = set()

    def use(t):
        if t in typed.structs and t not in used:
            used.add(t)
            for _fn, ft in typed.structs[t]:
                use(ft)
    for name in (*gpu_fns, *helpers):
        tf = typed.functions[name]
        for t in (*tf.decl_types.values(), *tf.expr_types.values()):
            use(slice_elem(t) or t)
    for sname, fields in typed.structs.items():
        if sname not in used:
            continue
        lines.append(f"struct {sname} {{")
        for fn, ft in fields:
            lines.append(f"    {_plain(fn)}: {_wgsl_type(ft, typed.structs)},")
        lines.append("};")
        lines.append("")

    # Emit device helper functions
    for h in helpers:
        tf = typed.functions[h]
        em = _WgslFuncEmitter(tf, typed, is_kernel=False, globals_={})
        pstr = ", ".join(f"{em.name(p.node_id, p.name)}: {_wgsl_type(tf.param_types.get(p.node_id, p.type), typed.structs)}"
                         for p in tf.ast.params)
        rt = tf.ast.return_type
        ret_s = f" -> {_wgsl_type(rt, typed.structs)}" if rt else ""
        lines.append(f"fn kaelo_dev_{h}({pstr}){ret_s} {{")
        for st in tf.ast.body:
            em.stmt(st, "    ")
        lines.extend(em.lines)
        lines.append("}")
        lines.append("")

    descriptor_kernels, lists = [], set()
    # For single-file WGSL module, emit each @gpu kernel in its own bind group index (0, 1, ...)
    for group_idx, gname in enumerate(gpu_fns):
        tf = typed.functions[gname]
        fn = tf.ast
        uniform_specs = []
        storage_specs = []
        # Module-scope names are shared by all kernels of the file, so prefix them.
        globals_: dict[int, str] = {}
        params_var = f"kaelo_params_{gname}"
        fields_taken = {_plain(p.name) for p in fn.params}
        for p in fn.params:
            pt = tf.param_types.get(p.node_id, p.type)
            se = slice_elem(pt)
            if se is not None:
                var = f"{gname}_{p.name}"
                while var in lists:  # `a` of the kernel `f_g`, and `g_a` of the kernel `f`
                    var += "_"
                lists.add(var)
                globals_[p.node_id] = var
                size = f"{p.name}_len"
                while size in fields_taken:
                    size += "_"
                fields_taken.add(size)
                globals_[p.node_id, "len"] = f"{params_var}.{size}"
                storage_specs.append({
                    "name": p.name, "var": var,
                    "access": "read_write" if p.mode == "inout" else "read",
                    "elem_kaelo": se,
                    "elem_wgsl": _storage_type(se, typed.structs),
                })
                uniform_specs.append({"name": size, "kaelo_type": "usize", "wgsl_type": "u32"})
            else:
                # WGSL uniforms cannot hold bool: pass 0/1 as u32.
                wt = "u32" if pt in ("bool", "usize") else _storage_type(pt, typed.structs)
                field = _plain(p.name)
                uniform_specs.append({"name": field, "kaelo_type": pt, "wgsl_type": wt})
                globals_[p.node_id] = (f"({params_var}.{field} != 0u)" if pt == "bool"
                                       else f"{params_var}.{field}")

        bindings_meta = []
        next_binding = 0
        if uniform_specs:
            pstruct = f"KaeloParams_{gname}"
            lines.append(f"struct {pstruct} {{")
            # A struct in a uniform begins at a multiple of 16, and so does what follows it.
            offset, after_struct = 0, False
            for u in uniform_specs:
                fields = typed.structs.get(u["kaelo_type"])
                if fields and any(ft in typed.structs for _fn, ft in fields):
                    raise ValueError(f"kernel parameter '{u['name']}': a struct inside a struct cannot be a uniform; "
                                     "pass its fields, or a Slice[T]")
                aligned = bool(fields) or after_struct
                if aligned:
                    offset = (offset + 15) // 16 * 16
                u["offset"], u["size"] = offset, 4 * len(fields or (u,))  # every scalar here has 4 bytes
                offset += u["size"]
                after_struct = bool(fields)
                lines.append(f"    {'@align(16) ' if aligned else ''}{u['name']}: {u['wgsl_type']},")
            lines.append("};")
            lines.append(f"@group({group_idx}) @binding({next_binding}) var<uniform> {params_var}: {pstruct};")
            bindings_meta.append({
                "group": group_idx, "binding": next_binding, "name": params_var,
                "kind": "uniform", "size": (offset + 15) // 16 * 16, "fields": uniform_specs,
            })
            next_binding += 1

        for st in storage_specs:
            lines.append(
                f"@group({group_idx}) @binding({next_binding}) "
                f"var<storage, {st['access']}> {st['var']}: array<{st['elem_wgsl']}>;"
            )
            bindings_meta.append({
                "group": group_idx, "binding": next_binding, "name": st["name"], "var": st["var"],
                "kind": "storage" if st["access"] == "read_write" else "read-only-storage",
                "elem_kaelo": st["elem_kaelo"], "elem_wgsl": st["elem_wgsl"],
            })
            next_binding += 1

        lines.append("")
        lines.append(f"@compute @workgroup_size({workgroup_size})")
        lines.append(f"fn kaelo_gpu_{gname}(@builtin(global_invocation_id) _gid: vec3<u32>) {{")
        em = _WgslFuncEmitter(tf, typed, is_kernel=True, globals_=globals_)
        for st in fn.body:
            em.stmt(st, "    ")
        lines.extend(em.lines)
        lines.append("}")
        lines.append("")

        descriptor_kernels.append({
            "name": gname,
            "entry_point": f"kaelo_gpu_{gname}",
            "workgroup_size": [workgroup_size, 1, 1],
            "group": group_idx,
            "bindings": bindings_meta,
        })

    if any("kaelo_round(" in ln for ln in lines):
        lines.insert(2, ROUND_HELPER)
    layout = {
        "schema": "kaelo.gpu.wgsl.v1",
        "workgroup_size": [workgroup_size, 1, 1],
        "kernels": descriptor_kernels,
    }
    return "\n".join(lines), layout


def emit_wgsl_artifacts(typed, gpu_fns: list[str], out_base: Path) -> tuple[dict[str, Any], list[Diagnostic]]:
    out_base.parent.mkdir(parents=True, exist_ok=True)
    wgsl_text, layout = generate_wgsl(typed, gpu_fns)
    wgsl_path = Path(str(out_base) + ".wgsl")
    json_path = Path(str(out_base) + ".gpu.json")
    wgsl_path.write_text(wgsl_text, encoding="utf-8", newline="\n")
    json_path.write_text(json.dumps(layout, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    return {
        "backend": "wgsl",
        "wgsl": str(wgsl_path),
        "descriptor": str(json_path),
        "wgsl_bytes": len(wgsl_text.encode("utf-8")),
        "kernels": [k["entry_point"] for k in layout["kernels"]],
        "layout": layout,
    }, []
