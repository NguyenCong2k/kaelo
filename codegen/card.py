"""The loops of @gpu functions, for a graphics card.

A loop is written twice by the same rules: for the processor, and here for the card, with the same checks. What a check finds
on the card is noted there, and the processor stops the program as it would have done itself. runtime/gpu.c moves the data
and decides which of the two runs.

The cards of NVIDIA get their own words (PTX), all others OpenCL C (codegen/opencl.py). Both are made from the same LLVM; only
what stands around the body of a loop differs: how a round learns its number, and how it stops.

Of all rounds that stop, the one with the lowest number is reported, as if one round came after the other. So a stop is written down
as one number, of which the card keeps the least: which loop of this thread it was, which round of it, and where it stopped.
"""
from __future__ import annotations

import os
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from core.clang import cache_dir, digest, keep, run_clang
from core.codegen_result import CodegenResult
from core.config import ContractPlan
from core.diagnostics import Diagnostic, ErrorCode
from core.layout import PRIMITIVES
from core.tree import AssignStmt, BreakStmt, ContinueStmt, Field, Index, Lit, ParallelForStmt, ReturnStmt, Var, walk, replace
from core.types import args_of, is_a, is_owned_type, slice_elem, split_tuple_types, vec_elem
from syntax.display import readable
from . import opencl
from .base import CodegenAbort, vec_ll_type
from .module import INTRINSICS, FunctionEmitter, _types
from .stay import Stay, on_gpu

TARGETS = ("win64", "linux-x64")
CPU = "sm_52"  # cards since 2014
MATH = Path(__file__).parents[1] / "runtime" / "card_math.cpp"
OWN_MATH = re.compile(r"@llvm\.((?:sin|cos|exp|log|pow)\.f(?:32|64))\(")  # a card has no such instruction
MOST_STOPS = 0xFFFF  # runtime/gpu.c: 24 bits for the loop, 24 for the round, 16 for the place
PTX_START = """@kaelort_order = internal addrspace(3) global i64 undef, align 8
@kaelort_stopped = internal addrspace(3) global ptr addrspace(1) undef, align 8
declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.ntid.x()
declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()

define internal void @card_stop(i32 %why) noinline noreturn nounwind {
  %block = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
  %size = call i32 @llvm.nvvm.read.ptx.sreg.ntid.x()
  %place = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %first = mul i32 %block, %size
  %nth = add i32 %first, %place
  %round = zext i32 %nth to i64
  %above = shl i64 %round, 16
  %order = load volatile i64, ptr addrspace(3) @kaelort_order, align 8
  %me = or i64 %order, %above
  %at = zext i32 %why to i64
  %note = or i64 %me, %at
  %stopped = load volatile ptr addrspace(1), ptr addrspace(3) @kaelort_stopped, align 8
  %old = atomicrmw umin ptr addrspace(1) %stopped, i64 %note monotonic
  call void asm sideeffect "exit;", ""()
  unreachable
}
"""
CL_START = """@kaelort_stopped = addrspace(1) externally_initialized global i64 -1, align 8
declare i64 @card_round() nounwind willreturn memory(none)
declare i64 @card_order() nounwind willreturn memory(none)
declare void @card_stop(i32) noreturn nounwind
"""
LIST_VIEW, LIST, MEMORY = 1, 2, 3  # runtime/gpu.c knows them, too
WRITTEN, EACH, OWN = 1, 2, 4


def goes_there(typed, t, seen=()) -> bool:
    """Can a card hold a value of this type? Only what has no address in it, and nobody to end it."""
    if t in PRIMITIVES:
        return True
    if t in seen or not t or is_owned_type(t, typed.owning_structs) or slice_elem(t) or t in ("Str", "Rng"):
        return False
    parts = split_tuple_types(t) or args_of(t)[:1] if is_a(t, "Array") or split_tuple_types(t) else \
        [x for _, x in typed.structs[t]] if t in typed.structs else [x for _, ps in typed.enums[t] for x in ps] if t in typed.enums else None
    return parts is not None and all(goes_there(typed, p, (*seen, t)) for p in parts)


class Card:
    """What the card runs of one program."""
    def __init__(self, typed, config, result, contract_plan: ContractPlan):
        self.typed, self.config = typed, config or typed.build
        self.result = result
        self.contract_plan = contract_plan
        self.result.card = self
        self.parts, self.types, self.stops, self.loops = [], [], [], []
        self.kernels = {PTX_START: [], CL_START: []}
        self.stay = Stay(typed, self.config, self.contract_plan)
        self.wanted, self.made = [], set()  # functions that a loop calls

    def stop(self, reason, node) -> int:
        """The number of a place where the program stops."""
        span = node.span
        if len(self.stops) == MOST_STOPS:
            raise CodegenAbort(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, f"the loops of the @gpu functions can stop at more than {MOST_STOPS:,} places", span=span, node_id=node.node_id,
                                          suggested_fix="build with --gpu-backend=cpu"))
        self.stops.append((reason, os.path.basename(span.file), span.line, span.col))
        return len(self.stops)

    def want(self, name):
        if name not in self.made:
            self.made.add(name)
            self.wanted.append(name)

    def code(self, start=PTX_START) -> str:
        """The whole module, as text of LLVM, for one of the two kinds of cards."""
        typed = self.typed
        while self.wanted:
            name = self.wanted.pop()
            if name in typed.functions:
                tf = typed.functions[name]
                if way := calls_itself(name, typed):
                    raise CodegenAbort(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, f"a loop of a @gpu function runs on a graphics card, and there no function calls itself: {' -> '.join(way)}",
                                                  span=tf.ast.span, node_id=tf.ast.node_id, suggested_fix="write it as a loop"))
                emitter = CardEmitter(replace(tf, ast=replace(tf.ast, attributes=())), typed, self.config, self.result, self.contract_plan)
                self.parts.append("\n".join(emitter.generate()))
            else:
                self.parts.append(self.result.glue[name])
        body = "\n\n".join(self.parts)
        if start == CL_START:
            body = re.sub(r"(?m)^(define .*) \{$", r"\1 alwaysinline {", body)  # only so is it known what kind of memory an address leads to
        body = "\n\n".join([body, *self.kernels[start]])
        body = OWN_MATH.sub(lambda m: f"@card_{m[1].replace('.', '_')}(", body)
        math = [f"declare {(t := 'double' if name.endswith('64') else 'float')} @{name}({t}{f', {t}' if 'pow' in name else ''})" for name in sorted(set(re.findall(r"@(card_\w+_f\d\d)\(", body)))]
        lists = {f"{vec_ll_type(vec_elem(t))} = type {{ ptr, i64, i64 }}": 1 for tf in typed.functions.values() for t in tf.decl_types.values() if vec_elem(t)}
        named = set(re.findall(r"@[\w.]+", body))
        constants = [x for x in self.result.literals if x.split(" ", 1)[0] in named]
        return "\n".join(['target triple = "nvptx64-nvidia-cuda"', INTRINSICS, start, *_types(typed), *lists, *self.types,
                          *constants, *math, body, "attributes #0 = { nounwind }", ""])

    def descriptions(self) -> list[str]:
        """What the runtime reads: the code, the stops, and for each loop what its context holds."""
        says = self.config.debug_traps
        texts, out = {}, []

        def text(x):
            if x not in texts:
                raw = x.encode() + b"\0"
                texts[x] = f"@.card_text{len(texts)}"
                out.append(f'{texts[x]} = private constant [{len(raw)} x i8] c"{"".join(f"\\{b:02X}" for b in raw)}"')
            return texts[x]
        with ThreadPoolExecutor(2) as both:
            ptx, optimized = both.map(compiled, (self.code(), self.code(CL_START)), (".ptx", ".ll"))
        cl, missing = opencl.translate(optimized)
        stops = ", ".join(f"{{ptr, ptr, i64, i64}} {{ptr {text(r) if says else 'null'}, ptr {text(f) if says else 'null'}, i64 {line}, i64 {col}}}"
                          for r, f, line, col in self.stops)
        out.append(f"@.card_stops = private constant [{len(self.stops)} x {{ptr, ptr, i64, i64}}] [{stops}]")
        for symbol, kernel, context, fields in self.loops:
            table = ", ".join(f"{{i64, i64, i32, i32}} {{i64 {_offset(context, at)}, i64 {size}, i32 {kind}, i32 {use}}}" for at, size, kind, use in fields)
            out.append(f"{symbol}f = private constant [{len(fields)} x {{i64, i64, i32, i32}}] [{table}]")
            out.append(f"{symbol} = internal global {{ptr, ptr, ptr, i64, ptr, i64, ptr, ptr, i64, i64}} {{ptr {text(ptx)}, ptr {'null' if kernel in missing else text(cl)}, ptr {text(kernel)}, "
                       f"i64 ptrtoint (ptr getelementptr ({context}, ptr null, i32 1) to i64), ptr {symbol}f, i64 {len(fields)}, ptr @.card_stops, ptr null, i64 0, i64 0}}")
        return out


def _offset(context, at) -> str:
    return f"ptrtoint (ptr getelementptr ({context}, ptr null, i32 0, i32 {at}) to i64)"


def compiled(text, kind=".ptx") -> str:
    """The code in the words of the card (PTX), whose driver turns it into what this very card runs; or, optimized, still as LLVM."""
    target = "--target=nvptx64-nvidia-cuda", "-march=" + CPU, "-O3"
    flags = (*target, "-S", *("-emit-llvm", "-fno-discard-value-names", "-fno-slp-vectorize", "-fno-vectorize", "-fno-unroll-loops") * (kind == ".ll"))
    if "@card_" in text.replace("@card_stop", ""):
        math_flags = (*target, "-std=c++17", "-ffreestanding", "-fno-discard-value-names", "-emit-llvm", "-c")

        def write_math(path):
            done = run_clang(*math_flags, MATH, "-o", path)
            if done.returncode:
                raise RuntimeError(done.stderr)
        made = keep(cache_dir() / f"card_math_{digest(MATH.read_bytes(), math_flags)}.bc", write_math)
        flags += "-Xclang", "-mlink-builtin-bitcode", "-Xclang", str(made)

    def write(path):
        source = path.with_suffix(".in.ll")
        source.write_text(text, encoding="utf-8", newline="\n")
        done = run_clang(*flags, source, "-o", path)
        if done.returncode:
            raise CodegenAbort(Diagnostic(ErrorCode.E402_CODEGEN_ERROR, f"clang could not write the code for the card: {done.stderr.strip()[:1200]}",
                                          suggested_fix="build with --gpu-backend=cpu"))
    return keep(cache_dir() / f"card_{digest(text, flags)}{kind}", write).read_text(encoding="utf-8")


class CardEmitter(FunctionEmitter):
    """Writes one function, or the body of a loop, for the card."""
    divides_wide = True

    def __init__(self, tf, typed, config, result, contract_plan):
        super().__init__(tf, typed, config, result, contract_plan)
        self.debug_info = None

    def refuse(self, what, node):
        raise CodegenAbort(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, f"{what}, and the loops of a @gpu function run on a graphics card", span=node.span, node_id=node.node_id,
                                      suggested_fix="let such a loop compute with numbers, structs of numbers and the lists that are there; do the rest before or after it"))

    def plan_for(self, s):
        return None if isinstance(s, ParallelForStmt) else super().plan_for(s)  # here that one has a single round

    def is_told(self, tf):
        return False  # a stop on the card is a number, which stands for one place

    def emit_trap(self, reason=None, node=None):
        self.emit(f"call void @card_stop(i32 {self.result.card.stop(reason or 'guard', node or self._cur_node or self.fn)})")
        self.terminate("unreachable")

    def _read_parallel_ctx(self, ctx_ty, held):
        super()._read_parallel_ctx(ctx_ty, held)
        for d, typ, _how, _at in held:
            if vec_elem(typ):  # the list itself does not change in here: a copy of it lies in registers
                self.vars[d] = replace(self.vars[d], name=self.scratch(typ, self.get(typ, self.vars[d].name)))

    def gen_stmt(self, s):
        before = len(self.lines)
        super().gen_stmt(s)
        for name in re.findall(r"@([\w.]+)", "\n".join(self.lines[before:])):
            plain = name.removeprefix("kaelo_")
            if name.startswith("llvm."):
                continue
            if name.startswith("kaelo_") and plain in self.typed.functions:
                self.result.card.want(plain)
            elif "@" + name in self.result.glue:
                if re.search(r"@(?!llvm|__kaelo_)", self.result.glue["@" + name].split("\n", 1)[1]):
                    self.refuse("this handles memory", s)
                self.result.card.want("@" + name)
            elif name.startswith(".text"):
                self.refuse("this needs a text", s)
            elif name != "card_stop" and not name.startswith("."):
                self.refuse("this writes, waits, or makes a list or a text", s)

    def gen_parallel_for(self, s):
        self.refuse("this starts threads", s)

    gen_parallel_scope = gen_parallel_for

    def lower_panic(self, e):
        if not isinstance(e.args[0], Lit):
            self.refuse("this makes a text", e)
        self.emit_trap(e.args[0].value, e)


def use_of(tf, loop, decl) -> int:
    """OWN: round i only looks at element i of this list, so the card can have it piece by piece. EACH: and always sets it, without asking
    what was there, so the card need not be told."""
    def is_it(e, d):
        return isinstance(e, Var) and tf.resolved.get(e.node_id) == d

    def own(e):
        return isinstance(e, Index) and is_it(e.obj, decl) and is_it(e.index, loop.node_id)

    def uses(tree):
        return sum(is_it(x, decl) for x in walk(tree)) - sum(isinstance(x, Field) and x.name == "len" and is_it(x.obj, decl) for x in walk(tree))
    if uses(loop.body) != sum(own(x) for x in walk(loop.body)):
        return 0
    for s in loop.body:
        if isinstance(s, AssignStmt) and own(s.target):
            return OWN if uses(s.value) else OWN | EACH
        if uses(s) or any(isinstance(x, (BreakStmt, ContinueStmt, ReturnStmt)) for x in walk(s)):
            break
    return OWN


def add_loop(g, s, context, held, tag) -> str | None:
    """The loop `s` of `g` for the card; returns the symbol of its description."""
    typed, info = g.typed, g.tf.parallel_info[s.node_id]
    there = CardEmitter(g.tf, typed, g.config, g.result, g.contract_plan)
    fields = []
    for d, typ, how, at in held:
        elem, written = vec_elem(typ) or slice_elem(typ), d in info["written"]
        if not goes_there(typed, elem or typ):
            there.refuse(f"this loop uses a value of type {readable(typ)}", s)
        if how != "val":
            fields.append((at, g.elem_size_align(elem or typ)[0], LIST_VIEW if how == "slice" else LIST if elem else MEMORY, WRITTEN * written | (use_of(g.tf, s, d) if elem else 0)))
    kernel = f"kaelort_gpu_{g.canonical}_{tag}"
    sub = there._outline(context, held, s.body)
    g.result.card.parts.append(g.loop_body(sub, s, f"@{kernel}_body"))
    g.result.card.types += [t for t in (*g.extra_types, *sub.extra_types) if t not in g.result.card.types]
    g.result.card.kernels[PTX_START].append(f"""define ptx_kernel void @{kernel}(ptr byval({context}) align 16 %ctx, i64 %start, i64 %end, i64 %order, ptr addrspace(1) %first_stop) {{
  %block = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
  %size = call i32 @llvm.nvvm.read.ptx.sreg.ntid.x()
  %place = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %b = zext i32 %block to i64
  %n = zext i32 %size to i64
  %p = zext i32 %place to i64
  %first = mul i64 %b, %n
  %nth = add i64 %first, %p
  %i = add i64 %start, %nth
  %within = icmp ult i64 %i, %end
  store volatile i64 %order, ptr addrspace(3) @kaelort_order, align 8
  store volatile ptr addrspace(1) %first_stop, ptr addrspace(3) @kaelort_stopped, align 8
  %above = shl i64 %nth, 16
  %me = or i64 %order, %above
  %stopped = load volatile i64, ptr addrspace(1) %first_stop, align 8
  %fine = icmp ult i64 %me, %stopped
  %here = and i1 %within, %fine
  br i1 %here, label %work, label %done
work:
  %next = add i64 %i, 1
  call void @{kernel}_body(ptr %ctx, i64 %i, i64 %next)
  ret void
done:
  ret void
}}""")
    g.result.card.kernels[CL_START].append(_cl_kernel(kernel, context, fields))
    symbol = f"@.card_loop{len(g.result.card.loops)}"
    g.result.card.loops.append((symbol, kernel, context, fields))
    return symbol


def _cl_kernel(kernel, context, fields) -> str:
    """OpenCL has no addresses that one could put into the context, so each list comes as an argument, with the place where it begins
    there. For a list of which the context holds the address it holds the length instead."""
    takes = "".join(f"ptr addrspace(1) %list{i}, i64 %from{i}, " for i in range(len(fields)))
    lines = [f"  %ctx = alloca {context}, align 16", f"  call void @llvm.memcpy.p0.p0.i64(ptr %ctx, ptr %given, i64 ptrtoint (ptr getelementptr ({context}, ptr null, i32 1) to i64), i1 false)"]
    for i, (at, _size, kind, _use) in enumerate(fields):
        lines += [f"  %at{i} = getelementptr i8, ptr addrspace(1) %list{i}, i64 %from{i}", f"  %p{i} = addrspacecast ptr addrspace(1) %at{i} to ptr",
                  f"  %slot{i} = getelementptr {context}, ptr %ctx, i32 0, i32 {at}"]
        if kind == LIST:
            lines += [f"  %length{i} = getelementptr {context}, ptr %given, i32 0, i32 {at}", f"  %len{i} = load i64, ptr %length{i}", f"  %head{i} = alloca {{ptr, i64, i64}}", f"  store ptr %p{i}, ptr %head{i}"]
            for nth in (1, 2):
                lines += [f"  %head{i}_{nth} = getelementptr {{ptr, i64, i64}}, ptr %head{i}, i32 0, i32 {nth}", f"  store i64 %len{i}, ptr %head{i}_{nth}"]
        lines.append(f"  store ptr %{'head' if kind == LIST else 'p'}{i}, ptr %slot{i}")
    return "\n".join([f"define ptx_kernel void @{kernel}({takes}ptr byval({context}) align 16 %given, i64 %start, i64 %end) {{", *lines,
                      f"""  %nth = call i64 @card_round()
  %i = add i64 %start, %nth
  %within = icmp ult i64 %i, %end
  %order = call i64 @card_order()
  %above = shl i64 %nth, 16
  %me = or i64 %order, %above
  %stopped = load volatile i64, ptr addrspace(1) @kaelort_stopped, align 8
  %fine = icmp ult i64 %me, %stopped
  %here = and i1 %within, %fine
  br i1 %here, label %work, label %done
work:
  %next = add i64 %i, 1
  call void @{kernel}_body(ptr %ctx, i64 %i, i64 %next)
  br label %done
done:
  ret void
}}"""])


def calls_itself(start, typed) -> list[str] | None:
    """The way from a function back to itself, if there is one."""
    path, seen = [], set()

    def visit(name):
        if name in path:
            return path[path.index(name):] + [name]
        if name in seen or name not in typed.functions:
            return None
        seen.add(name)
        path.append(name)
        found = next((way for t in typed.functions[name].call_targets.values() if (way := visit(t))), None)
        path.pop()
        return found
    return visit(start)


def check(typed, config=None, contract_plan: ContractPlan | None = None) -> list[Diagnostic]:
    """What stands in the way of running the loops of this program on a card."""
    cfg = config or typed.build
    plan = contract_plan or ContractPlan()
    result = CodegenResult()
    card = Card(typed, cfg, result, plan)
    wrong = []
    for name in typed.function_order:
        tf = typed.functions[name]
        if not on_gpu(tf):
            continue
        if not any(isinstance(x, ParallelForStmt) for x in walk(tf.ast.body)) and not any(
                on_gpu(typed.functions[t]) for t in tf.call_targets.values() if t in typed.functions):
            wrong.append(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, f"the @gpu function '{tf.ast.name}' has no 'parallel for'", span=tf.ast.span, node_id=tf.ast.node_id,
                                    suggested_fix="write what happens to one item inside 'parallel for i in 0..out.len { ... }'"))
        try:
            FunctionEmitter(tf, typed, cfg, result, plan).generate()
            card.code()
        except CodegenAbort as why:
            wrong.append(why.diagnostic)
    result.card = None
    return wrong
