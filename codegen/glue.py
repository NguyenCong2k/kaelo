"""Generate one slot destructor and in-place deep-copy routine per concrete type."""
import re

from sema.common import can_clone
from sema.names.library import is_map
from core.layout import flat_slot_len, in_box, is_pointer
from core.types import args_of, is_a, is_shared, split_tuple_types, symbol, vec_elem


def boxed(g, t):
    return (g.owns(t) and t != "String") or g.in_memory(t) or t in g.structs or t in g.enums or g.elem_size_align(t)[0] > 8 or split_tuple_types(t)


def callbacks(g, t):
    if t == "String":
        return "@text_drop", "@text_copy"
    if not boxed(g, t):
        return "null", "null"
    name = symbol(t)
    drop = "@__kaelo_drop_box_" + name
    clone = "@__kaelo_clone_box_" + name if can_clone(t, g.structs, g.enums) else "null"
    if drop not in g.result.glue:
        g.result.glue[drop] = ""
        destroy = f"call void {glue(g,t)}(ptr %p)" if g.owns(t) else ""
        g.result.glue[drop] = f"""define internal void {drop}(i64 %h) {{
  %p = inttoptr i64 %h to ptr
  {destroy}
  call void @kaelort_free(ptr %p)
  ret void
}}"""
        if clone != "null":
            g.result.glue[drop] += f"""
define internal i64 {clone}(i64 %h) {{
  %v = call i64 @box_clone(i64 %h, i64 {g.elem_size_align(t)[0]}, ptr {glue(g,t,True)})
  ret i64 %v
}}"""
    return drop, clone


def glue(g, t, clone=False):
    if not g.owns(t):
        return "null"
    if clone and not can_clone(t, g.structs, g.enums):
        raise ValueError(f"a {t} cannot be copied")
    name = "@__kaelo_" + ("clone_" if clone else "drop_") + symbol(t)
    cache = g.result.glue
    if name in cache:
        return name
    cache[name] = ""
    ty = g.ll_type(t)
    lines = [f"define internal void {name}(ptr %slot) {{", "entry:"]
    def emit(s):
        lines.append("  " + s)

    def sub(i, et):
        if g.owns(et):
            p = f"%f{len(lines)}"
            emit(f"{p} = getelementptr {ty}, ptr %slot, i32 0, i32 {i}")
            emit(f"call void {glue(g, et, clone)}(ptr {p})")

    if is_shared(t):
        emit("%h = load i64, ptr %slot, align 8")
        if args_of(t):
            emit(f"call void @{'mutex' if is_a(t, 'Mutex') else 'chan'}_free(i64 %h, ptr {glue(g, args_of(t)[0])})")
        else:
            emit("%p = inttoptr i64 %h to ptr")
            emit("call void @kaelort_free(ptr %p)")
    elif t == "String" or is_map(t) or is_a(t, "HashSet"):
        from codegen.library import kind_of
        emit("%h = load i64, ptr %slot, align 8")
        fn = "text" if t == "String" else "table"
        ks = "" if t == "String" else f", i32 {kind_of(g, t)}"
        if clone:
            emit(f"%v = call i64 @{fn}_copy(i64 %h{ks})")
            emit("store i64 %v, ptr %slot, align 8")
        else:
            emit(f"call void @{fn}_drop(i64 %h{ks})")
    elif vec_elem(t):
        et = vec_elem(t)
        stride = g.elem_size_align(et)[0]
        fn = glue(g, et, clone)
        if clone:
            emit(f"call void @slots_clone(ptr %slot, i64 {stride}, ptr {fn})")
        else:
            emit("%p = load ptr, ptr %slot, align 8")
            if fn != "null":
                emit("%lp = getelementptr i64, ptr %slot, i64 1")
                emit("%n = load i64, ptr %lp, align 8")
                emit(f"call void @slots_apply(ptr %p, i64 %n, i64 {stride}, ptr {fn})")
            emit("call void @kaelort_free(ptr %p)")
    elif is_a(t, "Array"):
        elem, count = args_of(t)
        emit(f"call void @slots_apply(ptr %slot, i64 {count}, i64 {g.elem_size_align(elem)[0]}, ptr {glue(g, elem, clone)})")
    elif t == "Arena":
        emit("%p = load ptr, ptr %slot, align 8")
        emit("call void @kaelort_free(ptr %p)")
    elif held := in_box(t, g.structs):
        size = g.elem_size_align(held)[0]
        emit("%p = load ptr, ptr %slot, align 8")
        emit("%none = icmp eq ptr %p, null")
        emit("br i1 %none, label %done, label %full")
        lines.append("full:")
        if clone:
            emit(f"%new = call ptr @box_alloc(i64 {size})")
            emit(f"call void @llvm.memcpy.p0.p0.i64(ptr %new, ptr %p, i64 {size}, i1 false)")
            emit("store ptr %new, ptr %slot, align 8")
        if clone and g.owns(held):
            emit(f"call void {glue(g, held, clone)}(ptr %new)")
        elif not clone:
            emit(f"call void @box_drop(ptr %p, i64 {size}, ptr {glue(g, held)})")
        emit("br label %done")
        lines.append("done:")
    elif is_pointer(t, g.structs, g.enums):
        emit(f"call void {glue(g, g.enums[t][0][1][0], clone)}(ptr %slot)")
    elif t in g.enums:
        emit("%tag = load i32, ptr %slot, align 4")
        arms = g.enums[t]
        cases = " ".join(f"i32 {i}, label %arm{i}" for i in range(len(arms)))
        emit(f"switch i32 %tag, label %done [ {cases} ]")
        for i, (_, payload) in enumerate(arms):
            lines.append(f"arm{i}:")
            off = 1 + sum(flat_slot_len(pt, g.structs, g.enums) for pt in payload)
            for pt in reversed(payload):
                off -= flat_slot_len(pt, g.structs, g.enums)
                sub(off, pt)
            emit("br label %done")
        lines.append("done:")
    else:
        fields = split_tuple_types(t) or [et for _, et in g.structs[t]]
        ending = g.typed.ends.get(t)
        if ending:
            emit(f"%live = getelementptr {ty}, ptr %slot, i32 0, i32 {len(fields) - 1}")
            emit("%is = load i1, ptr %live, align 1")
            emit("br i1 %is, label %end, label %parts")  # not live: a value without parts, or one that is replaced while it ends
            lines.append("end:")  # before the call: what puts another value here in it does not end this one again
            emit("store i1 false, ptr %live, align 1")
            emit(f"call void {g.internal_symbol(ending, False)}(ptr %slot)")
            emit("%again = load i1, ptr %live, align 1")
            emit("br i1 %again, label %end, label %parts")
            lines.append("parts:")
        for idx in reversed(range(len(fields))):
            sub(idx, fields[idx])
    if not clone and not g.in_memory(t):  # the parts of the others are zero by now
        emit(f"store {ty} zeroinitializer, ptr %slot, align 1")
    emit("ret void")
    cache[name] = "\n".join(lines + ["}"])
    return name

# Nets and merges without branches, after ipnsort (https://github.com/Voultapher/sort-research-rs).
_FEW = """
define internal void @N.four(ptr %c, ptr %v, ptr %d) alwaysinline nounwind {
  %v1 = getelementptr inbounds T, ptr %v, i64 1
  %v2 = getelementptr inbounds T, ptr %v, i64 2
  %v3 = getelementptr inbounds T, ptr %v, i64 3
  %c1 = call i1 @LESS(ptr %c, ptr %v1, ptr %v)
  %c2 = call i1 @LESS(ptr %c, ptr %v3, ptr %v2)
  %a = select i1 %c1, ptr %v1, ptr %v
  %b = select i1 %c1, ptr %v, ptr %v1
  %e = select i1 %c2, ptr %v3, ptr %v2
  %f = select i1 %c2, ptr %v2, ptr %v3
  %c3 = call i1 @LESS(ptr %c, ptr %e, ptr %a)
  %c4 = call i1 @LESS(ptr %c, ptr %f, ptr %b)
  %min = select i1 %c3, ptr %e, ptr %a
  %max = select i1 %c4, ptr %b, ptr %f
  %l1 = select i1 %c4, ptr %e, ptr %b
  %ul = select i1 %c3, ptr %a, ptr %l1
  %r1 = select i1 %c3, ptr %b, ptr %e
  %ur = select i1 %c4, ptr %f, ptr %r1
  %c5 = call i1 @LESS(ptr %c, ptr %ur, ptr %ul)
  %lo = select i1 %c5, ptr %ur, ptr %ul
  %hi = select i1 %c5, ptr %ul, ptr %ur
  %x0 = load T, ptr %min, align A
  %x1 = load T, ptr %lo, align A
  %x2 = load T, ptr %hi, align A
  %x3 = load T, ptr %max, align A
  %d1 = getelementptr inbounds T, ptr %d, i64 1
  %d2 = getelementptr inbounds T, ptr %d, i64 2
  %d3 = getelementptr inbounds T, ptr %d, i64 3
  store T %x0, ptr %d, align A
  store T %x1, ptr %d1, align A
  store T %x2, ptr %d2, align A
  store T %x3, ptr %d3, align A
  ret void
}
; Merge the sorted halves of v[0..n) into d from both ends. False if the order contradicts itself,
; and then d is not a permutation of v.
define internal i1 @N.merge(ptr %c, ptr %v, i64 %n, ptr %d) alwaysinline nounwind {
entry:
  %half = lshr i64 %n, 1
  %lr0 = sub i64 %half, 1
  %rr0 = sub i64 %n, 1
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %loop ]
  %l = phi i64 [ 0, %entry ], [ %l1, %loop ]
  %r = phi i64 [ %half, %entry ], [ %r1, %loop ]
  %lr = phi i64 [ %lr0, %entry ], [ %lr1, %loop ]
  %rr = phi i64 [ %rr0, %entry ], [ %rr1, %loop ]
  %gl = getelementptr T, ptr %v, i64 %l
  %gr = getelementptr T, ptr %v, i64 %r
  %up = call i1 @LESS(ptr %c, ptr %gr, ptr %gl)
  %from = select i1 %up, ptr %gr, ptr %gl
  %x = load T, ptr %from, align A
  %to = getelementptr T, ptr %d, i64 %i
  store T %x, ptr %to, align A
  %ru = zext i1 %up to i64
  %lu = xor i64 %ru, 1
  %r1 = add i64 %r, %ru
  %l1 = add i64 %l, %lu
  %glr = getelementptr T, ptr %v, i64 %lr
  %grr = getelementptr T, ptr %v, i64 %rr
  %down = call i1 @LESS(ptr %c, ptr %grr, ptr %glr)
  %from2 = select i1 %down, ptr %glr, ptr %grr
  %y = load T, ptr %from2, align A
  %back = sub i64 %rr0, %i
  %to2 = getelementptr T, ptr %d, i64 %back
  store T %y, ptr %to2, align A
  %ld = zext i1 %down to i64
  %rd = xor i64 %ld, 1
  %lr1 = sub i64 %lr, %ld
  %rr1 = sub i64 %rr, %rd
  %i1 = add i64 %i, 1
  %more = icmp ult i64 %i1, %half
  br i1 %more, label %loop, label %done
done:
  %odd = trunc i64 %n to i1
  br i1 %odd, label %middle, label %check
middle:
  %has_l = icmp sle i64 %l1, %lr1
  %mi = select i1 %has_l, i64 %l1, i64 %r1
  %gm = getelementptr T, ptr %v, i64 %mi
  %z = load T, ptr %gm, align A
  %to3 = getelementptr T, ptr %d, i64 %half
  store T %z, ptr %to3, align A
  %ml = zext i1 %has_l to i64
  %mr = xor i64 %ml, 1
  %l2 = add i64 %l1, %ml
  %r2 = add i64 %r1, %mr
  br label %check
check:
  %le = phi i64 [ %l1, %done ], [ %l2, %middle ]
  %re = phi i64 [ %r1, %done ], [ %r2, %middle ]
  %lend = add i64 %lr1, 1
  %rend = add i64 %rr1, 1
  %lok = icmp eq i64 %le, %lend
  %rok = icmp eq i64 %re, %rend
  %ok = and i1 %lok, %rok
  ret i1 %ok
}
; Sort up to 32 small elements, equal ones keep their order. False: nothing was changed.
define internal i1 @N.few(ptr %c, ptr %p, i64 %n) #0 {
entry:
  %s = alloca [32 x T], align 16
  %t = alloca [8 x T], align 16
  %x = alloca T, align A
  %half = lshr i64 %n, 1
  %half2 = sub i64 %n, %half
  %t4 = getelementptr inbounds T, ptr %t, i64 4
  br label %part
part:
  %k = phi i1 [ false, %entry ], [ true, %sorted ]
  %at = select i1 %k, i64 %half, i64 0
  %len = select i1 %k, i64 %half2, i64 %half
  %from = getelementptr inbounds T, ptr %p, i64 %at
  %to = getelementptr inbounds T, ptr %s, i64 %at
  %is8 = icmp uge i64 %n, 16
  br i1 %is8, label %eight, label %under
eight:
  %f4 = getelementptr inbounds T, ptr %from, i64 4
  call void @N.four(ptr %c, ptr %from, ptr %t)
  call void @N.four(ptr %c, ptr %f4, ptr %t4)
  %ok8 = call i1 @N.merge(ptr %c, ptr %t, i64 8, ptr %to)
  br i1 %ok8, label %ins, label %bad
under:
  %is4 = icmp uge i64 %n, 8
  br i1 %is4, label %net, label %one
net:
  call void @N.four(ptr %c, ptr %from, ptr %to)
  br label %ins
one:
  %x0 = load T, ptr %from, align A
  store T %x0, ptr %to, align A
  br label %ins
ins:
  %ii = phi i64 [ 8, %eight ], [ 4, %net ], [ 1, %one ], [ %ii1, %place ]
  %more = icmp ult i64 %ii, %len
  br i1 %more, label %take, label %sorted
take:
  %gi = getelementptr inbounds T, ptr %from, i64 %ii
  %xi = load T, ptr %gi, align A
  store T %xi, ptr %x, align A
  br label %seek
seek:
  %j = phi i64 [ %ii, %take ], [ %j1, %shift ]
  %gj = getelementptr inbounds T, ptr %to, i64 %j
  %j1 = sub i64 %j, 1
  %at0 = icmp eq i64 %j, 0
  br i1 %at0, label %place, label %test
test:
  %gj1 = getelementptr inbounds T, ptr %to, i64 %j1
  %below = call i1 @LESS(ptr %c, ptr %x, ptr %gj1)
  br i1 %below, label %shift, label %place
shift:
  %y = load T, ptr %gj1, align A
  store T %y, ptr %gj, align A
  br label %seek
place:
  store T %xi, ptr %gj, align A
  %ii1 = add i64 %ii, 1
  br label %ins
sorted:
  br i1 %k, label %join, label %part
join:
  %ok = call i1 @N.merge(ptr %c, ptr %s, i64 %n, ptr %p)
  br i1 %ok, label %good, label %undo
undo:  ; the halves still hold every element
  %size = mul i64 %n, SIZE
  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %s, i64 %size, i1 false)
  ret i1 false
good:
  ret i1 true
bad:
  ret i1 false
}
"""

_SORT = """
define internal void @N.swap(ptr %a, ptr %b) alwaysinline nounwind {
  %x = load T, ptr %a, align A
  %y = load T, ptr %b, align A
  store T %y, ptr %a, align A
  store T %x, ptr %b, align A
  ret void
}
define internal void @N.sift(ptr %c, ptr %p, i64 %root, i64 %n) #0 {
entry:
  br label %loop
loop:
  %r = phi i64 [ %root, %entry ], [ %best, %down ]
  %r2 = shl i64 %r, 1
  %left = or i64 %r2, 1
  %has_left = icmp ult i64 %left, %n
  br i1 %has_left, label %child, label %out
child:
  %gl = getelementptr inbounds T, ptr %p, i64 %left
  %right = add i64 %left, 1
  %has_right = icmp ult i64 %right, %n
  br i1 %has_right, label %two, label %pick
two:
  %gr = getelementptr inbounds T, ptr %p, i64 %right
  %lt = call i1 @LESS(ptr %c, ptr %gl, ptr %gr)
  %larger = select i1 %lt, i64 %right, i64 %left
  br label %pick
pick:
  %best = phi i64 [ %left, %child ], [ %larger, %two ]
  %gp = getelementptr inbounds T, ptr %p, i64 %r
  %gb = getelementptr inbounds T, ptr %p, i64 %best
  %up = call i1 @LESS(ptr %c, ptr %gp, ptr %gb)
  br i1 %up, label %down, label %out
down:
  call void @N.swap(ptr %gp, ptr %gb)
  br label %loop
out:
  ret void
}
define internal void @N(ptr %c, ptr %base, i64 %len, i64 %depth, ptr %before) #0 {
entry:
  %x = alloca T, align A
  %pivot = alloca T, align A
  br label %loop
loop:
  %p = phi ptr [ %base, %entry ], [ %next, %rest ]
  %n = phi i64 [ %len, %entry ], [ %nrest, %rest ]
  %d = phi i64 [ %depth, %entry ], [ %d1, %rest ]
  %pred = phi ptr [ %before, %entry ], [ %mid, %rest ]
  %small = icmp ule i64 %n, 32
  br i1 %small, label %few, label %big
big:
  %deep = icmp eq i64 %d, 0
  br i1 %deep, label %heap, label %choose
choose:
  %q = lshr i64 %n, 2
  %h = lshr i64 %n, 1
  %t = add i64 %q, %h
  %gq = getelementptr inbounds T, ptr %p, i64 %q
  %gh = getelementptr inbounds T, ptr %p, i64 %h
  %gt = getelementptr inbounds T, ptr %p, i64 %t
  %qh = call i1 @LESS(ptr %c, ptr %gq, ptr %gh)
  %qt = call i1 @LESS(ptr %c, ptr %gq, ptr %gt)
  %ht = call i1 @LESS(ptr %c, ptr %gh, ptr %gt)
  %outer = icmp eq i1 %qh, %qt
  %tmid = xor i1 %qh, %ht
  %m1 = select i1 %tmid, ptr %gt, ptr %gh
  %m = select i1 %outer, ptr %m1, ptr %gq
  call void @N.swap(ptr %p, ptr %m)
  %pv = load T, ptr %p, align A
  store T %pv, ptr %pivot, align A
  %v = getelementptr inbounds T, ptr %p, i64 1
  %m0 = sub i64 %n, 1
  %first = icmp eq ptr %pred, null
  br i1 %first, label %lo, label %same
same:
  ; The pivot equals the previous one: everything not above it is in place.
  %above = call i1 @LESS(ptr %c, ptr %pred, ptr %pivot)
  br i1 %above, label %lo, label %eq
PARTITIONS
recurse:
  %mlo = getelementptr inbounds T, ptr %p, i64 %lo.k1
  call void @N.swap(ptr %p, ptr %mlo)
  %dl = sub i64 %d, 1
  call void @N(ptr %c, ptr %p, i64 %lo.k1, i64 %dl, ptr %pred)
  br label %rest
skip:
  %meq = getelementptr inbounds T, ptr %p, i64 %eq.k1
  call void @N.swap(ptr %p, ptr %meq)
  br label %rest
rest:
  %k = phi i64 [ %lo.k1, %recurse ], [ %eq.k1, %skip ]
  %mid = phi ptr [ %mlo, %recurse ], [ %meq, %skip ]
  %next = getelementptr inbounds T, ptr %mid, i64 1
  %nrest = sub i64 %m0, %k
  %d1 = sub i64 %d, 1
  br label %loop
heap:
  %n2 = lshr i64 %n, 1
  %all = add i64 %n, %n2
  br label %hloop
hloop:
  %hi = phi i64 [ %all, %heap ], [ %i, %hnext ]
  %i = sub i64 %hi, 1
  %hdone = icmp eq i64 %i, 0
  br i1 %hdone, label %out, label %hstep
hstep:
  %build = icmp uge i64 %i, %n
  br i1 %build, label %hbuild, label %hpop
hbuild:
  %start = sub i64 %i, %n
  br label %hnext
hpop:
  %last = getelementptr inbounds T, ptr %p, i64 %i
  call void @N.swap(ptr %p, ptr %last)
  br label %hnext
hnext:
  %sr = phi i64 [ %start, %hbuild ], [ 0, %hpop ]
  %sn = phi i64 [ %n, %hbuild ], [ %i, %hpop ]
  call void @N.sift(ptr %c, ptr %p, i64 %sr, i64 %sn)
  br label %hloop
few:
  %some = icmp ugt i64 %n, 1
  br i1 %some, label %nets, label %out
nets:
  %sorted = call i1 @N.few(ptr %c, ptr %p, i64 %n)
  br i1 %sorted, label %out, label %ins
ins:
  %ii = phi i64 [ 1, %nets ], [ %ii1, %place ]
  %more = icmp ult i64 %ii, %n
  br i1 %more, label %take, label %out
take:
  %gi = getelementptr inbounds T, ptr %p, i64 %ii
  %xi = load T, ptr %gi, align A
  store T %xi, ptr %x, align A
  br label %seek
seek:
  %j = phi i64 [ %ii, %take ], [ %j1, %shift ]
  %gj = getelementptr inbounds T, ptr %p, i64 %j
  %j1 = sub i64 %j, 1
  %at0 = icmp eq i64 %j, 0
  br i1 %at0, label %place, label %test
test:
  %gj1 = getelementptr inbounds T, ptr %p, i64 %j1
  %below = call i1 @LESS(ptr %c, ptr %x, ptr %gj1)
  br i1 %below, label %shift, label %place
shift:
  %y = load T, ptr %gj1, align A
  store T %y, ptr %gj, align A
  br label %seek
place:
  store T %xi, ptr %gj, align A
  %ii1 = add i64 %ii, 1
  br label %ins
out:
  ret void
}"""
# Branch-free partition of v[0..m0): elements that belong left of the pivot come first.
_PARTITION = """S:
  %S.r = phi i64 [ 0, %FROM ], [ %S.r1, %S ]
  %S.k = phi i64 [ 0, %FROM ], [ %S.k1, %S ]
  %S.gr = getelementptr inbounds T, ptr %v, i64 %S.r
  %S.gk = getelementptr inbounds T, ptr %v, i64 %S.k
  %S.lt = call i1 @LESS(ptr %c, ptr ARGS)
  %S.x = load T, ptr %S.gr, align A
  %S.y = load T, ptr %S.gk, align A
  store T %S.y, ptr %S.gr, align A
  store T %S.x, ptr %S.gk, align A
  %S.in = KEEP
  %S.k1 = add i64 %S.k, %S.in
  %S.r1 = add i64 %S.r, 1
  %S.more = icmp ult i64 %S.r1, %m0
  br i1 %S.more, label %S, label %DONE
"""


IN_REGISTERS = 128  # bytes of an element that a sort moves as one value
_SORT_LARGE = """define internal i1 @N.less(ptr %c, ptr %a, ptr %b) alwaysinline nounwind {
  %x = load ptr, ptr %a, align 8
  %y = load ptr, ptr %b, align 8
  %r = call i1 @LESS(ptr %c, ptr %x, ptr %y)
  ret i1 %r
}
; Large elements stay where they are until it is known where each one belongs; then each is moved once.
define internal void @N(ptr %c, ptr %base, i64 %n, i64 %depth, ptr %before) #0 {
entry:
  %some = icmp ugt i64 %n, 1
  br i1 %some, label %begin, label %out
begin:
  %words = mul i64 %n, 8
  %bytes = add i64 %words, ROOM
  %kept = call ptr @kaelort_alloc(i64 %bytes)
  %who = getelementptr inbounds i8, ptr %kept, i64 ROOM
  br label %fill
fill:
  %i = phi i64 [ 0, %begin ], [ %i1, %fill ]
  %one = getelementptr inbounds [SIZE x i8], ptr %base, i64 %i
  %its = getelementptr inbounds ptr, ptr %who, i64 %i
  store ptr %one, ptr %its, align 8
  %i1 = add i64 %i, 1
  %more = icmp ult i64 %i1, %n
  br i1 %more, label %fill, label %sort
sort:
  call void @N.each(ptr %c, ptr %who, i64 %n, i64 %depth, ptr null)
  br label %move
move:
  %k = phi i64 [ 0, %sort ], [ %k1, %next ]
  %here = getelementptr inbounds [SIZE x i8], ptr %base, i64 %k
  %slot = getelementptr inbounds ptr, ptr %who, i64 %k
  %from = load ptr, ptr %slot, align 8
  %right = icmp eq ptr %from, %here
  br i1 %right, label %next, label %lift
lift:
  call void @llvm.memcpy.p0.p0.i64(ptr align A %kept, ptr align A %here, i64 SIZE, i1 false)
  br label %pull
pull:
  %to = phi ptr [ %here, %lift ], [ %src, %pulled ]
  %at = phi ptr [ %slot, %lift ], [ %its2, %pulled ]
  %src = load ptr, ptr %at, align 8
  store ptr %to, ptr %at, align 8
  %last = icmp eq ptr %src, %here
  br i1 %last, label %lay, label %pulled
pulled:
  call void @llvm.memcpy.p0.p0.i64(ptr align A %to, ptr align A %src, i64 SIZE, i1 false)
  %a = ptrtoint ptr %src to i64
  %b = ptrtoint ptr %base to i64
  %far = sub i64 %a, %b
  %number = udiv exact i64 %far, SIZE
  %its2 = getelementptr inbounds ptr, ptr %who, i64 %number
  br label %pull
lay:
  call void @llvm.memcpy.p0.p0.i64(ptr align A %to, ptr align A %kept, i64 SIZE, i1 false)
  br label %next
next:
  %k1 = add i64 %k, 1
  %go = icmp ult i64 %k1, %n
  br i1 %go, label %move, label %end
end:
  call void @kaelort_free(ptr %kept)
  br label %out
out:
  ret void
}
"""


def sort_ir(name, less, ll, align, size):
    """In-place introsort: O(n log n) worst case, not stable; it takes memory only for large elements.

    interp.library.introsort takes the same steps, so equal elements end up in
    the same order in both.
    """
    def fill(text, **words):
        return re.sub(r"\b(?:" + "|".join(words) + r")\b", lambda m: words[m[0]], text)

    if size > IN_REGISTERS:
        return fill(_SORT_LARGE, A=str(align), N=name[1:], LESS=less[1:], SIZE=str(size), ROOM=str((size + 7) // 8 * 8)) + sort_ir(name + ".each", name + ".less", "ptr", 8, 8)
    parts = (fill(_PARTITION, S="lo", FROM="choose ], [ 0, %same", ARGS="%lo.gr, ptr %pivot",
                  KEEP="zext i1 %lo.lt to i64", DONE="recurse")
             + fill(_PARTITION, S="eq", FROM="same", ARGS="%pivot, ptr %eq.gr",
                    KEEP="select i1 %eq.lt, i64 0, i64 1", DONE="skip"))
    return fill(_FEW + _SORT.replace("PARTITIONS", parts), T=ll, A=str(align), N=name[1:], LESS=less[1:],
                SIZE=str(size)).strip()


def sort_call(g, name, less, ll, align, data, n, size, ctx="null"):
    if name not in g.result.glue:
        # Elements are only moved here, so one register can hold a whole struct.
        ll = {16: "<2 x i64>", 32: "<4 x i64>"}.get(size, ll)
        g.result.glue[name] = sort_ir(name, less, ll, align, size)
    # 64 levels are more than a balanced split of 2^40 elements needs.
    g.emit(f"call void {name}(ptr {ctx}, ptr {data}, i64 {n}, i64 64, ptr null)")


def sort_numbers_kind(elem: str, down: bool = False) -> int:
    """Runtime `@sort_numbers` kind bits for a natural-order element type."""
    return {"i": 0, "f": 2}.get(elem[0], 1) + 4 * int(bool(down)) + 8 * int(elem.endswith("32"))


def sort_numbers(g, elem, data, n, down=False):
    """The runtime's sort of numbers, for the two natural orders."""
    kind = sort_numbers_kind(elem, down)
    g.emit(f"call void @sort_numbers(ptr {data}, i64 {n}, i32 {kind})")


def less_glue(g, t):
    """`a < b` for a primitive type, on pointers."""
    from sema import is_unsigned
    name, ll = f"@__kaelo_less_{symbol(t)}", g.ll_type(t)
    cmp = "fcmp olt" if t in ("f32", "f64") else ("icmp ult" if is_unsigned(t) or t == "bool" else "icmp slt")
    g.result.glue[name] = f"""define internal i1 {name}(ptr %c, ptr %a, ptr %b) alwaysinline nounwind {{
  %x = load {ll}, ptr %a, align {g.align_of(t)}
  %y = load {ll}, ptr %b, align {g.align_of(t)}
  %r = {cmp} {ll} %x, %y
  ret i1 %r
}}"""
    return name
