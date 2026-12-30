"""Memory: every allocation of a program goes through kaelort_alloc, kaelort_realloc and kaelort_free.

They stand in the program's own LLVM text, so that they are inlined. While they count, 16 bytes in front
of each block hold its size, and the tests see that nothing is left behind.
"""
from __future__ import annotations

from core.layout import public

FUNCTIONS = {f"kaelort_{x}" for x in ("alloc", "alloc_zero", "realloc", "free", "alloc_count", "free_count", "live_bytes")}
DECLARED = """declare ptr @malloc(i64)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1 immarg)
"""
C_HEAP = """declare ptr @calloc(i64, i64)
declare ptr @realloc(ptr, i64)
declare void @free(ptr)
"""
SHARED = """
define EXPORT noalias ptr @kaelort_realloc(ptr %p, i64 %size) {
  %is_new = icmp eq ptr %p, null
  br i1 %is_new, label %new, label %old
new:
  %fresh = call ptr @kaelort_alloc(i64 %size)
  ret ptr %fresh
old:
  %empty = icmp eq i64 %size, 0
  br i1 %empty, label %drop, label %resize
drop:
  call void @kaelort_free(ptr %p)
  ret ptr null
resize:
  %out = call ptr @resize_block(ptr %p, i64 %size)
  ret ptr %out
}
"""
PLAIN = """
define EXPORT noalias ptr @kaelort_alloc(i64 %size) {
  %empty = icmp eq i64 %size, 0
  br i1 %empty, label %none, label %make
none:
  ret ptr null
make:
  %p = call ptr @MAKE(i64 %size)
  %failed = icmp eq ptr %p, null
  br i1 %failed, label %fail, label %ok
fail:
  call void @llvm.trap()
  unreachable
ok:
  ret ptr %p
}
define EXPORT noalias ptr @kaelort_alloc_zero(i64 %size) {
  %empty = icmp eq i64 %size, 0
  br i1 %empty, label %none, label %make
none:
  ret ptr null
make:
  %p = call ptr @MAKE_ZERO
  %failed = icmp eq ptr %p, null
  br i1 %failed, label %fail, label %ok
fail:
  call void @llvm.trap()
  unreachable
ok:
  ret ptr %p
}
define EXPORT void @kaelort_free(ptr %p) {
  %none = icmp eq ptr %p, null
  br i1 %none, label %done, label %release
release:
  call void @RELEASE(ptr %p)
  ret void
done:
  ret void
}
define internal ptr @resize_block(ptr %p, i64 %size) alwaysinline {
  %out = call ptr @RESIZE(ptr %p, i64 %size)
  %failed = icmp eq ptr %out, null
  br i1 %failed, label %fail, label %ok
fail:
  call void @llvm.trap()
  unreachable
ok:
  ret ptr %out
}
define EXPORT i64 @kaelort_alloc_count() { ret i64 0 }
define EXPORT i64 @kaelort_free_count() { ret i64 0 }
define EXPORT i64 @kaelort_live_bytes() { ret i64 0 }
"""
COUNTED = """
@heap_made = internal global i64 0
@heap_freed = internal global i64 0
@heap_bytes = internal global i64 0
define EXPORT noalias ptr @kaelort_alloc(i64 %size) {
  %empty = icmp eq i64 %size, 0
  br i1 %empty, label %none, label %check
none:
  ret ptr null
check:
  %too_big = icmp ugt i64 %size, 18446744073709551599
  br i1 %too_big, label %fail, label %make
make:
  %whole = add i64 %size, 16
  %block = call ptr @malloc(i64 %whole)
  %failed = icmp eq ptr %block, null
  br i1 %failed, label %fail, label %ok
fail:
  call void @llvm.trap()
  unreachable
ok:
  store i64 %size, ptr %block, align 8
  %made = atomicrmw add ptr @heap_made, i64 1 monotonic
  %bytes = atomicrmw add ptr @heap_bytes, i64 %size monotonic
  %p = getelementptr inbounds i8, ptr %block, i64 16
  ret ptr %p
}
define EXPORT noalias ptr @kaelort_alloc_zero(i64 %size) {
  %p = call ptr @kaelort_alloc(i64 %size)
  %some = icmp ne i64 %size, 0
  br i1 %some, label %zero, label %done
zero:
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 %size, i1 false)
  ret ptr %p
done:
  ret ptr %p
}
define EXPORT void @kaelort_free(ptr %p) {
  %none = icmp eq ptr %p, null
  br i1 %none, label %done, label %release
release:
  %block = getelementptr inbounds i8, ptr %p, i64 -16
  %size = load i64, ptr %block, align 8
  call void @free(ptr %block)
  %freed = atomicrmw add ptr @heap_freed, i64 1 monotonic
  %bytes = atomicrmw sub ptr @heap_bytes, i64 %size monotonic
  ret void
done:
  ret void
}
define internal ptr @resize_block(ptr %p, i64 %size) alwaysinline {
  %too_big = icmp ugt i64 %size, 18446744073709551599
  br i1 %too_big, label %fail, label %resize
resize:
  %block = getelementptr inbounds i8, ptr %p, i64 -16
  %before = load i64, ptr %block, align 8
  %whole = add i64 %size, 16
  %new = call ptr @realloc(ptr %block, i64 %whole)
  %failed = icmp eq ptr %new, null
  br i1 %failed, label %fail, label %ok
fail:
  call void @llvm.trap()
  unreachable
ok:
  store i64 %size, ptr %new, align 8
  %more = sub i64 %size, %before
  %bytes = atomicrmw add ptr @heap_bytes, i64 %more monotonic
  %out = getelementptr inbounds i8, ptr %new, i64 16
  ret ptr %out
}
define EXPORT i64 @kaelort_alloc_count() {
  %n = load atomic i64, ptr @heap_made monotonic, align 8
  ret i64 %n
}
define EXPORT i64 @kaelort_free_count() {
  %n = load atomic i64, ptr @heap_freed monotonic, align 8
  ret i64 %n
}
define EXPORT i64 @kaelort_live_bytes() {
  %n = load atomic i64, ptr @heap_bytes monotonic, align 8
  ret i64 %n
}
"""


def heap(target: str, counted: bool, own: bool) -> str:
    """`own`: the runtime hands out the memory itself (heap_make, heap_zero, heap_resize, heap_release in runtime.c), not the C library: small
    blocks come from lists that each thread has for itself, large ones grow where they are."""
    make, make_zero, resize, release = (
        ("heap_make", "heap_zero(i64 %size)", "heap_resize", "heap_release") if own else
        ("malloc", "calloc(i64 1, i64 %size)", "realloc", "free")
    )
    text = DECLARED + ("" if own else C_HEAP) + SHARED + (COUNTED if counted else PLAIN)
    return text.replace("EXPORT ", public(target)).replace("MAKE_ZERO", make_zero).replace("MAKE", make).replace("RESIZE", resize).replace("RELEASE", release)
