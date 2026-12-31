"""Frozen build configuration passed separately from the immutable `TypedProgram`."""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class BuildConfig:
    target: str = "win64"
    cpu: str = "avx2"
    profile: str = "release"            # or "debug": every contract is checked, and a debugger can follow
    checked: bool = True                # + - * stop the program when the result does not fit
    debug_traps: bool = False           # it says why and where it stops
    takes_stops: bool = False           # an @export_c function that stops itself says so to its caller, if that wants it
    emit_exe: bool = False
    emit_test_runner: bool = False
    lto: bool = False
    sanitize: str | None = None         # "address" or "thread": clang puts checks around every use of memory
    heap_stats: bool = True
    check_entry_contracts: bool = False  # also in a release, where C calls an @export_c function
    keep_contracts: bool = False        # keep required entry checks and unproven postconditions in release
    clang_flags: tuple[str, ...] = ("-mavx2",)
    gpu: bool = False                   # the loops of @gpu functions run on a graphics card if there is one
