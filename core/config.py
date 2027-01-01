"""Frozen build configuration passed separately from the immutable `TypedProgram`."""
from __future__ import annotations

from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Mapping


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
    mir_pilot: bool = True              # production default; tests may set False as the independent AST oracle


@dataclass(frozen=True)
class ContractPlan:
    """Per-build decision about which contracts codegen emits; never stored on sema data."""
    kept: Mapping[str, tuple[int, ...]] = field(default_factory=dict)
    kept_requires: Mapping[str, tuple[int, ...]] = field(default_factory=dict)
    # canonical function -> tuple of (require index, reason code, evidence pairs); recorded
    # by plan_contracts from the prover facts it already computed, never by re-running it.
    require_reasons: Mapping[str, tuple[tuple[int, str, tuple[tuple[str, object], ...]], ...]] = field(default_factory=dict)
    # canonical function -> tuple of (ensure index, reason code, evidence pairs), one entry per
    # postcondition obligation so reports explain kept/removed/disabled_by_configuration per clause.
    ensure_reasons: Mapping[str, tuple[tuple[int, str, tuple[tuple[str, object], ...]], ...]] = field(default_factory=dict)

    def __post_init__(self):
        object.__setattr__(self, "kept", MappingProxyType(dict(self.kept)))
        object.__setattr__(self, "kept_requires", MappingProxyType(dict(self.kept_requires)))
        frozen = {}
        for name, entries in self.require_reasons.items():
            frozen[name] = tuple((idx, reason, tuple((str(k), v) for k, v in evidence))
                                 for idx, reason, evidence in entries)
        object.__setattr__(self, "require_reasons", MappingProxyType(frozen))
        frozen_ensure = {}
        for name, entries in self.ensure_reasons.items():
            frozen_ensure[name] = tuple((idx, reason, tuple((str(k), v) for k, v in evidence))
                                        for idx, reason, evidence in entries)
        object.__setattr__(self, "ensure_reasons", MappingProxyType(frozen_ensure))

    @staticmethod
    def _name(tf) -> str:
        return tf.canonical_name or tf.ast.name

    def require_decision(self, tf, index: int):
        """(reason, evidence dict) recorded for one entry require, or (None, {})."""
        for idx, reason, evidence in self.require_reasons.get(self._name(tf), ()):
            if idx == index:
                return reason, dict(evidence)
        return None, {}

    def ensure_decision(self, tf, index: int):
        """(reason, evidence dict) recorded for one ensure clause, or (None, {})."""
        for idx, reason, evidence in self.ensure_reasons.get(self._name(tf), ()):
            if idx == index:
                return reason, dict(evidence)
        return None, {}

    def promised(self, tf, profile: str) -> list[tuple]:
        """Each `ensure` checked for this function in this build, with its text."""
        kept = self.kept.get(self._name(tf), ())
        return [both for i, both in enumerate(zip(tf.ast.ensures, tf.ensures)) if profile == "debug" or i in kept]

    def checked_requires(self, typed, tf, config: BuildConfig):
        """The exact entry checks seen by code generation and GPU residency analysis."""
        if config.profile == "debug" or config.check_entry_contracts and any(a.name == "export_c" for a in tf.ast.attributes):
            return range(len(tf.requires))
        return self.kept_requires.get(self._name(tf), ()) if config.keep_contracts else ()
