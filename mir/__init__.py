"""Kaelo MIR (typed CFG): verified lowering, reference interpreter, and differential-test target.

Exports are loaded lazily so importing the light data structures (`mir.ir`) does not pull in
the lowering, collections, interpreter or verifier.  Codegen imports `mir.ir` for the pilot
and `kaelo check` still never loads any MIR execution modules.
"""
from __future__ import annotations

from importlib import import_module

_EXPORTS = {
    "EnumValue": "mir.aggregates", "StructValue": "mir.aggregates", "TypeTable": "mir.aggregates",
    "ArrayValue": "mir.collections", "MapValue": "mir.collections", "MirValueError": "mir.collections",
    "SetValue": "mir.collections", "SliceValue": "mir.collections", "TextValue": "mir.collections",
    "VecValue": "mir.collections",
    "Alias": "mir.ir", "Binary": "mir.ir", "Block": "mir.ir", "Branch": "mir.ir", "Builtin": "mir.ir",
    "Call": "mir.ir", "Cast": "mir.ir", "Compare": "mir.ir", "Const": "mir.ir", "Copy": "mir.ir",
    "Drop": "mir.ir", "EnumDef": "mir.ir", "EnumTest": "mir.ir", "FnRef": "mir.ir", "Forget": "mir.ir",
    "GetField": "mir.ir", "GetTuple": "mir.ir", "GetVariantField": "mir.ir", "Intrinsic": "mir.ir",
    "Invoke": "mir.ir", "Jump": "mir.ir", "Local": "mir.ir", "MakeEnum": "mir.ir",
    "MakeStruct": "mir.ir", "MakeTuple": "mir.ir", "MirError": "mir.ir", "MirFunction": "mir.ir",
    "MirProgram": "mir.ir", "MirSignature": "mir.ir", "MirUnsupported": "mir.ir", "MirVerifyError": "mir.ir", "Move": "mir.ir",
    "ReleaseVariant": "mir.ir", "Return": "mir.ir", "SCALAR_TYPES": "mir.ir", "StructDef": "mir.ir",
    "TEXT_TYPES": "mir.ir", "TextConvert": "mir.ir", "TextEqual": "mir.ir", "TextLength": "mir.ir",
    "Trap": "mir.ir", "TrapText": "mir.ir", "Unary": "mir.ir", "Unreachable": "mir.ir",
    "MirFuelExhausted": "mir.interpret", "MirTrap": "mir.interpret", "run": "mir.interpret",
    "lower_function": "mir.lower", "lower_program": "mir.lower",
    "verify_function": "mir.verify", "verify_program": "mir.verify",
}

__all__ = sorted(_EXPORTS)


def __getattr__(name: str):
    if name not in _EXPORTS:
        raise AttributeError(f"module 'mir' has no attribute {name!r}")
    value = getattr(import_module(_EXPORTS[name]), name)
    globals()[name] = value
    return value
