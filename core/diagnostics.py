"""Places in a file, error codes and messages."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(slots=True, unsafe_hash=True)  # never changed; a frozen one takes three times as long to make
class Span:
    file: str
    line: int      # 1-based
    col: int       # 1-based
    length: int    # characters

    def to_dict(self) -> dict:
        return {"file": self.file, "line": self.line, "col": self.col, "length": self.length}


class ErrorCode:
    # E1xx: the text of a file
    E101_UNEXPECTED_TOKEN = "E101_UNEXPECTED_TOKEN"
    E102_UNEXPECTED_EOF = "E102_UNEXPECTED_EOF"
    E103_INVALID_LITERAL = "E103_INVALID_LITERAL"
    E104_INVALID_SYNTAX = "E104_INVALID_SYNTAX"
    E105_UNKNOWN_ATTRIBUTE = "E105_UNKNOWN_ATTRIBUTE"
    # E2xx: types, names, ownership, contracts
    E201_ALIAS_VIOLATION = "E201_ALIAS_VIOLATION"
    E202_NOT_A_PLACE = "E202_NOT_A_PLACE"
    E203_IMMUTABLE_PLACE = "E203_IMMUTABLE_PLACE"
    E204_TYPE_MISMATCH = "E204_TYPE_MISMATCH"
    E205_UNDEFINED_NAME = "E205_UNDEFINED_NAME"
    E206_BAD_OPERAND = "E206_BAD_OPERAND"
    E207_NON_BOOL_CONDITION = "E207_NON_BOOL_CONDITION"
    E208_INDEX_NOT_USIZE = "E208_INDEX_NOT_USIZE"
    E209_INDEX_NON_SLICE = "E209_INDEX_NON_SLICE"
    E210_BAD_CALL = "E210_BAD_CALL"
    E211_RETURN_TYPE = "E211_RETURN_TYPE"
    E212_MISSING_RETURN = "E212_MISSING_RETURN"
    E213_READONLY_MUTATION = "E213_READONLY_MUTATION"
    E214_OLD_OUTSIDE_ENSURE = "E214_OLD_OUTSIDE_ENSURE"
    E215_IMPURE_CONTRACT = "E215_IMPURE_CONTRACT"
    E216_UNSUPPORTED_TYPE = "E216_UNSUPPORTED_TYPE"
    E217_DUPLICATE_DEFINITION = "E217_DUPLICATE_DEFINITION"
    E218_CONTRACT_HASH_MISMATCH = "E218_CONTRACT_HASH_MISMATCH"
    E219_INVALID_CONTROL_FLOW = "E219_INVALID_CONTROL_FLOW"
    E220_BAD_ATTRIBUTE = "E220_BAD_ATTRIBUTE"
    E221_PARTIAL_MOVE = "E221_PARTIAL_MOVE"
    E222_UNSAFE_REQUIRED = "E222_UNSAFE_REQUIRED"
    E223_NON_SEND_TYPE = "E223_NON_SEND_TYPE"
    E224_INVALID_CONST = "E224_INVALID_CONST"
    E225_MUT_MISSING = "E225_MUT_MISSING"
    E226_CASE_MISSING = "E226_CASE_MISSING"
    E227_CIRCULAR_IMPORT = "E227_CIRCULAR_IMPORT"
    E228_PRIVATE = "E228_PRIVATE"
    E229_USED_AFTER_MOVE = "E229_USED_AFTER_MOVE"
    E230_VIEW_KEPT = "E230_VIEW_KEPT"
    E231_VIEW_RETURNED = "E231_VIEW_RETURNED"
    E232_CHANGED_WHILE_VIEWED = "E232_CHANGED_WHILE_VIEWED"
    E233_INTERFACE_NOT_MET = "E233_INTERFACE_NOT_MET"
    E234_EFFECT_NOT_SAID = "E234_EFFECT_NOT_SAID"
    E235_DATA_RACE = "E235_DATA_RACE"
    E236_NOT_WRITTEN_YET = "E236_NOT_WRITTEN_YET"
    # E3xx: stops of a running program
    E301_REQUIRE_FAILED = "E301_REQUIRE_FAILED"
    E302_ENSURE_FAILED = "E302_ENSURE_FAILED"
    E303_RUNTIME_ERROR = "E303_RUNTIME_ERROR"
    E304_INT_OVERFLOW = "E304_INT_OVERFLOW"
    # E4xx: building, and the tools it needs
    E401_CODEGEN_UNSUPPORTED = "E401_CODEGEN_UNSUPPORTED"
    E402_CODEGEN_ERROR = "E402_CODEGEN_ERROR"
    E403_TOOL_MISSING = "E403_TOOL_MISSING"
    # W3xx: worth a look
    W301_WHOLE_COPY = "W301_WHOLE_COPY"


@dataclass
class Diagnostic:
    code: str
    message: str
    severity: str = "error"
    span: Span | None = None
    node_id: int | None = None
    clause: str | None = None
    counterexample: Any = None
    suggested_fix: str | None = None

    def to_dict(self) -> dict:
        return {
            "code": self.code,
            "severity": self.severity,
            "message": self.message,
            "span": self.span.to_dict() if self.span is not None else None,
            "node_id": self.node_id,
            "clause": self.clause,
            "counterexample": json_safe(self.counterexample),
            "suggested_fix": self.suggested_fix,
        }


class KaeloDiagnosticError(Exception):
    """Base error carrying one structured Diagnostic."""
    def __init__(self, diagnostic: Diagnostic):
        super().__init__(f"{diagnostic.code}: {diagnostic.message}")
        self.diagnostic = diagnostic


class ParseError(KaeloDiagnosticError):
    pass


def json_safe(value: Any) -> Any:
    """Convert NaN/Inf to strings and arbitrary values to JSON-serialisable values."""
    import math
    if isinstance(value, bool):
        return value
    if isinstance(value, float):
        if math.isnan(value):
            return "nan"
        if math.isinf(value):
            return "inf" if value > 0 else "-inf"
        return value
    if isinstance(value, (int, str)) or value is None:
        return value
    if isinstance(value, (list, tuple)):
        return [json_safe(v) for v in value]
    if isinstance(value, dict):
        return {str(k): json_safe(v) for k, v in value.items()}
    if isinstance(value, Span):
        return value.to_dict()
    if hasattr(value, "to_json"):
        return json_safe(value.to_json())
    return repr(value)
