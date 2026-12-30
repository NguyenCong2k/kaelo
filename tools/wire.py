"""Messages in JSON-RPC over the input and the output of this process: what `kaelo mcp` and `kaelo lsp` have in common."""
from __future__ import annotations

import json
import os


class NoMessage(Exception):
    """What came is no JSON."""


def pipes():
    """(where questions come from, where answers go). Only messages may go there: whoever prints something, clang too, now writes to the
    other output, and finds no input."""
    questions, answers = os.fdopen(os.dup(0), "rb"), os.fdopen(os.dup(1), "wb")
    nothing = os.open(os.devnull, os.O_RDONLY)
    os.dup2(nothing, 0)
    os.dup2(2, 1)
    return questions, answers


def read(body: bytes):
    try:
        return json.loads(body)
    except (ValueError, RecursionError) as why:  # the second one: too many brackets inside each other
        raise NoMessage from why


def written(message: dict) -> bytes:
    """In ASCII: half of a letter, which JSON can carry, is no text that could be sent as it is."""
    return json.dumps({"jsonrpc": "2.0", **message}).encode()


def wrong(at, code: int, why) -> dict:
    return {"id": at, "error": {"code": code, "message": f"{type(why).__name__}: {why}" if isinstance(why, Exception) else why}}
