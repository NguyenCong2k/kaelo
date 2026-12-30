"""What the library's methods do with the value they are called on, by name.

This is asked before types are known (which parameters are only read, what a closure changes);
after that the operation itself says so.
"""
from __future__ import annotations

# A list, map, text, set, heap or generator changes.
CHANGES = frozenset("""
    push pop insert remove clear push_str push_byte extend extend_from_slice sort sort_by sort_by_key reverse truncate retain
    resize reserve append swap fill swap_remove copy_from_slice push_front pop_front __try_pop
    shuffle next_u64 next_f64 range rewind reset
""".split())
# The value is used up: what was inside it belongs to the result.
TAKES = frozenset("""
    into_inner __unwrap __or and_then map_err ok
""".split())
# Everything else that an Option or a Result has takes it apart as well.
OPTION_READS = frozenset("is_some is_none is_ok is_err clone".split())

# `v.pop()` gives an Option where one of these follows.
ASKED = frozenset("__or is_some is_none is_ok is_err map_err ok and_then".split())
# What the methods give that are no function of std/. T is what the value holds, E the error of a Result, K and V what a map holds,
# R what the closure gives and A the first argument.
GIVES = {
    "list": {
        **dict.fromkeys("filter sorted sorted_by sorted_by_key to_vec to_list".split(), "Vec[T]"),
        **dict.fromkeys("first last find max_by_key min_by_key".split(), "Option[T]"),
        **dict.fromkeys("pop swap_remove".split(), "T"),
        "map": "Vec[R]", "fold": "A", "to_set": "HashSet[T]", "group_by": "HashMap[R,Vec[T]]", "partition": "(Vec[T], Vec[T])",
    },
    "map": {"get": "Option[V]", "keys": "Vec[K]"},
    "set": {"to_vec": "Vec[T]", "to_list": "Vec[T]"},
    "text": {"as_bytes": "Slice[u8]", "split": "Vec[String]", "trim": "Str", "find": "Option[usize]", "find_last": "Option[usize]"},
    "Option": {"__or": "T", "take": "Option[T]", "replace": "Option[T]", "map": "Option[R]", "and_then": "R"},
    "Result": {"__or": "T", "ok": "Option[T]", "map": "Result[R,E]", "map_err": "Result[T,R]", "and_then": "R"},
    "Mutex": {"into_inner": "T"},
    "Channel": {"receive": "Option[T]"},
}


def changes_receiver(name: str) -> bool:
    return name in CHANGES
