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


def changes_receiver(name: str) -> bool:
    return name in CHANGES
