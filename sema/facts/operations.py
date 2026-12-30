"""What the library's methods do with the value they are called on, by name.

This is asked before types are known (what a closure changes); after that the operation itself says so.
"""
from __future__ import annotations

# A list, map, text, set, heap or generator changes.
CHANGES = frozenset("""
    push pop insert remove clear push_str push_byte extend extend_from_slice sort sort_by sort_by_key reverse truncate retain
    resize reserve append swap fill swap_remove copy_from_slice push_front pop_front __try_pop
    shuffle next_u64 next_f64 range rewind reset
""".split())


def changes_receiver(name: str) -> bool:
    return name in CHANGES
