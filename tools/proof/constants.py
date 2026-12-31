"""Constants shared by the prover engine and contract orchestration."""
from __future__ import annotations

from core.tree import ClosureExpr, DeferStmt, LockStmt, ParallelScopeStmt, UnsafeStmt
from tools.linear import either, eq, le, lt

STEPS = 1_000_000  # for one function
QUESTION = 40_000  # for one question about it
WAYS = 400       # through one function
TOGETHER = 16    # so many ways at one place become one
FEW = 4          # a condition of a contract that is true on more ways than these says nothing
LAPS = 8         # a loop with so few rounds is followed round by round
LINKED = 6       # so many elements of a list are compared with a new one
SHORT = 60       # a function with so few parts is followed where it is called
DOUBTS = 8       # so many ways are remembered on which one promise is not shown
NOT_FOLLOWED = (ClosureExpr, DeferStmt, LockStmt, ParallelScopeStmt, UnsafeStmt)
COMPARE = {"<": lt, "<=": le, "==": eq, ">": lambda x, y: lt(y, x), ">=": lambda x, y: le(y, x), "!=": lambda x, y: either(lt(x, y), lt(y, x))}
LONGEST = (1 << 63) - 1
TEXT = ("Str", "String")
SAME = {"slice_view", "vec_clone", "deep_clone", "lib_copy", "lib_str_clone", "lib_as_str", "lib_as_bytes", "lib_from_str", "lib_take"}
LOOKS = SAME | {"lib_len", "lib_get", "lib_look", "lib_contains", "lib_cut", "lib_eq", "lib_cmp", "lib_opt_is_some", "lib_opt_is_none", "lib_res_is_ok",
                "lib_res_is_err", "lib_unwrap_or", "slice_first", "slice_last", "vec_capacity", "lib_map_keys", "lib_set_contains"}
SHORTER = {"vec_pop", "vec_try_pop", "vec_swap_remove"}
NEVER_STOPS = LOOKS - {"lib_cut"} | {"vec_resize", "vec_push"}  # what a contract may use without a proof that it can be computed
REORDER = {"vec_swap", "vec_sort", "vec_reverse"}
