"""Contract snapshots: which parameters `old(...)` reads, derived once for every backend."""
from __future__ import annotations

from dataclasses import dataclass

from sema.owners.places import before_call, field_path, owner


@dataclass(frozen=True)
class SnapshotPlace:
    decl: int
    path: tuple
    place: object


@dataclass(frozen=True)
class ContractSnapshotPlan:
    roots: tuple[int, ...] = ()
    places: tuple[SnapshotPlace, ...] = ()

    def __bool__(self) -> bool:
        return bool(self.roots)

    @staticmethod
    def old_name(decl: int, path: tuple) -> str:
        return ".".join(map(str, ("old", decl, *path)))


def plan_contract_snapshots(tf, clauses) -> ContractSnapshotPlan:
    """Every parameter place read under `old(...)` in the selected ensure clauses."""
    params = {p.node_id for p in tf.ast.params}
    places: list[SnapshotPlace] = []
    roots: list[int] = []
    seen: set[tuple[int, tuple]] = set()
    root_seen: set[int] = set()

    def collect(place):
        root = owner(place)
        decl = tf.resolved.get(root.node_id)
        if decl in params:
            path = field_path(place)
            key = (decl, path)
            if key not in seen:
                seen.add(key)
                places.append(SnapshotPlace(decl, path, place))
            if decl not in root_seen:
                root_seen.add(decl)
                roots.append(decl)
        return place

    for clause in clauses:
        if clause is not None:
            before_call(clause, collect)
    return ContractSnapshotPlan(tuple(roots), tuple(places))
