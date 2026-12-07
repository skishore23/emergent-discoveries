"""Original named permutation optimization on disclosed small rings."""

from itertools import permutations
import json


def native_locks(counts, capacity):
    return [(position, index, capacity - 1 - index)
            for position, count in enumerate(counts) for index in range(count)]


def exact_named(positions, capacity, locks, operation_limit=2_000_000):
    if not 0 <= capacity <= 5:
        raise ValueError("named enumeration capacity guard")
    choices = list(permutations(range(capacity)))
    ongoing = {tuple(range(capacity)): []}
    composed = 0
    for position in range(positions):
        edges = [(left, right) for owner, left, right in locks if owner == position]
        permitted = [row for row in choices if all(row[left] == right for left, right in edges)]
        composed += len(permitted) * len(ongoing)
        if composed > operation_limit:
            raise ValueError("named enumeration work bound")
        following = {}
        for former, witness in ongoing.items():
            for handoff in permitted:
                composed_wiring = tuple(handoff[name] for name in former)
                following.setdefault(composed_wiring, [*witness, handoff])
        ongoing = following
    best = max(ongoing, key=lambda row: sum(source == target for source, target in enumerate(row)))
    return {"fixed": sum(source == target for source, target in enumerate(best)),
            "return_permutation": best, "named_handoffs": ongoing[best],
            "reachable_returns": len(ongoing), "composition_checks": composed}


if __name__ == "__main__":
    rows = []
    for name, capacity, counts, optimum in (
        ("all-or-none pentagon", 2, [1, 1, 1, 1, 1], 0),
        ("partly short pentagon", 4, [2, 2, 2, 2, 1], 2),
        ("alternating seven-cycle", 3, [1, 2, 1, 2, 1, 2, 1], 1),
        ("even feasible three-color", 3, [1, 2, 1, 2, 1, 2], 3),
        ("empty", 0, [0, 0, 0], 0),
    ):
        checks = exact_named(len(counts), capacity, native_locks(counts, capacity))
        assert checks["fixed"] == optimum
        rows.append({"case": name, "guard": "disjoint", "capacity": capacity, "counts": counts, **checks})
    paths = [(position, 0, 0) if position % 2 == 0 else (position, 0, 1) for position in range(10)]
    checks = exact_named(10, 2, paths)
    assert checks["fixed"] == 0
    rows.append({"case": "long fragments on even ring", "guard": "overlapping locks",
                 "capacity": 2, "locks": paths, **checks})
    print(json.dumps(rows, indent=2))
