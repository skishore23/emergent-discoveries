"""Ordinary exact ordered-witness search for the masked Latin-table task."""

import json
import sys
from functools import cache
from itertools import product


def records(instance):
    table, holes = instance["table"], instance["holes"]
    n = len(table)
    labels = set(range(n))
    if n < 6 or any(
        len(row) != n or any(type(s) is not int for s in row) or set(row) != labels for row in table
    ):
        raise ValueError("invalid Latin rows")
    if any(set(column) != labels for column in zip(*table, strict=True)):
        raise ValueError("invalid Latin columns")
    if len(holes) > n or any(
        len(cell) != 2 or any(type(x) is not int or x not in labels for x in cell) for cell in holes
    ):
        raise ValueError("invalid erasure list")
    erased = set(map(tuple, holes))
    if len(erased) != len(holes):
        raise ValueError("duplicate erasure")
    return [
        (r, c, s) for r, row in enumerate(table) for c, s in enumerate(row) if (r, c) not in erased
    ]


def exact(instance, upper=8):
    active = records(instance)
    n = len(instance["table"])
    axis = [[0] * (n + 1) for _ in range(3)]
    for i, point in enumerate(active):
        for a, label in enumerate(point):
            axis[a][label] |= 1 << i
    masks = {}
    for r, c, s in product(range(n + 1), repeat=3):
        masks.setdefault(axis[0][r] | axis[1][c] | axis[2][s], (r, c, s))
    visits = 0

    @cache
    def search(remaining, bound):
        nonlocal visits
        visits += 1
        if not remaining or not bound:
            return ()
        best = ()
        next_states = {mask & remaining: q for mask, q in masks.items() if remaining & ~mask}
        for child in sorted(next_states, key=int.bit_count, reverse=True):
            if child.bit_count() + 1 <= len(best):
                break
            tail = search(child, bound - 1)
            if len(tail) + 1 > len(best):
                removed = remaining ^ child
                witness = active[(removed & -removed).bit_length() - 1]
                best = ((next_states[child], witness), *tail)
            if len(best) == bound:
                break
        return best

    chain = search((1 << len(active)) - 1, upper)
    return {
        "capacity": len(chain),
        "queries": [q for q, _ in chain],
        "witnesses": [w for _, w in chain],
        "upper_certificate": {"kind": "native_exhaustion", "data": None},
    }, {"distinct_incidence_masks": len(masks), "visited_states": visits}


def check_lower(instance, result):
    active = set(records(instance))
    n = len(instance["table"])
    m = result["capacity"]
    assert type(m) is int and 0 <= m <= 8
    queries, witnesses = result["queries"], result["witnesses"]
    assert len(queries) == len(witnesses) == m
    certificate = result["upper_certificate"]
    assert isinstance(certificate["kind"], str) and "data" in certificate
    for j, (query, witness) in enumerate(zip(queries, witnesses, strict=True)):
        assert len(query) == len(witness) == 3
        assert all(type(x) is int and 0 <= x <= n for x in query)
        assert all(type(x) is int for x in witness) and tuple(witness) in active
        assert all(a != b for a, b in zip(query, witness, strict=True))
        assert all(
            any(a == b for a, b in zip(prior, witness, strict=True)) for prior in queries[:j]
        )


def main():
    if sys.argv[1:] == ["check"]:
        data = json.load(sys.stdin)
        check_lower(data["instance"], data["result"])
        optimum, _ = exact(data["instance"])
        assert optimum["capacity"] == data["result"]["capacity"]
        return
    result, _ = exact(json.load(sys.stdin))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
