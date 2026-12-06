"""Direct small checksum-menu oracle. No degree or support-set bounds."""

from functools import cache
from itertools import product


def native_records(matrix, target, prime):
    width = len(matrix[0])
    return [
        vector for vector in product(range(prime), repeat=width)
        if all(sum(a * x for a, x in zip(row, vector)) % prime == y
               for row, y in zip(matrix, target, strict=True))
    ]


def legal_patterns(records, prime):
    width = len(records[0])
    full = (1 << len(records)) - 1
    incidence = [[0] * (prime + 1) for _ in range(width)]
    for i, record in enumerate(records):
        for j, label in enumerate(record):
            incidence[j][label] |= 1 << i
    return {
        full ^ combine(incidence, query): query
        for query in product(range(prime + 1), repeat=width)
    }


def combine(incidence, query):
    blocked = 0
    for coordinate, label in enumerate(query):
        blocked |= incidence[coordinate][label]
    return blocked


def exact(records, prime):
    if not records:
        return 0, 0, 0, ()
    by_mask = legal_patterns(records, prime)
    masks = set(by_mask) - {0}

    @cache
    def visit(live):
        if not live:
            return ()
        next_choices = {}
        for accepts in masks:
            own = live & accepts
            if own:
                next_choices[live ^ own] = accepts
        best = ()
        for rest in sorted(next_choices, key=int.bit_count, reverse=True):
            if rest.bit_count() + 1 <= len(best):
                break
            suffix = visit(rest)
            if len(suffix) + 1 > len(best):
                label = next_choices[rest]
                chosen = (live ^ rest) & -(live ^ rest)
                best = ((by_mask[label], records[chosen.bit_length() - 1]), *suffix)
            if len(best) == live.bit_count():
                break
        return best

    plan = visit((1 << len(records)) - 1)
    return len(plan), len(masks), visit.cache_info().currsize, plan


def checksums():
    yield "full-rank-guarded-line", 5, [[1, 0, 1], [0, 1, 1]], [1, 2]
    yield "dependent-columns-line", 5, [[1, 0, 1], [0, 1, 0]], [1, 1]
    yield "guarded-plane", 5, [[1, 0, 1, 1], [0, 1, 1, 2]], [1, 3]


if __name__ == "__main__":
    import json
    rows = []
    for case, prime, matrix, target in checksums():
        records = native_records(matrix, target, prime)
        capacity, masks, states, menu = exact(records, prime)
        rows.append({"id": case, "p": prime, "matrix": matrix, "target": target,
                     "native_records": len(records), "capacity": capacity,
                     "query_masks": masks, "native_dp_states": states, "menu": menu})
    print(json.dumps(rows, indent=2))
