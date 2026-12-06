"""Exact ranked-query capacity for a promised finite group table."""

import json
import sys


def solve(table):
    n = len(table)
    identity = table[0].index(0)
    fresh = n

    def certificate(pairs):
        return {
            "capacity": len(pairs),
            "queries": [query for query, _ in pairs],
            "witness_records": [(x, y, table[x][y]) for _, (x, y) in pairs],
        }

    if n == 1:
        return certificate([((fresh, fresh, fresh), (0, 0))])
    if n == 2:
        return certificate([
            ((1 - x, 1 - y, 1 - table[x][y]), (x, y))
            for x in range(n) for y in range(n)
        ])

    noncommuting = next(
        ((x, y) for x in range(n) for y in range(x)
         if table[x][y] != table[y][x]), None
    )
    if noncommuting is None:
        a, b = [x for x in range(n) if x != identity][:2]
        inverse = table[a].index(identity)
        y = next(x for x in range(n) if x not in (identity, inverse))
        e = identity
        return certificate([
            ((e, e, e), (a, y)),
            ((e, e, fresh), (a, inverse)),
            ((e, a, a), (b, e)),
            ((e, fresh, e), (a, e)),
            ((a, e, a), (e, b)),
            ((fresh, e, e), (e, a)),
            ((a, a, fresh), (e, e)),
        ])

    a, b = noncommuting
    e = identity
    t = table[a][b]
    conjugate = table[b].index(t)
    d = next(x for x in range(n)
             if x not in (e, a, b) and table[x].index(t) not in (e, a, b, conjugate))
    column = table[d].index(t)
    return certificate([
        ((e, e, t), (a, a)),
        ((b, b, a), (d, column)),
        ((a, a, b), (b, conjugate)),
        ((e, e, b), (a, b)),
        ((e, b, b), (a, e)),
        ((e, b, a), (b, e)),
        ((fresh, b, b), (e, a)),
        ((fresh, fresh, fresh), (e, b)),
    ])


if __name__ == "__main__":
    json.dump(solve(json.load(sys.stdin)["table"]), sys.stdout)
    print()
