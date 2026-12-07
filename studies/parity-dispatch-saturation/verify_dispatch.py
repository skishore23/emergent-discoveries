"""Native enumeration and certificate checker for original dispatch data."""
import json
import random
import sys
from itertools import product
from time import perf_counter

from parity_dispatch import cut_minimum, lift, solve


def native_balance(n, arcs, values):
    return tuple(sum(x for (u, _, _, _), x in zip(arcs, values) if u == v)
                 - sum(x for (_, w, _, _), x in zip(arcs, values) if w == v)
                 for v in range(n))


def check(n, arcs, b):
    b = tuple(b)
    catalog = {}
    for x in product(*(range(lo, hi + 1) for _, _, lo, hi in arcs)):
        if native_balance(n, arcs, x) == b:
            catalog[tuple(xi % 2 for xi in x)] = x
    intervals = {}
    for r in product(*(sorted({lo % 2, hi % 2}) if lo == hi else (0, 1)
                       for _, _, lo, hi in arcs)):
        if any((a - z) % 2 for a, z in zip(native_balance(n, arcs, r), b)):
            continue
        intervals[r] = [[x for x in range(lo, hi + 1) if x % 2 == bit]
                        for (_, _, lo, hi), bit in zip(arcs, r)]
        witness = lift(n, arcs, b, r)
        assert (witness is not None) == (r in catalog)
        if witness is not None:
            assert native_balance(n, arcs, witness) == b
            assert all(x in allowed for x, allowed in zip(witness, intervals[r]))
    assert catalog.keys() <= intervals.keys()

    def native_slack(cut, r):
        side = {v for v in range(n) if cut & (1 << v)}
        maximum = 0
        for (u, v, _, _), allowed in zip(arcs, intervals[r]):
            if u in side and v not in side:
                maximum += max(allowed)
            if v in side and u not in side:
                maximum -= min(allowed)
        return maximum - sum(b[v] for v in side)

    for cut in range(1 << n):
        expected = min((native_slack(cut, r) for r in intervals), default=None)
        obtained = cut_minimum(n, arcs, b, cut)
        if expected is None:
            assert obtained is None
        else:
            slack, r = obtained
            assert tuple(r) in intervals
            assert slack == expected == native_slack(cut, tuple(r))
    verdict = solve(n, arcs, b)
    status = verdict["status"]
    if not intervals:
        assert status == "empty"
    elif catalog.keys() == intervals.keys():
        assert status == "saturated"
    else:
        r = tuple(verdict["bits"])
        assert r in intervals and r not in catalog
        if status == "total":
            assert verdict["imbalance"] == sum(b) != 0
        else:
            assert status == "cut"
            assert native_slack(verdict["cut"], r) == verdict["margin"] < 0
    return [len(intervals), len(catalog), 1 << n, verdict]


def development():
    yield 0, [], []
    yield 2, [(0, 1, 0, 1), (0, 1, 0, 1)], [0, 0]
    yield 2, [(0, 1, 0, 1), (1, 0, 0, 1)], [0, 0]
    yield 2, [(0, 1, 0, 2)], [-2, 0]
    yield 3, [(0, 1, -3, 0), (1, 0, -2, 2), (2, 2, -1, 0),
              (2, 0, 1, 1)], [-1, 0, 1]
    rng = random.Random(1601)
    for _ in range(400):
        n = rng.randrange(1, 6)
        arcs = []
        for _ in range(rng.randrange(8)):
            lo = rng.randrange(-2, 3)
            arcs.append((rng.randrange(n), rng.randrange(n), lo, lo + rng.randrange(4)))
        x = [rng.randint(lo, hi) for _, _, lo, hi in arcs]
        b = list(native_balance(n, arcs, x))
        if rng.randrange(2):
            b[rng.randrange(n)] += rng.choice((-2, -1, 1, 2))
        yield n, arcs, b


if __name__ == "__main__":
    start = perf_counter()
    cases = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else development()
    records = [check(*case) for case in cases]
    print(json.dumps({"cases": len(records), "disclosures": sum(r[0] for r in records),
                      "lifts": sum(r[1] for r in records), "cuts": sum(r[2] for r in records),
                      "records": records, "elapsed_seconds": perf_counter() - start}))
