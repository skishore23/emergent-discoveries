"""Frozen public evaluation. Native comparators do not use the constructor."""
import itertools
import json
import math
import random

from affine_checksum import construct


def accepts(query, point):
    return all(label is None or label != x for label, x in zip(query, point))


def native_point(p, H, b, point):
    return (len(point) == len(H[0])
            and all(type(x) is int and 0 <= x < p for x in point)
            and all(sum(a * x for a, x in zip(row, point)) % p == target
                    for row, target in zip(H, b)))


def verify(p, H, b, menu):
    d = len(H[0])
    for i, pair in enumerate(menu):
        query, record = pair["query"], pair["record"]
        if len(query) != d or any(label is not None and (
                type(label) is not int or not 0 <= label < p) for label in query):
            return False
        if not native_point(p, H, b, record):
            return False
        if next((j for j, previous in enumerate(menu[:i + 1])
                 if accepts(previous["query"], record)), None) != i:
            return False
    return True


def native_records(p, H, b):
    return [point for point in itertools.product(range(p), repeat=len(H[0]))
            if native_point(p, H, b, point)]


class SearchCap(Exception):
    pass


def native_dp(p, d, records):
    if len(records) > 25 or (p + 1) ** d > 20000:
        return {"status": "size cap"}
    masks = set()
    for query in itertools.product([None, *range(p)], repeat=d):
        masks.add(sum(1 << i for i, x in enumerate(records) if accepts(query, x)))
    masks.discard(0)
    masks = sorted(masks)
    memo = {0: 0}
    calls = 0
    transitions = 0

    def optimum(residual):
        nonlocal calls, transitions
        if residual in memo:
            return memo[residual]
        calls += 1
        if calls > 350000:
            raise SearchCap
        best = 0
        remaining = residual.bit_count()
        for mask in masks:
            covered = mask & residual
            if not covered:
                continue
            if remaining - covered.bit_count() + 1 <= best:
                continue
            transitions += 1
            best = max(best, 1 + optimum(residual ^ covered))
            if best == remaining:
                break
        memo[residual] = best
        return best

    result = {"status": "exact", "query_masks": len(masks)}
    try:
        result["optimum"] = optimum((1 << len(records)) - 1)
    except SearchCap:
        result["status"] = "state cap"
    result.update(states=calls, transitions=transitions)
    return result


def product_evaluation_rank(p, d, records):
    pivots = {}
    for point in records:
        row = [1]
        for x in point:
            row += [x * y % p for y in row]
        for j in range(len(row)):
            value = row[j]
            if value == 0:
                continue
            if j not in pivots:
                inverse = pow(value, -1, p)
                pivots[j] = [x * inverse % p for x in row]
                break
            row = [(x - value * y) % p for x, y in zip(row, pivots[j])]
    assert not pivots or max(pivots) < 2**d
    return len(pivots)


def guarded_fixture(p, d, r, seed):
    randomizer = random.Random(seed)
    levels = randomizer.sample(range(p), d)
    scales = [randomizer.randrange(1, p) for _ in levels]
    H = [[scale * pow(level, i, p) % p for level, scale in zip(levels, scales)]
         for i in range(r)]
    return p, H, [0] * (r - 1) + [randomizer.randrange(1, p)]


def main():
    cases = [(f"public-{seed}", True, guarded_fixture(p, d, r, seed))
             for p, d, r, seed in [(5, 2, 1, 741), (7, 3, 2, 742),
                                    (11, 4, 3, 743), (7, 4, 2, 744),
                                    (7, 5, 3, 745), (11, 5, 3, 746),
                                    (5, 3, 1, 747)]]
    cases += [("fixed-coordinate", False, (7, [[2, 5, 0], [0, 0, 3]], [4, 6])),
              ("target-on-column", False, (7, [[1, 1, 1], [1, 3, 4]], [2, 6])),
              ("composite-modulus", False, (15, [[1, 1]], [1]))]
    results = []
    for name, guarded, (p, H, b) in cases:
        d, r = len(H[0]), len(H)
        row = dict(name=name, p=p, H=H, b=b, guarded=guarded)
        try:
            result = construct(p, H, b)
        except ValueError as exc:
            assert not guarded, (name, str(exc))
            row["guard_rejection"] = str(exc)
        else:
            assert guarded
            prediction = sum(math.comb(d, s) for s in range(r, d + 1))
            assert result["capacity"] == prediction == len(result["menu"])
            assert verify(p, H, b, result["menu"])
            row.update(prediction=prediction, native_replay=True, certificate=result)
            broken = [{"record": [0] * d, "query": result["menu"][0]["query"]}]
            assert not verify(p, H, b, broken)
            broken = [{"record": result["menu"][0]["record"],
                       "query": result["menu"][0]["record"]}]
            assert not verify(p, H, b, broken)
        if name != "composite-modulus":
            records = native_records(p, H, b)
            row["records"] = len(records)
            row["product_evaluation_rank"] = product_evaluation_rank(p, d, records)
            row["native_dp"] = native_dp(p, d, records)
            if guarded:
                assert row["product_evaluation_rank"] == row["prediction"]
                if row["native_dp"]["status"] == "exact":
                    assert row["native_dp"]["optimum"] == row["prediction"]
        results.append(row)
    print(json.dumps({"protocol": "public-v2", "cases": results}, indent=2))


if __name__ == "__main__":
    main()
