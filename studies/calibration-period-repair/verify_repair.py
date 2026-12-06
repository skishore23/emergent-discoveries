"""Independent native replay and optimum checking for period repair."""
from collections import Counter
import json
import sys


def native_cycles(a, b):
    n = len(a)
    assert n >= 2 and len(b) == n
    assert all(type(x) is int for x in a+b)
    assert set(a) == set(b) == set(range(n))
    source = {s: c for c, s in enumerate(a)}
    unseen = set(range(n))
    result = []
    for start in range(n):
        if start not in unseen:
            continue
        current = start
        cycle = []
        while current in unseen:
            cycle.append(current)
            unseen.remove(current)
            current = source[b[current]]
        assert current == start
        result.append(cycle)
    return result


def exact_groups(lengths, order):
    counts = Counter(x % order for x in lengths)
    fixed = counts.pop(0, 0)
    for r in sorted(counts):
        complement = order-r
        if complement < r:
            continue
        if complement == r:
            n, counts[r] = divmod(counts[r], 2)
        else:
            n = min(counts[r], counts[complement])
            counts[r] -= n
            counts[complement] -= n
        fixed += n
    residues = tuple(sorted(r for r in counts if counts[r]))
    start = tuple(counts[r] for r in residues)

    # Compute the optimal residual via forward prefix extension.
    from itertools import product
    best = {start: 0}
    zero = tuple(0 for _ in start)
    for left in product(*(range(cap, -1, -1) for cap in start)):
        current = best[left]
        for i, count in enumerate(left):
            if not count:
                continue
            after = left[:i]+(count-1,)+left[i+1:]
            closes = sum(r*c for r,c in zip(residues, after)) % order == 0
            best[after] = max(best.get(after, -1), current+closes)
    return fixed + best[zero]


def verify(channels, order, answer):
    a, b = channels
    n = len(a)
    assert type(order) is int and order >= 2 and n % order == 0
    original = native_cycles(a, b)
    assert all(len(cycle) >= 2 for cycle in original)
    repaired = b.copy()
    for x, y in answer["swaps"]:
        assert type(x) is type(y) is int and 0 <= x < n and 0 <= y < n and x != y
        repaired[x], repaired[y] = repaired[y], repaired[x]
    assert repaired == answer["repaired_channel"]
    assert all(len(cycle) == order for cycle in native_cycles(a, repaired))

    calibration = answer["calibration"]
    modulus = calibration["modulus"]
    assert type(modulus) is int and modulus > 0
    offsets, stations, observations = (calibration[name] for name in
                                         ("offsets", "columns", "symbols"))
    for values, size in ((offsets, 2), (stations, n), (observations, n)):
        assert len(values) == len(set(values)) == size
        assert all(type(x) is int and 0 <= x < modulus for x in values)
    from math import gcd
    assert modulus//gcd(offsets[1]-offsets[0], modulus) == order
    for h, row in enumerate((a, repaired)):
        assert all((offsets[h]+stations[c]-observations[s]) % modulus == 0
                   for c,s in enumerate(row))

    lengths = list(map(len, original))
    if answer["kind"] == "character":
        t = answer["multiplier"]
        assert type(t) is int and 1 <= t < order and gcd(t, order) == 1
        upper, residue = divmod(sum((t*x % order) or order for x in lengths), order)
        assert residue == 0
    else:
        assert answer["kind"] == "residue_dp"
        upper = exact_groups(lengths, order)
    assert len(answer["swaps"]) == len(original)+n//order-2*upper


if __name__ == "__main__":
    packet = json.load(sys.stdin)
    verify(packet["channels"], packet["order"], packet["answer"])
    print("verified")
