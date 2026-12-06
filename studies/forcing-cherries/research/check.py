"""Frozen deterministic comparisons and original-edge checks."""
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import sys
from time import perf_counter, process_time

from exact import Thresholds, certificate
from original import Cut, attainable, graph

ROOT = Path(__file__).resolve().parents[1]


def pair(left, right):
    a, b = left
    x, y = right
    return min(a + y, x + b), min(a, x, b + y)


def dominates(left, right):
    return left[0] >= right[0] and left[1] >= right[1]


def ordinary(limit, base=(1, 1), prune=True):
    states = {1: {base: None}}
    combinations = 0
    dominance_tests = 0
    for n in range(2, limit + 1):
        found = {}
        for i in range(1, n // 2 + 1):
            for left, right in product(states[i], states[n - i]):
                if i == n - i and left > right:
                    continue
                combinations += 1
                found.setdefault(pair(left, right), (i, left, right))
        if prune:
            frontier = {}
            inclusive = -1
            for state in sorted(found, reverse=True):
                dominance_tests += 1
                if state[1] > inclusive:
                    frontier[state] = found[state]
                    inclusive = state[1]
            found = frontier
        states[n] = found
    return states, dict(combinations=combinations, dominance_tests=dominance_tests,
                        retained=sum(map(len, states.values())))


def ordinary_shape(states, n, state, ids):
    if n == 1:
        return next(ids)
    i, left, right = states[n][state]
    return (ordinary_shape(states, i, left, ids),
            ordinary_shape(states, n - i, right, ids))


@cache
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((left, right) for i in range(1, n // 2 + 1)
                 for j, left in enumerate(shapes(i))
                 for k, right in enumerate(shapes(n - i))
                 if i != n - i or j <= k)


def label(shape, ids):
    if shape is None:
        return next(ids)
    return tuple(label(child, ids) for child in shape)


def conditional_minima(cut):
    # Count the cheapest support for each signed conditional cost difference.
    # A unit edge exposes a difference clipped to [-1, 1].
    states = {}
    for node in cut.postorder:
        if node in cut.bits:
            states[node] = {-1: 0, 1: 1}
            continue
        children = cut.children[node]
        result = {}
        for (d, a), (e, b) in product(*(states[child].items() for child in children)):
            difference = max(-1, min(1, d + e))
            result[difference] = min(result.get(difference, a + b), a + b)
        states[node] = result
    root = states[cut.root]
    return root[1], min(root.get(0, root[1]), root[1])


def validate(packet, n, require_cherries=False):
    tree = packet["tree"]
    cut = Cut(*graph([tree]))
    assert cut.terminals == set(range(n))

    def check_cherries(node):
        if isinstance(node[0], int):
            assert isinstance(node[1], int)
        else:
            assert not isinstance(node[1], int)
            for child in node:
                check_cherries(child)

    if require_cherries:
        check_cherries(tree)
    a, b = conditional_minima(cut)
    assert a == packet["maximum"]
    for key, expected, strict in (("support", a, True), ("inclusive_support", b, False)):
        support = packet[key]
        assert len(support) == expected
        zero, one = cut.costs(cut.mask(support))[cut.root]
        assert (zero, one) == packet["root_costs" if strict else "inclusive_root_costs"]
        assert one < zero if strict else one <= zero
    cut.verify(packet["support"], packet["minimum_disagreement"])


def measured(function):
    wall, cpu = perf_counter(), process_time()
    result = function()
    return result, {"wall_seconds": perf_counter() - wall, "cpu_seconds": process_time() - cpu}


def score():
    guesses = json.loads((ROOT / "research/guesses.json").read_text())
    bounds = guesses["ranges"]
    limit = bounds["extremal_witnesses"]

    (pareto, counts), pareto_time = measured(lambda: ordinary(limit))
    (full, full_counts), full_time = measured(lambda: ordinary(limit, prune=False))
    source, source_time = measured(lambda: attainable(limit))
    for n in source:
        assert source[n].keys() == full[n].keys()
        assert max(pareto[n])[0] == max(source[n])[0]

    weighted, weighted_counts = ordinary(bounds["weighted_controls"], (2, 1), False)
    dominated = 0
    for n in range(2, bounds["domination"] + 1):
        for state in source[n]:
            assert any(dominates(other, state) for other in weighted[n // 2])
            dominated += 1

    threshold = Thresholds()
    lifted, inverse_time = measured(lambda: [threshold.shape(n) for n in range(1, limit + 1)])
    packets, trace_time = measured(lambda: [certificate(*lift) for lift in lifted])
    ordinary_packets, ordinary_lift_time = measured(lambda: [
        certificate(ordinary_shape(pareto, n, max(pareto[n]), iter(range(n))),
                    max(pareto[n])[0]) for n in range(1, limit + 1)
    ])
    for n, (packet, ordinary_packet) in enumerate(zip(packets, ordinary_packets), 1):
        assert packet["maximum"] == ordinary_packet["maximum"]
        validate(packet, n, require_cherries=n % 2 == 0)
        validate(ordinary_packet, n)
    for n, expected in guesses["maxima"].items():
        assert packets[int(n) - 1]["maximum"] == expected

    first_weighted = {}
    for n, states in weighted.items():
        for a, b in states:
            for p in range(1, min(a, threshold.limit) + 1):
                for q in range(1, min(p, b) + 1):
                    first_weighted.setdefault((p, q), n)
    for state, (size, _) in threshold.rows.items():
        assert first_weighted.get(state) == (size if size <= max(weighted) else None)

    assignments = 0
    shape_total = 0
    for n in range(1, bounds["all_labelings"] + 1):
        found = Counter()
        for shape in shapes(n):
            shape_total += 1
            cut = Cut(*graph([label(shape, iter(range(n)))]))
            strict = inclusive = n
            for mask in range(1 << n):
                assignments += 1
                zero, one = cut.costs(mask)[cut.root]
                if one <= zero:
                    inclusive = min(inclusive, mask.bit_count())
                if one < zero:
                    strict = min(strict, mask.bit_count())
            assert (strict, inclusive) == conditional_minima(cut)
            found[strict, inclusive] += 1
        assert found == source[n]

    odd = tuple(tuple(s) for s in guesses["weighted_odd_failure"].values())
    assert tuple(max(weighted[n]) for n in (2, 3)) == odd
    six = pair(odd[1], odd[1])
    reweighted = pair(pair(odd[0], odd[0]), odd[0])
    assert (six, reweighted) == tuple(tuple(s) for s in guesses["weighted_even_failure"].values())
    assert six in weighted[6] and not dominates(reweighted, six)

    bad = dict(packets[1])
    bad["support"] = []
    try:
        validate(bad, 2)
    except AssertionError:
        negative_rejections = 1
    else:
        raise AssertionError("altered certificate accepted")

    witnessed = dict(maxima=[packet["maximum"] for packet in packets],
                     witnesses={str(n): packets[n - 1] for n in range(1, limit + 1)},
                     weighted_failures=guesses["weighted_odd_failure"] | guesses["weighted_even_failure"])
    accounting = dict(
        inverse=dict(rows=len(threshold.rows), allocations=threshold.allocations, **inverse_time),
        inverse_original_trace=trace_time, pareto=dict(**counts, **pareto_time),
        pareto_original_lift=ordinary_lift_time, ordinary_full=dict(**full_counts, **full_time),
        supplied_multiplicity_dp=source_time, weighted_control=weighted_counts,
        checks=dict(assignments=assignments, shapes=shape_total, ordinary_pairs_dominated=dominated,
                    threshold_comparisons=len(threshold.rows), original_lifts=2 * limit,
                    negative_certificate_rejections=negative_rejections))
    return witnessed, accounting


if __name__ == "__main__":
    witnessed, accounting = score()
    if len(sys.argv) > 1:
        output = Path(sys.argv[1])
        output.mkdir(parents=True, exist_ok=True)
        for name, result in (("witnesses", witnessed), ("measurements", accounting)):
            (output / (name + ".json")).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(accounting, indent=2))
