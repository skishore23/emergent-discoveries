"""Direct checks of leaf labelings and exact ordinary shape envelopes."""

import argparse
import json
from itertools import product
from math import inf
from pathlib import Path


def forcing_minima(tree):
    """Minimize the ones count independently over the three root state sets."""
    if type(tree) is int:
        return {1: 0, 2: 1}
    left, right = (forcing_minima(child) for child in tree)
    result = {}
    for (first, x), (second, y) in product(left.items(), right.items()):
        state_set = (first & second) or (first | second)
        result[state_set] = min(result.get(state_set, inf), x + y)
    return result


def conditional_costs(tree, selected):
    if type(tree) is int:
        return (inf, 0) if tree in selected else (0, inf)
    children = [conditional_costs(child, selected) for child in tree]
    return (
        sum(min(zero, one + 1) for zero, one in children),
        sum(min(zero + 1, one) for zero, one in children),
    )


def all_leaves(tree):
    if type(tree) is int:
        return [tree]
    left, right = tree
    return all_leaves(left) + all_leaves(right)


def verify_witness(tree, strict, inclusive):
    leaves = all_leaves(tree)
    assert len(leaves) == len(set(leaves))
    assert len(strict) == len(set(strict)) and len(inclusive) == len(set(inclusive))
    strict = set(strict)
    inclusive = set(inclusive)
    assert strict <= set(leaves) and inclusive <= set(leaves)
    zero, one = conditional_costs(tree, strict)
    assert one < zero
    zero, one = conditional_costs(tree, inclusive)
    assert one <= zero
    minima = forcing_minima(tree)
    assert len(strict) == minima[2]
    assert len(inclusive) == min(minima[2], minima.get(3, inf))
    return len(leaves), len(strict), len(inclusive)


def frontier_through(limit):
    """Drop only componentwise dominated actual pairs at each fixed leaf count."""
    rows = {1: [(1, 1)]}
    for n in range(2, limit + 1):
        possibilities = set()
        for size in range(1, n // 2 + 1):
            for (a, b), (x, y) in product(rows[size], rows[n - size]):
                possibilities.add((min(a + y, x + b), min(a, x, b + y)))

        frontier = []
        maximum_inclusive = 0
        for strict, inclusive in sorted(possibilities, reverse=True):
            if inclusive > maximum_inclusive:
                frontier.append((strict, inclusive))
                maximum_inclusive = inclusive

        rows[n] = frontier
    return rows


def all_leaves_in_cherries(tree):
    if type(tree) is int:
        return False
    left, right = tree
    return (type(left) is int and type(right) is int) or (
        all_leaves_in_cherries(left) and all_leaves_in_cherries(right)
    )


def check_packets(filename):
    data = json.loads(filename.read_text())
    packets = data["witnesses"]
    limit = len(packets)
    reference = frontier_through(limit + 1)
    assert set(packets) == {str(n) for n in range(1, limit + 1)}
    maxima = []
    for n in range(1, limit + 1):
        packet = packets[str(n)]
        tree = packet["tree"]
        strict, inclusive = packet["support"], packet["inclusive_support"]
        original_count, a, _ = verify_witness(tree, strict, inclusive)
        assert original_count == n and set(all_leaves(tree)) == set(range(n))
        assert a == packet["maximum"] == max(pair[0] for pair in reference[n])
        for key, support in (("root_costs", strict), ("inclusive_root_costs", inclusive)):
            zero, one = conditional_costs(tree, set(support))
            recorded_zero, recorded_one = packet[key]
            if n == 1:
                assert zero == inf and recorded_zero > 0 and one == recorded_one == 0
            else:
                assert (recorded_zero, recorded_one) == (zero, one)
        assert n % 2 or all_leaves_in_cherries(tree)
        maxima.append(a)
    assert maxima == data["maxima"]
    odd_equalities = sum(reference[n] == reference[n - 1] for n in range(3, limit + 2, 2))
    assert odd_equalities == limit // 2
    return {
        "witnesses_verified": limit,
        "ordinary_pareto_rows": len(reference),
        "odd_even_pair_frontiers_equal": odd_equalities,
        "n_11_maximum": maxima[10],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    arguments = parser.parse_args()
    print(json.dumps(check_packets(arguments.witnesses), indent=2))
