"""Enumerate all shapes and simultaneously evaluate all leaf assignments."""

import json
from itertools import product


def shape_codes(limit):
    shapes = {1: {"L"}}
    for n in range(2, limit + 1):
        shapes[n] = {
            "N" + min(left, right) + max(left, right)
            for left_size in range(1, n)
            for left, right in product(shapes[left_size], shapes[n - left_size])
        }
    return shapes


def exact_supports(code, leaf_bits, universe):
    symbols = iter(code)
    leaves = iter(leaf_bits)

    def visit():
        if next(symbols) == "L":
            ones = next(leaves)
            return universe ^ ones, ones
        l0, l1 = visit()
        r0, r1 = visit()
        zero = l0 & r0
        one = l1 & r1
        ties_from_disagreement = universe ^ (zero | one)
        return zero | ties_from_disagreement, one | ties_from_disagreement

    zero, one = visit()
    return one & ~zero, one


def evaluate(limit):
    rows = {}
    for n, shapes in shape_codes(limit).items():
        assignments = range(1 << n)
        universe = (1 << len(assignments)) - 1
        leaf_bits = [sum(1 << s for s in assignments if s & (1 << i)) for i in range(n)]
        by_weight = [sum(1 << s for s in assignments if s.bit_count() == k) for k in range(n + 1)]
        values = {}
        for shape in shapes:
            strict, inclusive = exact_supports(shape, leaf_bits, universe)
            values[shape] = (
                next(k for k, assignments in enumerate(by_weight) if strict & assignments),
                next(k for k, assignments in enumerate(by_weight) if inclusive & assignments),
            )
        maximum = max(a for a, _ in values.values())
        rows[n] = {
            "shapes": len(shapes),
            "max_strict": maximum,
            "strict_maximizers": sum(a == maximum for a, _ in values.values()),
            "max_inclusive": max(b for _, b in values.values()),
        }
    return rows


if __name__ == "__main__":
    result = evaluate(11)
    for n, expected in ((1, 1), (2, 2), (4, 3), (8, 5)):
        assert result[n]["strict_maximizers"] == 1
        assert result[n]["max_strict"] == expected
    assert result[11]["shapes"] == 207
    assert result[11]["max_strict"] == 5
    print(json.dumps(result, indent=2))
