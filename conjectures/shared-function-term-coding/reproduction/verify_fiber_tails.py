"""Check fiber tails for the original shared four-term relay."""

import json
from collections import Counter
from math import isqrt

from verify_relay import Field, input_tuples, output


def fibers(n, table):
    return Counter(output(table, xs, ys) for xs, ys in input_tuples(n, 2, 2))


def histogram(counts):
    return dict(sorted(Counter(counts.values()).items()))


def compare(field, n=None):
    q = field.size
    n = q if n is None else n
    excess = q - n
    assert 0 <= excess <= n

    def compress(color):
        return color if color < n else color - n

    def table(operation):
        return [[compress(operation(x, y)) for y in range(n)] for x in range(n)]

    def quadratic(x, y):
        delta = field.sub(x, y)
        return field.add(field.mul(delta, delta), field.add(x, y))

    original = fibers(n, table(field.relay))
    changed = fibers(n, table(lambda x, y: field.relay(x, y) if x else y))
    published = fibers(n, table(quadratic))
    singleton = sum(size == 1 for size in changed.values())
    color_factor = 16 if excess else 1
    assert max(changed.values()) <= 9 * q * color_factor
    assert sum(size > 3 * color_factor for size in changed.values()) <= 7 * q**2
    assert singleton >= q**4 - (7 + 12 * excess) * q**3
    if not excess:
        assert max(original.values()) >= q**2
    return {
        "field_order": q,
        "alphabet_size": n,
        "modified": histogram(changed),
        "reciprocal": histogram(original),
        "quadratic": histogram(published),
    }


def next_prime(n):
    while any(n % i == 0 for i in range(2, isqrt(n) + 1)):
        n += 1
    return n


if __name__ == "__main__":
    prime_fields = [Field(p, (0, 1)) for p in (2, 3, 5, 7, 11)]
    extensions = [Field(2, (1, 1, 1)), Field(2, (1, 1, 0, 1)), Field(3, (1, 0, 1))]
    embedded = [compare(Field(next_prime(n), (0, 1)), n) for n in (4, 6, 8, 9, 10)]
    print(json.dumps([compare(k) for k in prime_fields + extensions] + embedded, indent=2))
