"""Literal finite verification of the original relay and its reconstruction."""

import argparse
import json
from collections import Counter
from itertools import product
from pathlib import Path


class Field:
    def __init__(self, prime, modulus):
        # Monic polynomial, coefficients from constant term upward.
        self.prime = prime
        self.modulus = modulus
        self.degree = len(modulus) - 1
        self.size = prime**self.degree
        self.elements = range(self.size)
        self.digits = [
            tuple(i // prime**position % prime for position in range(self.degree))
            for i in self.elements
        ]
        self.addition = [
            [self.encode(a + b for a, b in zip(x, y, strict=True)) for y in self.digits]
            for x in self.digits
        ]
        self.multiplication = [[self.multiply(x, y) for y in self.digits] for x in self.digits]
        self.negatives = [row.index(0) for row in self.addition]
        self.inverses = [0] + [row.index(1) for row in self.multiplication[1:]]

    def encode(self, coefficients):
        return sum(coef % self.prime * self.prime**i for i, coef in enumerate(coefficients))

    def multiply(self, left, right):
        coefficients = [0] * (2 * self.degree - 1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                coefficients[i + j] += a * b
        for i in range(len(coefficients) - 1, self.degree - 1, -1):
            for j, coef in enumerate(self.modulus[:-1]):
                coefficients[i - self.degree + j] -= coefficients[i] * coef
        return self.encode(coefficients[: self.degree])

    def add(self, a, b):
        return self.addition[a][b]

    def sub(self, a, b):
        return self.add(a, self.negatives[b])

    def mul(self, a, b):
        return self.multiplication[a][b]

    def div(self, a, b):
        if b == 0:
            raise ZeroDivisionError
        return self.mul(a, self.inverses[b])

    def relay(self, x, y):
        return self.add(self.mul(x, y), self.inverses[x])


def output(table, xs, ys):
    return tuple(table[x][y] for x in xs for y in ys)


def input_tuples(order, rows, cols):
    for inputs in product(range(order), repeat=rows + cols):
        yield inputs[:rows], inputs[rows:]


def verify_finite_witness(path):
    results = []
    for line, expected in zip(path.read_text().splitlines(), (10, 51, 162), strict=True):
        n, claimed, visited, *flat = map(int, line.split())
        assert len(flat) == n * n and all(0 <= x < n for x in flat)
        assert n == len(results) + 2
        table = [flat[i : i + n] for i in range(0, n * n, n)]
        fibers = Counter(output(table, xs, ys) for xs, ys in input_tuples(n, 2, 2))
        assert len(fibers) == claimed == expected
        results.append(
            {
                "alphabet": n,
                "tables_scored": visited,
                "image": len(fibers),
                "fiber_histogram": dict(sorted(Counter(fibers.values()).items())),
                "table": table,
            }
        )
    return results


def recover(field, word, rows, cols):
    sub, mul, div = field.sub, field.mul, field.div
    a, b, c, d = word[0], word[1], word[cols], word[cols + 1]
    ratio = div(sub(d, c), sub(b, a))
    intercept = sub(c, mul(ratio, a))
    x = div(sub(field.inverses[ratio], ratio), intercept)
    ys = tuple(div(sub(value, field.inverses[x]), x) for value in word[:cols])
    xs = tuple(div(sub(word[i * cols + 1], word[i * cols]), sub(ys[1], ys[0])) for i in range(rows))
    return xs, ys


def verify_field(field, rows, cols):
    q = field.size
    table = [[field.relay(x, y) for y in field.elements] for x in field.elements]
    fibers = Counter(output(table, xs, ys) for xs, ys in input_tuples(q, rows, cols))
    good = 0
    for xs, ys in input_tuples(q, rows, cols):
        if xs[0] and xs[1] not in (0, xs[0], field.negatives[xs[0]]) and ys[0] != ys[1]:
            word = output(table, xs, ys)
            assert fibers[word] == 1 and recover(field, word, rows, cols) == (xs, ys)
            good += 1
    sign = 1 if field.prime == 2 else 2
    assert good == (q - 1) ** 2 * (q - 1 - sign) * q ** (rows + cols - 3)
    summary = {
        "q": q,
        "rows": rows,
        "columns": cols,
        "image": len(fibers),
        "singleton_outputs": sum(count == 1 for count in fibers.values()),
        "decoded_with_first_pair_guard": good,
    }
    exceptional_directions = ((1 + sign) ** rows - 1) // sign
    lines = q**rows - 1 - (q - 2) * exceptional_directions
    assert len(fibers) == q**rows + lines * (q**cols - q)
    if q > 2:
        nonconstant_fibers = {
            word: count
            for word, count in fibers.items()
            if any(len(set(word[i : i + cols])) > 1 for i in range(0, len(word), cols))
        }
        assert Counter(nonconstant_fibers.values()) == Counter(
            {
                1: (q**rows - 1 - (q - 1) * exceptional_directions) * (q**cols - q),
                q - 1: exceptional_directions * (q**cols - q),
            }
        )
    if (rows, cols) == (2, 2):
        quadratic = [
            [
                field.add(field.mul(field.sub(x, y), field.sub(x, y)), field.add(x, y))
                for y in field.elements
            ]
            for x in field.elements
        ]
        counts = Counter(output(quadratic, xs, ys) for xs, ys in input_tuples(q, 2, 2))
        if field.degree == 1 and field.prime > 2:
            assert len(counts) == (q**4 + q**3 - q**2 + q) // 2
        summary.update(
            quadratic_image=len(counts),
            affine_shared=q**3,
            known_shared_upper=q**4 - 2 * q**3 + 3 * q * q - q,
            independent_operations=q**4,
        )
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness_logs", nargs="*", type=Path)
    args = parser.parse_args()
    fields = [Field(p, (0, 1)) for p in (2, 3, 5, 7, 11)]
    fields += [Field(2, (1, 1, 1)), Field(2, (1, 1, 0, 1)), Field(3, (1, 0, 1))]
    checks = []
    for field in sorted(fields, key=lambda item: item.size):
        checks.append(verify_field(field, 2, 2))
        if field.size in (3, 4, 5):
            checks.extend(verify_field(field, r, k) for r, k in ((2, 3), (3, 2)))
    print(
        json.dumps(
            {
                "finite_witnesses": [verify_finite_witness(p) for p in args.witness_logs],
                "field_checks": checks,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
