"""Compare the affine-line derivation with literal ordered-output enumeration."""

from array import array
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify_relay import Field

# The two evaluators use different irreducible polynomials where available.
CASES = (
    (2, (0, 1), (0, 1)),
    (3, (0, 1), (0, 1)),
    (2, (1, 1, 1), (1, 1, 1)),
    (5, (0, 1), (0, 1)),
    (7, (0, 1), (0, 1)),
    (2, (1, 1, 0, 1), (1, 0, 1, 1)),
    (3, (1, 0, 1), (2, 1, 1)),
    (11, (0, 1), (0, 1)),
    (2, (1, 1, 0, 0, 1), (1, 0, 0, 1, 1)),
    (5, (2, 0, 1), (1, 1, 1)),
    (3, (1, 2, 0, 1), (2, 2, 0, 1)),
    (2, (1, 0, 1, 0, 0, 1), (1, 0, 0, 1, 0, 1)),
)


def power(mul, x, k):
    result = 1
    for _ in range(k):
        result = mul(result, x)
    return result


def lines_and_decoder(p, polynomial):
    field = Field(p, polynomial)
    elements = tuple(field.elements)
    q = field.size
    add, sub, mul, div = field.add, field.sub, field.mul, field.div
    frobenius = [power(mul, x, p) for x in elements]
    difference = [sub(frobenius[x], x) for x in elements]
    shift = min(set(elements) - set(difference))
    slopes = [add(value, shift) for value in difference]
    assert all(slopes)

    pairs = {}
    for x in elements:
        for z in elements:
            ratio = div(slopes[z], slopes[x])
            intercept = sub(z, mul(ratio, x))
            pairs.setdefault((ratio, intercept), []).append((x, z))
    expected = {(m, e): 1 for m in elements[p:] for e in elements}
    expected.update({(1, e): q for e in elements[:p]})
    assert {line: len(preimages) for line, preimages in pairs.items()} == expected

    decoded = 0
    for (m, e), preimages in pairs.items():
        if m < p:
            continue
        rhs = sub(mul(sub(m, 1), shift), difference[e])
        powered = div(rhs, difference[m])
        x = frobenius.index(powered)
        z = add(mul(m, x), e)
        assert preimages == [(x, z)]
        for y in elements:
            symbol = add(mul(slopes[x], y), x)
            assert div(sub(symbol, x), slopes[x]) == y
            assert add(mul(m, symbol), e) == add(mul(slopes[z], y), z)
            decoded += 1
    return {"shift": shift, "lines": len(pairs), "decoded_column_examples": decoded,
            "singleton_nonconstant": q * (q - p) * (q * q - q)}


def literal(p, polynomial):
    degree = len(polynomial) - 1
    q = p**degree
    place = [p**i for i in range(degree)]

    def add(a, b):
        return sum(((a // base + b // base) % p) * base for base in place)

    def neg(a):
        return sum((-(a // base) % p) * base for base in place)

    def mul(a, b):
        result = 0
        for _ in place:
            for _ in range(b % p):
                result = add(result, a)
            b //= p
            leading = a // place[-1]
            a = add((a * p) % q, sum((-leading * coef % p) * base
                                    for coef, base in zip(polynomial[:-1], place, strict=True)))
        return result

    inverses = [0] + [next(y for y in range(1, q) if mul(x, y) == 1) for x in range(1, q)]
    difference = [add(power(mul, x, p), neg(x)) for x in range(q)]
    shift = min(set(range(q)) - set(difference))
    slopes = [add(value, shift) for value in difference]
    tables = {
        "trace_shift": [[add(mul(slopes[x], y), x) for y in range(q)] for x in range(q)],
        "reciprocal": [[add(mul(x, y), inverses[x]) for y in range(q)] for x in range(q)],
        "quadratic": [[add(mul(d, d), add(x, y)) for y in range(q)
                       for d in [add(x, neg(y))]] for x in range(q)],
    }
    results = {}
    for name, table in tables.items():
        fibers = array("I", [0]) * q**4
        for top in table:
            for bottom in table:
                left = [a * q**3 + c * q for a, c in zip(top, bottom, strict=True)]
                right = [b * q**2 + d for b, d in zip(top, bottom, strict=True)]
                for prefix in left:
                    for suffix in right:
                        fibers[prefix + suffix] += 1
        hist = Counter(fibers)
        assert sum(n * count for n, count in hist.items()) == q**4
        singleton_nonconstant = sum(
            fibers[i] == 1 and (i // q**3 != i // q**2 % q or i // q % q != i % q)
            for i in range(q**4)
        )
        results[name] = {"image": q**4 - hist.pop(0, 0), "histogram": dict(sorted(hist.items())),
                         "singleton_nonconstant": singleton_nonconstant}
    return {"shift": shift, "tables": results}


def main():
    results = {}
    for p, algebra, oracle in CASES:
        q = p**(len(algebra) - 1)
        proof = lines_and_decoder(p, algebra)
        exact = literal(p, oracle)
        proposed = exact["tables"]["trace_shift"]
        expected = q**2 + (q * (q - p) + p) * (q**2 - q)
        assert proposed["image"] == expected
        assert proposed["singleton_nonconstant"] == proof["singleton_nonconstant"]
        assert max(proposed["histogram"]) <= p * p * q
        assert sum(n for size, n in proposed["histogram"].items() if size > 1) <= q**2 + p * (q**2 - q)
        results[q] = {"characteristic": p, "line_modulus": algebra, "literal_modulus": oracle,
                      "line_check": proof, "literal_check": exact, "deficit": q**4 - expected}
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
