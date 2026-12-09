"""Literal ordered-grid images and independent canonical affine-line counts."""

from itertools import product
import json

from verify import CASES, Field, power


def histogram_counts(field, rows, cols, table, slopes, offsets):
    q = field.size
    lines = set()
    for xs in product(field.elements, repeat=rows):
        direction = [slopes[x] for x in xs]
        basepoint = [offsets[x] for x in xs]
        pivot = next((i for i in range(rows) if direction[i]), None)
        if pivot is None:
            continue
        normalized = tuple(field.div(value, direction[pivot]) for value in direction)
        offset = tuple(field.sub(b, field.mul(a, basepoint[pivot]))
                       for a, b in zip(normalized, basepoint, strict=True))
        lines.add((normalized, offset))

    literal = {
        tuple(table[x][y] for x in xs for y in ys)
        for xs in product(field.elements, repeat=rows)
        for ys in product(field.elements, repeat=cols)
    }
    assert len(literal) == q**rows + len(lines) * (q**cols - q)
    return {"literal_image": len(literal), "distinct_lines": len(lines)}


def main():
    report = []
    for p, polynomial, _ in CASES:
        q = p**(len(polynomial) - 1)
        if q not in (4, 8, 9):
            continue
        field = Field(p, polynomial)
        items = field.elements
        difference = [field.sub(power(field.mul, x, p), x) for x in items]
        shift = min(set(items) - set(difference))
        slopes = [field.add(value, shift) for value in difference]
        trace = [[field.add(field.mul(slopes[x], y), x) for y in items] for x in items]
        reciprocal = [[field.relay(x, y) for y in items] for x in items]
        for rows, cols in ((2, 3), (3, 2), (3, 3)):
            candidate = histogram_counts(field, rows, cols, trace, slopes, items)
            ordinary = histogram_counts(field, rows, cols, reciprocal, items, field.inverses)
            assert candidate["distinct_lines"] == q**rows - (q - 1) * p**(rows - 1)
            report.append({"alphabet": q, "rows": rows, "columns": cols,
                           "trace_shift": candidate, "reciprocal": ordinary})
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
