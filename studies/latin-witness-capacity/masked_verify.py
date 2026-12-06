#!/opt/homebrew/bin/python3.13
"""Independent upper and lower certificate checker."""

import json
import sys


def require(condition):
    if not condition:
        raise ValueError("certificate or instance failed verification")


def vector(value, length, limit):
    return (isinstance(value, list) and len(value) == length
            and all(type(x) is int and 0 <= x < limit for x in value))


def abelian_bound(table, live, proof):
    n = len(table)
    pivot, generators = proof["pivot"], proof["generators"]
    require(vector(pivot, 2, n) and isinstance(generators, list))
    row, col = pivot
    origin = table[row][col]
    rows = {origin: tuple(range(n))}
    previous = []
    for entry in generators:
        require(isinstance(entry, list) and len(entry) == 2)
        permutation, period = entry
        require(vector(permutation, n, n) and len(set(permutation)) == n)
        require(type(period) is int and 2 <= period <= n // len(rows))
        for other in previous:
            require(all(permutation[other[i]] == other[permutation[i]] for i in range(n)))
        old_rows = tuple(rows.values())
        layer = old_rows
        new_rows = {}
        for _ in range(1, period):
            layer = tuple(tuple(permutation[i] for i in record) for record in layer)
            for record in layer:
                label = record[origin]
                require(label not in rows and label not in new_rows)
                new_rows[label] = record
        generator_power = layer[0]
        # The first old row is always the identity permutation.
        relation = tuple(permutation[i] for i in generator_power)
        require(rows.get(relation[origin]) == relation)
        rows.update(new_rows)
        previous.append(permutation)
    require(len(rows) == n)
    for r, c, s in live:
        require(rows[table[r][col]][table[row][c]] == s)


def excludes_cross(table, live):
    n = len(table)
    # Enumerate by the two repeated colors. A pair of inverse matchings
    # determines the four cells through the two shared outer labels.
    for axes in ((0, 1, 2), (2, 0, 1), (1, 2, 0)):
        row_to_col = [[-1] * n for _ in range(n)]
        col_to_row = [[-1] * n for _ in range(n)]
        corner = [[-1] * n for _ in range(n)]
        for point in live:
            a, b, color = (point[k] for k in axes)
            row_to_col[color][a] = b
            col_to_row[color][b] = a
            corner[a][b] = color
        for high in range(n):
            for low in range(high):
                row_choices = [(d, c, C) for d, (c, C) in
                               enumerate(zip(row_to_col[high], row_to_col[low]))
                               if c >= 0 and C >= 0]
                for r, R in zip(col_to_row[high], col_to_row[low]):
                    if r < 0 or R < 0:
                        continue
                    for d, c, C in row_choices:
                        if d == r or d == R:
                            continue
                        u, v = corner[r][C], corner[R][c]
                        if u >= 0 and v >= 0 and u != v:
                            return False
    return True


def verify(payload):
    instance, result = payload["instance"], payload["result"]
    table, holes = instance["table"], instance["holes"]
    require(isinstance(table, list) and len(table) >= 6)
    n = len(table)
    require(all(vector(row, n, n) and len(set(row)) == n for row in table))
    require(all(len(set(column)) == n for column in zip(*table)))
    require(isinstance(holes, list) and len(holes) <= n)
    require(all(vector(hole, 2, n) for hole in holes))
    erased = set(map(tuple, holes))
    require(len(erased) == len(holes))
    live = {(r, c, s) for r, row in enumerate(table) for c, s in enumerate(row)
            if (r, c) not in erased}
    capacity, queries, witnesses = result["capacity"], result["queries"], result["witnesses"]
    require(type(capacity) is int and capacity in (7, 8))
    require(isinstance(queries, list) and isinstance(witnesses, list))
    require(len(queries) == len(witnesses) == capacity)
    for index, (q, point) in enumerate(zip(queries, witnesses)):
        require(vector(q, 3, n + 1) and vector(point, 3, n) and tuple(point) in live)
        require(all(q[axis] != point[axis] for axis in range(3)))
        require(all(any(prior[axis] == point[axis] for axis in range(3))
                    for prior in queries[:index]))
    proof = result["upper_certificate"]
    kind, data = proof["kind"], proof["data"]
    if kind == "rank8":
        require(capacity == 8 and data is None)
    elif kind == "abelian_completion":
        require(capacity == 7)
        abelian_bound(table, live, data)
    elif kind == "cross_exhaustion":
        require(capacity == 7 and data is None and excludes_cross(table, live))
    else:
        raise ValueError("unknown upper certificate")


if __name__ == "__main__":
    try:
        verify(json.load(sys.stdin))
    except (ValueError, TypeError, KeyError, AttributeError, IndexError) as error:
        sys.exit(str(error))
