"""Affine checksum menu constructor. Input JSON has p, H and b."""
import json
import math
import sys
from itertools import combinations


def solve_square(p, columns, target):
    size = len(target)
    rows = [[column[i] for column in columns] + [target[i]] for i in range(size)]
    for j in range(size):
        pivot = next((i for i in range(j, size) if rows[i][j] % p), None)
        if pivot is None:
            raise ValueError("dependent columns")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        inverse = pow(rows[j][j], -1, p)
        rows[j] = [x * inverse % p for x in rows[j]]
        for i in range(size):
            if i != j:
                scale = rows[i][j]
                rows[i] = [(x - scale * y) % p for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def guarded_columns(p, H, b):
    r = len(H)
    d = len(H[0]) if r else 0
    if type(p) is not int or not 1 <= r < d < p:
        raise ValueError("require 1 <= r < d < p")
    if any(p % q == 0 for q in range(2, math.isqrt(p) + 1)):
        raise ValueError("p must be prime")
    if len(b) != r or any(len(row) != d for row in H):
        raise ValueError("inconsistent matrix or target shape")
    if any(type(x) is not int or not 0 <= x < p for row in [*H, b] for x in row):
        raise ValueError("field entries must use canonical integer labels")
    columns = list(zip(*H))
    for basis in combinations(columns, r):
        if 0 in solve_square(p, basis, b):
            raise ValueError("target belongs to a span of r-1 columns")
    return columns


def construct(p, H, b):
    columns = guarded_columns(p, H, b)
    r, d = len(H), len(columns)
    menu = []
    for size in range(d, r - 1, -1):
        for support in combinations(range(d), size):
            basis, free = support[:r], support[r:]
            selected = [columns[i] for i in basis]
            values = solve_square(p, selected, b)
            record = [0] * d
            for i in free:
                direction = solve_square(p, selected, columns[i])
                forbidden = {0}
                forbidden.update(x * pow(v, -1, p) % p
                                 for x, v in zip(values, direction) if v)
                t = next(t for t in range(1, r + 2) if t not in forbidden)
                record[i] = t
                values = [(x - t * v) % p for x, v in zip(values, direction)]
            for i, x in zip(basis, values):
                record[i] = x
            query = [None] * d
            for i in support:
                query[i] = 0
            menu.append({"query": query, "record": record})
    return {"capacity": len(menu), "menu": menu}


if __name__ == "__main__":
    print(json.dumps(construct(**json.load(sys.stdin))))
