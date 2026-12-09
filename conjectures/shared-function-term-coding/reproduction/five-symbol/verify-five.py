"""Verify concrete tables with the original ordered relay map."""

from collections import Counter
from itertools import product
from math import comb
from pathlib import Path


for line in Path(__file__).with_name("five-witness.txt").read_text().splitlines():
    name, claimed, *fields = line.split()
    rows, counts = fields[:5], fields[5:]
    assert len(rows) == 5 and all(len(row) == 5 and set(row) <= set("01234") for row in rows)
    fibers = Counter(
        (rows[x][y], rows[x][w], rows[z][y], rows[z][w])
        for x, z, y, w in product(range(5), repeat=4)
    )
    assert len(fibers) == int(claimed), (name, len(fibers), claimed)
    assert sum(fibers.values()) == 625
    if name == "invertible-affine":
        assert counts == [str(comb(19, 4))]
        for row in rows:
            slope = (int(row[1]) - int(row[0])) % 5
            assert slope and all(int(row[y]) == (int(row[0]) + slope * y) % 5 for y in range(5))
    elif name == "permutation-rows":
        assert counts == [str(comb(119, 4))]
        assert all(set(row) == set("01234") for row in rows)
    else:
        assert not counts
    print(name, len(fibers), sum(size == 1 for size in fibers.values()), max(fibers.values()))
