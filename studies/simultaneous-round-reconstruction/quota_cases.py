"""Provide new three-part quota systems after the coordinator freeze."""

import json
import sys
from itertools import product
from pathlib import Path
from random import Random

from quota_reference import marginal_counts


SEED = 310206131


def prism():
    """Three perfect matchings of a triangular prism give a larger odd core."""
    layers = (
        ((0, 1), (3, 4), (2, 5)),
        ((1, 2), (4, 5), (0, 3)),
        ((2, 0), (5, 3), (1, 4)),
    )
    return [tuple(next(i for i, pair in enumerate(layer) if edge in pair)
                  for layer in layers) for edge in range(6)]


def cases(rng):
    source = prism()
    yield {"id": "prism-odd-core", "triples": source, "quota": [[1, 1, 1] for _ in range(3)]}
    source = [*source, (3, 3, 3), (3, 3, 3)]
    yield {"id": "prism-with-repeated-edge", "triples": source,
           "quota": [[1, 1, 1, 2] for _ in range(3)]}
    source = [(0, 0, 0), (0, 0, 0), (0, 1, 2), (1, 0, 2), (1, 1, 1), (1, 1, 2)]
    yield {"id": "multiplicities-and-zero-quota", "triples": source,
           "quota": [[2, 3], [2, 3], [2, 0, 3]]}
    yield {"id": "unequal-totals", "triples": source,
           "quota": [[2, 3], [2, 4], [2, 0, 3]]}
    yield {"id": "zero-margins", "triples": source,
           "quota": [[0, 0], [0, 0], [0, 0, 0]]}
    yield {"id": "single-arc-weighted", "triples": [(0, 0, 0)],
           "quota": [[9], [9], [9]]}
    for i, extent in enumerate(((2, 3, 2), (3, 2, 2), (3, 3, 3),
                                (3, 3, 2), (4, 4, 4), (4, 4, 4))):
        triples = []
        largest = max(extent)
        axis = [rng.sample(range(size), size) for size in extent]
        for k in range(largest):
            triples.append(tuple(values[k % len(values)] for values in axis))
        cloud = list(product(*(range(size) for size in extent)))
        triples.extend(rng.sample(cloud, k=min(len(cloud), 3 + i)))
        rng.shuffle(triples)
        values = [rng.randrange(0, 4) for _ in triples]
        quota = marginal_counts([[0] * size for size in extent], triples, values)
        yield {"id": f"random-feasible-{i}", "triples": triples, "quota": quota}
        for j in range(3):
            if quota[j][0] and len(quota[j]) > 1:
                quota[j][0] -= 1
                quota[j][1] += 1
        yield {"id": f"random-shifted-{i}", "triples": triples, "quota": quota}


def main():
    rng = Random(SEED)
    with Path(sys.argv[1]).open("x") as stream:
        material = []
        for case in cases(rng):
            material.append(json.loads(json.dumps(case)))
        json.dump({"seed": SEED, "cases": material}, stream, indent=2)
        stream.write("\n")


if __name__ == "__main__":
    main()
