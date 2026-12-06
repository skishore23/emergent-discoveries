"""Generate unseen affine systems after the scientific freeze."""

import json
import sys
from itertools import product
from math import comb
from pathlib import Path
from random import Random

from checksum_oracle import check_guard, finite_rank, satisfies
from native_checksum import exact


SEED = 309206121


def vandermonde(prime, width, rank, rng):
    points = rng.sample(range(prime), width)
    scales = [rng.randrange(1, prime) for _ in points]
    rows = [[scale * pow(point, index, prime) % prime for point, scale in zip(points, scales)]
            for index in range(rank)]
    gauge = [[rng.randrange(1, prime) if i == j else rng.randrange(prime) if j > i else 0
              for j in range(rank)] for i in range(rank)]
    matrix = [
        [sum(gauge[i][j] * rows[j][c] for j in range(rank)) % prime for c in range(width)]
        for i in range(rank)
    ]
    target = [gauge[i][-1] for i in range(rank)]
    return matrix, target


def dense(prime, width, rank, rng):
    for _ in range(256):
        matrix = [[rng.randrange(prime) for _ in range(width)] for _ in range(rank)]
        target = [rng.randrange(prime) for _ in range(rank)]
        try:
            check_guard(matrix, target, prime)
        except AssertionError:
            continue
        return matrix, target
    raise AssertionError("frozen dense generator found no admissible development-equivalent system")


def parametrized_records(matrix, target, prime):
    rank, width = len(matrix), len(matrix[0])
    augmented = [list(row) + [y] for row, y in zip(matrix, target, strict=True)]
    for column in range(rank):
        for index in range(column, rank):
            if augmented[index][column] % prime:
                break
        else:
            raise AssertionError("guarded basis must have a nonzero pivot")
        augmented[column], augmented[index] = augmented[index], augmented[column]
        unit = pow(augmented[column][column], -1, prime)
        augmented[column] = [unit * value % prime for value in augmented[column]]
        for i, row in enumerate(augmented):
            if i == column:
                continue
            multiply = row[column] % prime
            augmented[i] = [(value - multiply * pivot_value) % prime
                            for value, pivot_value in zip(row, augmented[column], strict=True)]
    for tail in product(range(prime), repeat=width - rank):
        head = [
            (row[-1] - sum(a * x for a, x in zip(row[rank:-1], tail, strict=True))) % prime
            for row in augmented
        ]
        yield tuple(head) + tail


def finite_feature_rank(records, width, prime):
    rows = []
    for record in records:
        values = [1]
        for label in record:
            values += [value * label % prime for value in values]
        assert len(values) == 1 << width
        rows.append(values)
    return finite_rank(rows, prime)


def cases(rng):
    designs = (
        (3, 2, 1, "vander", "native"),
        (5, 3, 2, "dense", "native"),
        (7, 3, 2, "vander", "native"),
        (7, 4, 3, "dense", "native"),
        (7, 5, 4, "vander", "native"),
        (7, 4, 2, "dense", "rank"),
        (7, 5, 3, "vander", "rank"),
        (11, 6, 4, "dense", "rank"),
        (11, 7, 5, "vander", "rank"),
        (13, 7, 4, "vander", "rank"),
        (101, 8, 5, "vander", "symbolic"),
        (1009, 9, 7, "vander", "symbolic"),
        (1009, 9, 3, "vander", "symbolic"),
    )
    for case, (prime, width, rank, family, control) in enumerate(designs):
        generator = vandermonde if family == "vander" else dense
        matrix, target = generator(prime, width, rank, rng)
        check_guard(matrix, target, prime)
        value = sum(comb(width, s) for s in range(rank, width + 1))
        detail = {"original_table_size": prime ** (width - rank)}
        if control in ("native", "rank"):
            records = list(parametrized_records(matrix, target, prime))
            assert len(records) == len(set(records)) == detail["original_table_size"]
            assert all(satisfies(matrix, target, prime, record) for record in records)
            actual_rank = finite_feature_rank(records, width, prime)
            assert actual_rank == value
            detail["computed_full_monomial_rank"] = actual_rank
            if control == "native":
                capacity, masks, visits, _ = exact(records, prime)
                assert capacity == value
                detail.update({"direct_capacity": capacity, "query_masks": masks, "states": visits})
        elif control != "symbolic":
            raise ValueError(control)
        yield {"id": f"{family}-{control}-{case}", "H": matrix, "b": target, "p": prime,
               "capacity": value, "control": control, "independent": detail}


def guards():
    yield {"id": "non-prime", "H": [[1, 1, 1]], "b": [1], "p": 9}
    yield {"id": "poor-field-size", "H": [[1, 1, 1]], "b": [1], "p": 3}
    yield {"id": "dependent-columns", "H": [[1, 0, 1], [0, 1, 0]], "b": [1, 1], "p": 5}
    yield {"id": "low-support-target", "H": [[1, 0, 1], [0, 1, 1]], "b": [1, 1], "p": 7}
    yield {"id": "wider-target", "H": [[1, 1, 1]], "b": [1, 2], "p": 5}
    yield {"id": "outside-field-range", "H": [[1, 1, 5]], "b": [1], "p": 5}


def main():
    rng = Random(SEED)
    with Path(sys.argv[1]).open("x") as target:
        json.dump({"seed": SEED, "cases": list(cases(rng)), "guards": list(guards())},
                  target, indent=2)
        target.write("\n")


if __name__ == "__main__":
    main()
