"""Independent arithmetic checks for original checksum systems and menus."""

from functools import reduce
from itertools import combinations
from operator import mul

from native_checksum import native_records


def satisfies(matrix, target, prime, record):
    return all(
        sum(coefficient * value for coefficient, value in zip(row, record, strict=True)) % prime
        == expected
        for row, expected in zip(matrix, target, strict=True)
    )


def finite_rank(rows, prime):
    pivots = {}
    for source in rows:
        row = list(source)
        for index in range(len(row)):
            residue = row[index] % prime
            if not residue:
                continue
            if index not in pivots:
                inverse = pow(residue, -1, prime)
                pivots[index] = [term * inverse % prime for term in row]
                break
            basis = pivots[index]
            row = [(term - residue * previous) % prime
                   for term, previous in zip(row, basis, strict=True)]
    return len(pivots)


def check_guard(matrix, target, prime):
    width = len(matrix[0])
    rank = len(matrix)
    cols = [tuple(row[index] for row in matrix) for index in range(width)]
    assert all(finite_rank(subset, prime) == rank for subset in combinations(cols, rank))
    assert all(finite_rank([*subset, target], prime) == rank
               for subset in combinations(cols, rank - 1))


def native_polynomial_rank(matrix, target, prime):
    records = native_records(matrix, target, prime)
    width = len(matrix[0])
    rows = (
        [reduce(mul, (value for j, value in enumerate(record) if mask >> j & 1), 1) % prime
         for mask in range(1 << width)]
        for record in records
    )
    return finite_rank(rows, prime), len(records)


def accepts(query, record, prime):
    return all(label in (None, prime) or label != value
               for label, value in zip(query, record, strict=True))


def check_menu(matrix, target, prime, queries, witnesses, capacity):
    width = len(matrix[0])
    assert type(capacity) is int and capacity == len(queries) == len(witnesses)
    for index, (query, record) in enumerate(zip(queries, witnesses, strict=True)):
        assert len(query) == len(record) == width
        assert all(label is None or type(label) is int and 0 <= label <= prime for label in query)
        assert all(type(value) is int and 0 <= value < prime for value in record)
        assert satisfies(matrix, target, prime, record)
        assert accepts(query, record, prime)
        assert all(not accepts(previous, record, prime) for previous in queries[:index])
