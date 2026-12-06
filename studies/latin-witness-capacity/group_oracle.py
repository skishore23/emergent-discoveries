"""Independent original-query oracle for small Cayley tables."""

from functools import cache
from itertools import permutations, product


def abelian(*orders):
    elements = list(product(*(range(n) for n in orders)))
    index = {element: i for i, element in enumerate(elements)}
    return [[index[tuple((a + b) % n for a, b, n in zip(x, y, orders, strict=True))]
             for y in elements] for x in elements]


def dihedral(order_half):
    elements = list(product(range(order_half), range(2)))
    index = {element: i for i, element in enumerate(elements)}
    return [[index[((a + (-1 if flip else 1)*b) % order_half, (flip+other) % 2)]
             for b, other in elements] for a, flip in elements]


def symmetric(degree):
    elements = list(permutations(range(degree)))
    index = {element: i for i, element in enumerate(elements)}
    return [[index[tuple(x[y[i]] for i in range(degree))] for y in elements] for x in elements]


def inspect_group(table):
    n = len(table)
    ids = set(range(n))
    assert n and all(len(row) == n and set(row) == ids for row in table)
    assert all(set(column) == ids for column in zip(*table, strict=True))
    assert sum(all(table[i][x] == table[x][i] == x for x in ids) for i in ids) == 1
    assert all(table[table[x][y]][z] == table[x][table[y][z]]
               for x, y, z in product(range(n), repeat=3))
    return all(table[x][y] == table[y][x] for x, y in product(range(n), repeat=2))


def check_chain(table, chain, optimum):
    n = len(table)
    assert len(chain) == optimum
    prior = []
    for query, record in chain:
        assert len(query) == len(record) == 3
        assert all(type(v) is int and 0 <= v <= n for v in query)
        assert all(type(v) is int and 0 <= v < n for v in record)
        x, y, z = record
        assert table[x][y] == z
        assert all(a != b for a, b in zip(query, record, strict=True))
        assert all(any(a == b for a, b in zip(other, record, strict=True)) for other in prior)
        prior.append(query)


def exact(table):
    n = len(table)
    records = [(x, y, table[x][y]) for x, y in product(range(n), repeat=2)]
    reject_sets = {}
    for query in product(range(n+1), repeat=3):
        rejected = sum(1 << i for i, record in enumerate(records)
                       if any(a == b for a, b in zip(query, record, strict=True)))
        reject_sets.setdefault(rejected, query)

    @cache
    def optimum(remaining):
        best = ()
        children = {remaining & rejected: query for rejected, query in reject_sets.items()
                    if remaining & ~rejected}
        for kept in sorted(children, key=int.bit_count, reverse=True):
            if 1 + kept.bit_count() <= len(best):
                break
            tail = optimum(kept)
            if len(tail) + 1 > len(best):
                removed = remaining ^ kept
                witness = (removed & -removed).bit_length() - 1
                best = ((children[kept], records[witness]), *tail)
            if len(best) == min(8, remaining.bit_count()):
                break
        return best

    return optimum((1 << len(records)) - 1)
