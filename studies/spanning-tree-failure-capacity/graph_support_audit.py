"""Independent arithmetic support test for graph-failure representatives."""

from fractions import Fraction
from functools import reduce
from itertools import combinations
from operator import mul

from graph_rank_reference import connected, trees


def finite_rank(rows, prime):
    basis = {}
    for values in rows:
        row = list(values)
        for index in range(len(row)):
            value = row[index] % prime
            if not value:
                continue
            if index in basis:
                earlier = basis[index]
                row = [(a - value * b) % prime for a, b in zip(row, earlier, strict=True)]
            else:
                transform = pow(value, -1, prime)
                basis[index] = [(coordinate * transform) % prime for coordinate in row]
                break
    return len(basis)


def point(facet, size, prime):
    """Lagrange evaluation at zero in distinct nonzero interpolation nodes."""
    coordinates = [0] * size
    for index in facet:
        t = index + 1
        value = 1
        for other in facet:
            if other == index:
                continue
            u = other + 1
            value = value * (-u) * pow((t - u) % prime, -1, prime) % prime
        assert value
        coordinates[index] = value
    return coordinates


def support_rank(vertices, endpoints, budget, prime=65537):
    size = len(endpoints)
    whole = set(range(size))
    original = trees(vertices, endpoints)
    fail_sets = [tuple(failed) for count in range(min(budget, size - vertices + 1) + 1)
                 for failed in combinations(range(size), count)
                 if connected(vertices, endpoints, whole - set(failed))]
    rank = finite_rank(
        (
            [reduce(mul, (values[edge] for edge in f), 1) % prime for f in fail_sets]
            for values in (point(whole - set(tree), size, prime) for tree in original)
        ),
        prime,
    )
    return rank, len(original), len(fail_sets)


def weighted_oracle(candidates, failures, retained=None):
    if retained is None:
        retained = range(len(candidates))
    order = sorted(retained, key=lambda i: (Fraction(candidates[i]["weight"]), i))
    tree_sets = [set(candidate["tree"]) for candidate in candidates]
    return [next((i for i in order if tree_sets[i].isdisjoint(failed)), None)
            for failed in failures]
