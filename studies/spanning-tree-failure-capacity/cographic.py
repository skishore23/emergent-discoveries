"""Deterministic certificate generator for ranked spanning-tree policies."""

import argparse
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import json


def subsets(items, size):
    return (frozenset(s) for s in combinations(items, size))


def connected(n, edges, selected):
    neighbors = [[] for _ in range(n)]
    for i in selected:
        u, v = edges[i]
        neighbors[u].append(v)
        neighbors[v].append(u)
    reached = {0}
    queue = [0]
    for u in queue:
        for v in neighbors[u]:
            if v not in reached:
                reached.add(v)
                queue.append(v)
    return len(reached) == n


def cographic_matrix(n, edges, tree):
    """Rows are consistently oriented fundamental cycles, chords positive."""
    neighbors = [[] for _ in range(n)]
    for i in tree:
        u, v = edges[i]
        neighbors[u].append((v, i, 1))
        neighbors[v].append((u, i, -1))
    rows = []
    for chord in sorted(set(range(len(edges))) - tree):
        u, v = edges[chord]
        parent = {v: None}
        queue = [v]
        for w in queue:
            for z, i, sign in neighbors[w]:
                if z not in parent:
                    parent[z] = (w, i, sign)
                    queue.append(z)
        row = [0] * len(edges)
        row[chord] = 1
        while u != v:
            u, i, sign = parent[u]
            row[i] = sign
        rows.append(row)
    return rows


def point(matrix, basis, m):
    r = len(matrix)
    columns = sorted(basis)
    base = 2 * factorial(max(0, r - 1)) + 2
    equations = [[Fraction(row[i]) for i in columns] + [Fraction(base**j)]
                 for j, row in enumerate(matrix)]
    for j in range(r):
        pivot = next(i for i in range(j, r) if equations[i][j])
        equations[pivot], equations[j] = equations[j], equations[pivot]
        row = equations[j]
        equations[j] = [v / row[j] for v in row]
        for i, other in enumerate(equations):
            if i != j and other[j]:
                equations[i] = [u - other[j] * v for u, v in zip(other, equations[j])]
    coordinates = [Fraction(0)] * m
    for i, row in zip(columns, equations):
        assert row[-1]
        coordinates[i] = row[-1]
    assert all(sum(a*x for a, x in zip(row, coordinates)) == base**j
               for j, row in enumerate(matrix))
    return coordinates


def monomial(coordinates, failed):
    value = Fraction(1)
    for i in sorted(failed):
        value *= coordinates[i]
    return value


def retain(matrix, candidates, failures, universe):
    pivots = {}
    kept = []
    for candidate in candidates:
        x = point(matrix, universe - candidate["tree"], len(universe))
        row = [monomial(x, failed) for failed in failures]
        for j, pivot in pivots.items():
            if row[j]:
                row = [a - row[j]*b for a, b in zip(row, pivot)]
        j = next((j for j, v in enumerate(row) if v), None)
        if j is not None:
            pivots[j] = [v / row[j] for v in row]
            kept.append(candidate)
    return kept


def direct_capacity(trees, failures):
    """Longest sequence of strict native coverage gains, with no algebra."""
    masks = [sum(1 << j for j, failed in enumerate(failures) if tree.isdisjoint(failed))
             for tree in trees]

    @lru_cache(None)
    def longest(covered):
        return max((1 + longest(covered | mask) for mask in masks
                    if covered | mask != covered), default=0)

    return longest(0)


def analyze(data):
    n = data["vertices"]
    edges = data["edges"]
    k = data["k"]
    if type(n) is not int or n < 1 or type(k) is not int or k < 0:
        raise ValueError("expected positive vertex count and nonnegative integral k")
    if any(len(e) != 2 or any(type(v) is not int or not 0 <= v < n for v in e)
           for e in edges):
        raise ValueError("invalid endpoints")
    m = len(edges)
    universe = frozenset(range(m))
    if not connected(n, edges, universe):
        raise ValueError("expected a connected graph")
    r = m - n + 1
    trees = [t for t in subsets(range(m), n - 1) if connected(n, edges, t)]
    bases = sorted((universe - t for t in trees), key=lambda b: tuple(sorted(b)))
    basis_set = set(bases)
    failure_counts = [sum(connected(n, edges, universe - f)
                          for f in subsets(range(m), j)) for j in range(r + 1)]
    h = [sum((-1)**(i-j) * comb(r-j, i-j) * failure_counts[j]
             for j in range(i + 1)) for i in range(r + 1)]
    capacity = sum(h[:k+1])
    menu = []
    restriction_histogram = [0] * (r+1)
    for basis in bases:
        restriction = frozenset(e for e in basis if any(
            f < e and ((basis - {e}) | {f}) in basis_set for f in universe - basis))
        restriction_histogram[len(restriction)] += 1
        if len(restriction) <= k:
            menu.append({"tree": sorted(universe - basis), "first_failure": sorted(restriction)})
    assert restriction_histogram == h and len(menu) == capacity
    for i, row in enumerate(menu):
        f = set(row["first_failure"])
        assert f.isdisjoint(row["tree"])
        assert all(f.intersection(earlier["tree"]) for earlier in menu[:i])

    failures = [f for j in range(min(k, m)+1) for f in subsets(range(m), j)]
    feasible_failures = [f for f in failures if connected(n, edges, universe - f)]
    maximal_test_failures = [f for f in feasible_failures if len(f) == min(k, r)]
    direct = None
    if m <= 8 and len(maximal_test_failures) <= 20:
        direct = direct_capacity(trees, maximal_test_failures)
        assert direct == capacity

    default = [{"id": i, "weight": (i*7+3) % 5, "tree": sorted(t)}
               for i, t in enumerate(reversed(trees))]
    supplied = data.get("candidates", default)
    candidates = []
    seen_ids = set()
    for c in supplied:
        names = c["tree"]
        if (len(names) != n-1 or any(type(e) is not int or e not in universe for e in names)
                or len(set(names)) != n-1):
            raise ValueError("candidate edges must be distinct in-range integer IDs")
        t = frozenset(names)
        if type(c["id"]) not in (int, str) or universe - t not in basis_set or c["id"] in seen_ids:
            raise ValueError("candidate must name a native tree and have a distinct identity")
        seen_ids.add(c["id"])
        candidates.append(dict(id=c["id"], tree=t, weight=Fraction(c["weight"])))
    candidates.sort(key=lambda c: c["weight"])  # stable ties retain original input order
    matrix = cographic_matrix(n, edges, trees[0])
    kept = retain(matrix, candidates, feasible_failures, universe)
    assert len(kept) <= capacity

    def winner(failed, family):
        return next((c["id"] for c in family if c["tree"].isdisjoint(failed)), None)

    native_winners = set()
    for failed in failures:
        original = winner(failed, candidates)
        assert original == winner(failed, kept)
        if original is not None:
            native_winners.add(original)
    tight = [dict(id=i, tree=frozenset(row["tree"])) for i,row in enumerate(menu)]
    assert len(retain(matrix, tight, feasible_failures, universe)) == capacity
    return dict(h=h, failure_counts=failure_counts, capacity=capacity, menu=menu,
                weighted_retained=[c["id"] for c in kept], weighted_queries=len(failures),
                native_distinct_winners=len(native_winners),
                candidate_count=len(candidates), tree_count=len(trees),
                native_exhaustion=direct, native_exhaustion_masks=len(maximal_test_failures),
                generic_binomial_bound=comb(n-1+k, k))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", help="JSON graph or list of graphs")
    args = parser.parse_args()
    with open(args.case) as stream:
        data = json.load(stream, parse_float=Decimal)
    result = [analyze(case) for case in data] if isinstance(data, list) else analyze(data)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
