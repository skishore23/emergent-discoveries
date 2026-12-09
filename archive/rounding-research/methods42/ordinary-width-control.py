"""Exact five-label variable elimination for the original three requests."""

from fractions import Fraction
from itertools import combinations, product

DELETE = -1
TERMINAL_ALLOWED = {"s": (1, 3), "a": (2, 3), "b": (0, 2), "t": (0,)}


def covers_original_requests(arcs, deleted):
    for source, target in (("s", "b"), ("s", "t"), ("a", "t")):
        reachable = {source}
        while True:
            more = reachable | {v for u, v in arcs if u in reachable and v not in deleted}
            if more == reachable:
                break
            reachable = more
        if target in reachable:
            return False
    return True


def min_fill_order(vertices, arcs):
    graph = {v: set() for v in vertices}
    for u, v in arcs:
        if u != v:
            graph[u].add(v)
            graph[v].add(u)
    order = []
    while graph:
        vertex = min(graph, key=lambda v: (
            sum(y not in graph[x] for x, y in combinations(sorted(graph[v]), 2)),
            len(graph[v]), v,
        ))
        bag = graph.pop(vertex)
        for neighbor in sorted(bag):
            graph[neighbor].remove(vertex)
            graph[neighbor].update(bag - {neighbor})
        order.append(vertex)
    return order


def exact_repair(arcs, prices, order=None):
    """Return exact cost, original deletions and induced width of the chosen order."""
    arcs = tuple(sorted(set(arcs)))
    assert all(price >= 0 for price in prices.values())
    assert not set(TERMINAL_ALLOWED).intersection(prices)
    vertices = set(prices) | set(TERMINAL_ALLOWED)
    assert {v for edge in arcs for v in edge} <= vertices
    domains = {v: (DELETE, 0, 1, 2, 3) for v in prices} | TERMINAL_ALLOWED
    if order is None:
        order = min_fill_order(vertices, arcs)
    assert len(order) == len(vertices) and set(order) == vertices
    factors = [
        ((v,), {(label,): Fraction(prices[v]) if label == DELETE else 0
                for label in domain})
        for v, domain in domains.items()
    ] + [
        ((u, v), {(a, b): 0 for a, b in product(domains[u], domains[v])
                  if a == DELETE or b == DELETE or (a & ~b) == 0})
        for u, v in arcs if u != v
    ]
    reverse = []
    width = 0
    for vertex in order:
        bucket = [(keys, values) for keys, values in factors if vertex in keys]
        factors = [(keys, values) for keys, values in factors if vertex not in keys]
        frontier = tuple(sorted({v for keys, _ in bucket for v in keys if v != vertex}))
        width = max(width, len(frontier))
        lookup = {v: i for i, v in enumerate((*frontier, vertex))}
        keyed = [(tuple(lookup[v] for v in keys), values) for keys, values in bucket]
        reduced = {}
        witness = {}
        for assignment in product(*(domains[v] for v in frontier)):
            choices = []
            for label in domains[vertex]:
                extend = (*assignment, label)
                parts = [values.get(tuple(extend[i] for i in indices)) for indices, values in keyed]
                if all(value is not None for value in parts):
                    choices.append((sum(parts), label))
            if choices:
                reduced[assignment], witness[assignment] = min(choices)
        factors.append((frontier, reduced))
        reverse.append((vertex, frontier, witness))
    assert all(not keys for keys, _ in factors)
    if any(() not in values for _, values in factors):
        return None
    optimum = sum(values[()] for _, values in factors)
    labels = {}
    for vertex, frontier, witness in reversed(reverse):
        labels[vertex] = witness[tuple(labels[v] for v in frontier)]
    deleted = {v for v in prices if labels[v] == DELETE}
    assert covers_original_requests(arcs, deleted)
    assert sum(prices[v] for v in deleted) == optimum
    return optimum, deleted, width


def brute_repair(arcs, prices):
    v = tuple(sorted(prices))
    candidates = (sum(prices[x] for x in subset)
                  for k in range(len(v)+1) for subset in combinations(v, k)
                  if covers_original_requests(arcs, set(subset)))
    return min(candidates, default=None)


if __name__ == "__main__":
    triangle = (
        ("s", "L"), ("a", "H"), ("H", "b"), ("R", "t"), ("L", "P0"),
        ("P0", "H"), ("H", "P1"), ("P1", "R"), ("L", "P2"), ("P2", "R"),
    )
    cases = (
        ("protected triangle", triangle, {"L": 1, "H": 1, "R": 1, "P0": 4, "P1": 4, "P2": 4}),
        ("affordable pivots", triangle, {"L": 4, "H": 5, "R": 7,
                                        "P0": Fraction(1, 2), "P1": 1, "P2": Fraction(1, 3)}),
        ("direct protected contradiction", (("s", "t"),), {}),
        ("cyclic shared hinge", (*triangle, ("H", "P0")), {"L": 1, "H": 2, "R": 3,
                                                         "P0": 1, "P1": 4, "P2": 4}),
        ("empty instance", (), {}),
    )
    for name, arcs, prices in cases:
        result = exact_repair(arcs, prices)
        assert (None if result is None else result[0]) == brute_repair(arcs, prices)
        print(name, result if result is None else (str(result[0]), sorted(result[1]), result[2]))
