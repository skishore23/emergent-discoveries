"""Development controls and optional structural audit of the dynamic index."""

from collections import Counter
from functools import cache
from itertools import combinations
from random import Random


def read_tree(node, base, interval=1, nested=False):
    if node is None:
        return Counter()
    assert node.count > 0
    if interval >= base:
        assert node.left is node.right is None
        leaves = Counter({interval - base: node.count})
    else:
        leaves = read_tree(node.left, base, interval * 2, nested)
        leaves.update(read_tree(node.right, base, interval * 2 + 1, nested))
        assert sum(leaves.values()) == node.count
    if nested:
        columns = read_tree(node.columns, base)
        assert sum(columns.values()) == node.count
        if interval < base:
            child_columns = read_tree(node.left.columns if node.left else None, base)
            child_columns.update(read_tree(node.right.columns if node.right else None, base))
            assert columns == child_columns
    else:
        assert node.columns is None
    return leaves


def read_points(node, base, interval=1):
    if node is None:
        return set()
    if interval >= base:
        columns = read_tree(node.columns, base)
        assert all(v == 1 for v in columns.values())
        return {(interval - base, y) for y in columns}
    return read_points(node.left, base, 2 * interval) | read_points(
        node.right, base, 2 * interval + 1)


def check_structure(graph, original=None):
    read_tree(graph.edges, graph.base, nested=True)
    points = read_points(graph.edges, graph.base)
    if original is not None:
        assert points == set(original) | {(y, x) for x, y in original}
    assert all(x != y and 0 <= x < graph.n and (y, x) in points for x, y in points)
    degrees = Counter(x for x, _ in points)
    assert graph.degrees == [degrees[v] for v in range(graph.size)]
    typed_points = [[set() for _ in range(7)] for _ in range(7)]
    for x, y in points:
        typed_points[min(6, degrees[x])][min(6, degrees[y])].add((x, y))
    assert graph.members[0] is None
    for a in range(7):
        if a:
            assert read_tree(graph.members[a], graph.base) == Counter(
                v for v in range(graph.size) if min(6, degrees[v]) == a)
        for b in range(7):
            root = graph.typed[a][b]
            read_tree(root, graph.base, nested=True)
            assert read_points(root, graph.base) == typed_points[a][b]


def oracle(n, edges):
    """Exact original-pool control by singleton-first subset recurrence."""
    masks = set()
    for x, y in combinations(range(n + 2), 2):
        masks.add(sum(1 << k for k, e in enumerate(edges) if x not in e and y not in e))

    @cache
    def full(mask):
        if not mask:
            return True
        for accepts in masks:
            first = mask & accepts
            if first and not first & (first - 1) and full(mask ^ first):
                return True
        return False

    for size in range(len(edges), -1, -1):
        if any(full(sum(1 << i for i in subset))
               for subset in combinations(range(len(edges)), size)):
            return size


def check_certificate(n, edges, result, expected):
    plans = [tuple(p) for p in result["plans"]]
    witnesses = [tuple(e) for e in result["witness_outages"]]
    assert result["capacity"] == expected == len(plans) == len(witnesses)
    assert len(set(plans)) == len(plans)
    assert all(0 <= x < y < n + 2 for x, y in plans)
    winners = {}
    for e in edges:
        for i, p in enumerate(plans):
            if set(p).isdisjoint(e):
                winners[e] = i
                break
    assert all(winners.get(e) == i for i, e in enumerate(witnesses))
    assert len(set(winners.values())) == expected


def check_rectangles(graph, edges, rng):
    for _ in range(64):
        a, b = rng.randrange(7), rng.randrange(7)
        row, col = (rng.randrange(1, 2 * graph.base) for _ in range(2))
        outside = rng.sample(range(graph.size), 2)

        def allowed(interval, color):
            depth = interval.bit_length() - 1
            width = graph.base >> depth
            start = (interval - (1 << depth)) * width
            return [v for v in range(start, min(start + width, graph.size))
                    if v not in outside and min(6, graph.degrees[v]) == color]

        pairs = [(min(x, y), max(x, y)) for x in allowed(row, a)
                 for y in allowed(col, b) if x != y]
        for center in (0, 1):
            expected = sum((p in edges) == center for p in pairs)
            assert graph.pair_measure(a, b, center, outside, row, col) == expected


def development():
    from dynamic_outages import DynamicOutages, PAIR_TYPES, suffix_score
    from solve import solve as static

    for x in range(21):
        for y in range(21):
            for z in range(min(1, x, y) + 1):
                assert suffix_score(x-z, y-z, z) == suffix_score(
                    min(x, 6)-z, min(y, 6)-z, z)
    rng = Random(20261206)
    checks = 0

    def replay(n, edits, native):
        nonlocal checks
        graph = DynamicOutages(n)
        edges = set()
        for x, y in edits:
            e = (x, y)
            delta = -1 if e in edges else 1
            edges.symmetric_difference_update((e,))
            graph.edit(x, y, delta)
            try:
                result = graph.menu()
                expected = (oracle(n, sorted(edges)) if native else
                            static(n, sorted(edges))["capacity"])
                check_certificate(n, edges, result, expected)
                if n < 30 or checks % 100 == 0:
                    check_structure(graph, edges)
                if n < 30 and checks % 20 == 0:
                    check_rectangles(graph, edges, rng)
            except Exception:
                print({"n": n, "failed_edit": (x, y, delta), "edges": sorted(edges),
                       "prior_checks": checks}, flush=True)
                raise
            checks += 1

    pool = list(combinations(range(5), 2))
    replay(5, [pool[(i & -i).bit_length() - 1] for i in range(1, 1 << len(pool))], True)
    for _ in range(15):
        n = rng.randrange(6, 20)
        pool = list(combinations(range(n), 2))
        current, edits = set(), []
        for _ in range(40):
            edge = rng.choice(sorted(current) if len(current) == 10 else pool)
            edits.append(edge)
            current.symmetric_difference_update((edge,))
        replay(n, edits, True)
    for n in (9, 15, 31, 1000):
        star = [(0, i) for i in range(1, n - 2)]
        extra = (n - 2, n - 1)
        replay(n, star + [extra, extra] * 20 + star[::-1], False)
    dense = list(combinations(range(17), 2))
    replay(19, dense + dense[::-1], False)
    # One update moves both endpoints through the cap boundary.
    spokes = [(0, i) for i in range(2, 7)] + [(1, i) for i in range(7, 12)]
    replay(12, spokes + [(0, 1)] * 100 + spokes[::-1], False)
    assert len(PAIR_TYPES) == 49
    print(f"{checks} updates passed original-certificate and exact-capacity checks")


if __name__ == "__main__":
    development()
