"""Exact group-current optimization and spherical integration."""
from fractions import Fraction
from functools import lru_cache
from heapq import heappop, heappush
from operator import xor
from functools import reduce


def total_xor(items):
    return reduce(xor, items, 0)


def tree_edges(n, edges, support):
    parent = list(range(n))

    def root(v):
        while v != parent[v]:
            v = parent[v]
        return v

    chosen = []
    for i in sorted(support, key=lambda i: (edges[i][3], i)):
        _, u, v, _ = edges[i]
        a, b = root(u), root(v)
        if a != b:
            parent[a] = b
            chosen.append(i)
    return chosen


def orient(n, edges, support, values, root):
    neighbors = [[] for _ in range(n)]
    for i in support:
        _, u, v, _ = edges[i]
        neighbors[u].append((v, i))
        neighbors[v].append((u, i))
    order = [root]
    parent = {root: None}
    for u in order:
        for v, i in neighbors[u]:
            if v not in parent:
                parent[v] = (u, i)
                order.append(v)
    current = [0] * len(edges)
    residual = list(values)
    for v in reversed(order[1:]):
        u, i = parent[v]
        current[i] = residual[v]
        residual[u] ^= residual[v]
    assert residual[root] == 0
    assert all(not value or v in parent for v, value in enumerate(values))
    return current


@lru_cache(maxsize=32)
def metrics(n, edges):
    neighbors = [[] for _ in range(n)]
    for i, (_, u, v, w) in enumerate(edges):
        if u != v:
            neighbors[u].append((v, i, w))
            neighbors[v].append((u, i, w))
    distances, paths = [], []
    for root in range(n):
        dist, path = [None] * n, [None] * n
        dist[root], path[root] = Fraction(), ()
        queue = [(dist[root], root)]
        while queue:
            length, u = heappop(queue)
            if length != dist[u]:
                continue
            for v, i, w in neighbors[u]:
                alternative = length + w
                if dist[v] is None or alternative < dist[v]:
                    dist[v], path[v] = alternative, path[u] + (i,)
                    heappush(queue, (alternative, v))
        if None in dist:
            raise ValueError("graph is disconnected")
        distances.append(tuple(dist))
        paths.append(tuple(path))
    return tuple(distances), tuple(paths)


def binary_repairs(n, edges, defects):
    distances, paths = metrics(n, edges)
    results = []
    for character in (1, 2, 3):
        odds = tuple(v for v, s in enumerate(defects) if (s & character).bit_count() % 2)

        @lru_cache(None)
        def pairing(vertices):
            if not vertices:
                return Fraction(), ()
            u, *rest = vertices
            options = []
            for i, v in enumerate(rest):
                cost, support = pairing(tuple(rest[:i] + rest[i+1:]))
                options.append((cost + distances[u][v], support + paths[u][v]))
            return min(options)

        price, walk = pairing(odds)
        support = set()
        for i in walk:
            support.symmetric_difference_update((i,))
        assert sum(edges[i][3] for i in support) == price
        results.append((price, tuple(int(i in support) for i in range(len(edges)))))
    return results


def repair(n, edges, defects):
    distances, paths = metrics(n, edges)
    terminals = [v for v, s in enumerate(defects) if s]
    k = len(terminals)
    if not k:
        return [0] * len(edges)
    if k == 3:
        meeting = min(range(n), key=lambda v: sum(distances[v][t] for t in terminals))
        support = set().union(*(paths[meeting][t] for t in terminals))
        return orient(n, edges, tree_edges(n, edges, support), defects, meeting)

    steiner = [None] * (1 << k)
    balances = [0] * (1 << k)
    for mask in range(1, 1 << k):
        first = mask & -mask
        terminal = terminals[first.bit_length() - 1]
        balances[mask] = balances[mask ^ first] ^ defects[terminal]
        if mask == first:
            steiner[mask] = [(distances[v][terminal], frozenset(paths[v][terminal])) for v in range(n)]
            continue
        best_split = [None] * n
        submask = (mask - 1) & mask
        while submask:
            if submask & first:
                for v in range(n):
                    a, ea = steiner[submask][v]
                    b, eb = steiner[mask ^ submask][v]
                    if best_split[v] is None or a + b < best_split[v][0]:
                        best_split[v] = (a + b, ea | eb)
            submask = (submask - 1) & mask
        steiner[mask] = []
        for v in range(n):
            join = min(range(n), key=lambda u: distances[v][u] + best_split[u][0])
            value, support = best_split[join]
            steiner[mask].append((distances[v][join] + value, support.union(paths[v][join])))

    @lru_cache(None)
    def partition(mask):
        if not mask:
            return Fraction(), ()
        options = []
        submask = mask
        while submask:
            if submask & (mask & -mask) and not balances[submask]:
                remainder = partition(mask ^ submask)
                if remainder is not None:
                    price, blocks = remainder
                    join = min(range(n), key=lambda v: steiner[submask][v][0])
                    value, _ = steiner[submask][join]
                    options.append((price + value, blocks + ((submask, join),)))
            submask = (submask - 1) & mask
        return min(options, default=None)

    price, blocks = partition((1 << k) - 1)
    result = [0] * len(edges)
    for block, join in blocks:
        local_defects = [0] * n
        for j, vertex in enumerate(terminals):
            if (block >> j) & 1:
                local_defects[vertex] = defects[vertex]
        _, support = steiner[block][join]
        tree = tree_edges(n, edges, support)
        current = orient(n, edges, tree, local_defects, join)
        result = [a ^ b for a, b in zip(result, current)]
    assert sum(edge[3] for edge, value in zip(edges, result) if value) == price
    return result


def dual(n, edges, rotation, offsets):
    if len(rotation) != n:
        raise ValueError("malformed_rotation")
    incident = [[] for _ in range(n)]
    for i, (_, u, v, _) in enumerate(edges):
        incident[u].append(2 * i)
        incident[v].append(2 * i + 1)
    next_dart = {}
    for expected, order in zip(incident, rotation):
        if sorted(order) != expected:
            raise ValueError("malformed_rotation")
        next_dart.update(zip(order, order[1:] + order[:1]))
    face, defects = {}, []
    for start in range(2 * len(edges)):
        if start in face:
            continue
        dart, defect = start, 0
        while dart not in face:
            face[dart] = len(defects)
            defect ^= offsets[dart // 2]
            dart = next_dart[dart ^ 1]
        assert dart == start
        defects.append(defect)
    if not edges and n == 1:
        defects = [0]
    if n - len(edges) + len(defects) != 2:
        raise ValueError("off_sphere")
    dual_edges = tuple((name, face[2*i], face[2*i+1], weight)
                       for i, (name, u, v, weight) in enumerate(edges))
    return len(defects), dual_edges, tuple(defects)


def integrate(n, edges, offsets, current, anchor):
    neighbors = [[] for _ in range(n)]
    for (_, u, v, _), a, x in zip(edges, offsets, current):
        neighbors[u].append((v, a ^ x))
        neighbors[v].append((u, a ^ x))
    phases = [None] * n
    phases[anchor] = 0
    order = [anchor]
    for u in order:
        for v, delta in neighbors[u]:
            if phases[v] is None:
                phases[v] = phases[u] ^ delta
                order.append(v)
            elif phases[u] ^ phases[v] != delta:
                raise ValueError("inconsistent transport")
    return phases
