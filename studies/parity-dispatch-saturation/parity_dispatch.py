"""Exact universal parity lift for named directed multigraph arcs."""
from collections import deque
from functools import lru_cache
from heapq import heappop, heappush


def balance(n, arcs, values):
    net = [0] * n
    for (u, v, _, _), value in zip(arcs, values):
        net[u] += value
        net[v] -= value
    return net


def margins(n, arcs, b, bits, cut):
    """Original-unit upper cut slack after rounding both endpoints."""
    return sum(
        (hi - ((hi - r) % 2)) if cut >> u & 1 and not cut >> v & 1 else
        -(lo + ((r - lo) % 2)) if cut >> v & 1 and not cut >> u & 1 else 0
        for (u, v, lo, hi), r in zip(arcs, bits)
    ) - sum(b[v] for v in range(n) if cut >> v & 1)


def parity_join(n, edges, target, costs):
    """Metric closure and exact subset pairing; return named edge mask."""
    adj = [[] for _ in range(n)]
    for i, ((u, v), cost) in enumerate(zip(edges, costs)):
        if u != v:
            adj[u].append((v, cost, i))
            adj[v].append((u, cost, i))
    terminals = [v for v in range(n) if target[v] % 2]
    if len(terminals) % 2:
        return None
    paths = {}
    for j, root in enumerate(terminals):
        dist = {root: (0, 0)}
        queue = [(0, root, 0)]
        while queue:
            d, u, path = heappop(queue)
            if d != dist[u][0]:
                continue
            for v, cost, i in adj[u]:
                nd = d + cost
                if v not in dist or nd < dist[v][0]:
                    walk = path ^ (1 << i)
                    dist[v] = nd, walk
                    heappush(queue, (nd, v, walk))
        for k in range(j + 1, len(terminals)):
            if terminals[k] in dist:
                paths[j, k] = dist[terminals[k]]

    @lru_cache(None)
    def match(mask):
        if not mask:
            return 0, 0
        first = mask & -mask
        j = first.bit_length() - 1
        remaining = mask ^ first
        best = None
        others = remaining
        while others:
            bit = others & -others
            others ^= bit
            k = bit.bit_length() - 1
            if (j, k) in paths:
                tail = match(remaining ^ bit)
                if tail is not None:
                    d, p = paths[j, k]
                    candidate = (d + tail[0], p ^ tail[1])
                    if best is None or candidate[0] < best[0]:
                        best = candidate
        return best

    result = match((1 << len(terminals)) - 1)
    return None if result is None else result[1]


def cut_minimum(n, arcs, b, cut):
    lower = [lo for _, _, lo, _ in arcs]
    baseline = balance(n, arcs, lower)
    variable = [(i, u, v, hi - lo) for i, (u, v, lo, hi)
                in enumerate(arcs) if hi > lo]
    coefficients = []
    for _, u, v, width in variable:
        side = (cut >> u & 1) - (cut >> v & 1)
        coefficients.append((1 if width % 2 else -1) if side == 1 else side)
    preferred = [int(c < 0) for c in coefficients]
    target = [x - y for x, y in zip(b, baseline)]
    for (_, u, v, _), bit in zip(variable, preferred):
        target[u] -= bit
        target[v] += bit
    join = parity_join(n, [(u, v) for _, u, v, _ in variable],
                       target, [abs(c) for c in coefficients])
    if join is None:
        return None
    bits = [lo % 2 for lo in lower]
    for k, (i, _, _, _) in enumerate(variable):
        bits[i] ^= preferred[k] ^ (join >> k & 1)
    return margins(n, arcs, b, bits, cut), bits


def solve(n, arcs, b):
    first = cut_minimum(n, arcs, b, 0)
    if first is None:
        return {"status": "empty"}
    if sum(b):
        return {"status": "total", "bits": first[1], "imbalance": sum(b)}
    for cut in range(1 << n):
        slack, bits = cut_minimum(n, arcs, b, cut)
        if slack < 0:
            return {"status": "cut", "cut": cut, "bits": bits, "margin": slack}
    return {"status": "saturated"}


def lift(n, arcs, b, bits):
    lower = [lo + ((r - lo) % 2) for (_, _, lo, _), r in zip(arcs, bits)]
    cap = [(hi - left) // 2 for (_, _, _, hi), left in zip(arcs, lower)]
    remainder = [x - y for x, y in zip(b, balance(n, arcs, lower))]
    if any(c < 0 for c in cap) or any(r % 2 for r in remainder) or sum(remainder):
        return None
    source, sink = n, n + 1
    adj = [[] for _ in range(n + 2)]
    residual = []

    def add(u, v, c):
        i = len(residual)
        residual.extend([c, 0])
        adj[u].append((v, i))
        adj[v].append((u, i ^ 1))
        return i

    original = [add(u, v, c) for (u, v, _, _), c in zip(arcs, cap)]
    supply = 0
    for v, r in enumerate(remainder):
        if r > 0:
            add(source, v, r // 2)
            supply += r // 2
        if r < 0:
            add(v, sink, -r // 2)
    while supply:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, i in adj[u]:
                if residual[i] and v not in parent:
                    parent[v] = u, i
                    queue.append(v)
        if sink not in parent:
            return None
        path = []
        v = sink
        while v != source:
            v, i = parent[v]
            path.append(i)
        step = min(residual[i] for i in path)
        supply -= step
        for i in path:
            residual[i] -= step
            residual[i ^ 1] += step
    return [left + 2 * residual[i ^ 1] for left, i in zip(lower, original)]
