"""Exact price levels through a capped directed terminal cut profile."""
import json
import sys
from collections import deque


class Bound(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Bound(message)


def integer(value, low, high):
    return type(value) is int and low <= value <= high


def parse(case):
    if case["kind"] == "assignment":
        n, records, levels = (case[key] for key in ("n", "records", "levels"))
        require(integer(n, 0, 32) and len(records) <= 256, "assignment size")
        require(1 <= len(levels) <= 9 and len(set(levels)) == len(levels)
                and all(integer(k, 0, 8) for k in levels), "levels")
        names = set()
        for name, left, right, price in records:
            require(isinstance(name, str) and name not in names, "record name")
            require(integer(left, 0, n - 1) and integer(right, 0, n - 1)
                    and integer(price, -(2**31), 2**31 - 1), "record fields")
            names.add(name)
        return n, records, levels
    require(case["kind"] == "network", "case kind")
    n, arcs, terminals, budget = (case[key] for key in ("n", "arcs", "terminals", "K"))
    require(integer(n, 0, 12) and len(arcs) <= 32, "network size")
    require(len(terminals) <= 8 and len(set(terminals)) == len(terminals)
            and all(integer(v, 0, n - 1) for v in terminals), "terminal fields")
    require(integer(budget, 0, 8), "budget")
    for u, v, c in arcs:
        require(integer(u, 0, n - 1) and integer(v, 0, n - 1)
                and integer(c, 0, 32), "arc fields")
    return n, arcs, terminals, budget


def maxflow(n, arcs, source, sink, limit):
    """Return value and one flow on the exact ordered arc list."""
    adj = [[] for _ in range(n)]
    residual = []
    for u, v, capacity in arcs:
        adj[u].append((v, len(residual)))
        adj[v].append((u, len(residual) + 1))
        residual.extend((capacity, 0))
    value = 0
    while value < limit:
        parent = [None] * n
        parent[source] = (source, -1)
        queue = deque([source])
        while queue and parent[sink] is None:
            u = queue.popleft()
            for v, index in adj[u]:
                if residual[index] and parent[v] is None:
                    parent[v] = (u, index)
                    queue.append(v)
        if parent[sink] is None:
            break
        delta = limit - value
        v = sink
        while v != source:
            u, index = parent[v]
            delta = min(delta, residual[index])
            v = u
        v = sink
        while v != source:
            u, index = parent[v]
            residual[index] -= delta
            residual[index ^ 1] += delta
            v = u
        value += delta
    return value, residual[1::2]


def profile(n, arcs, terminals, budget):
    full = (1 << len(terminals)) - 1
    capacities = [0] * (full + 1)
    for mask in range(1, full):
        connections = [(n, v, budget) if mask & (1 << i) else (v, n + 1, budget)
                       for i, v in enumerate(terminals)]
        capacities[mask] = maxflow(n + 2, arcs + connections, n, n + 1, budget)[0]
    return capacities


def route(n, arcs, terminals, demand):
    supplies = [(n, v, d) for v, d in zip(terminals, demand) if d > 0]
    sinks = [(v, n + 1, -d) for v, d in zip(terminals, demand) if d < 0]
    mass = sum(c for _, _, c in supplies)
    value, flow = maxflow(n + 2, arcs + supplies + sinks, n, n + 1, mass)
    return flow[:len(arcs)] if value == mass else None


def violates(capacities, demand):
    sums = [0] * len(capacities)
    for mask in range(1, len(capacities)):
        bit = mask & -mask
        sums[mask] = sums[mask ^ bit] + demand[bit.bit_length() - 1]
        if sums[mask] > capacities[mask]:
            return mask
    return None


def shortest(n, arcs, start):
    """Bellman-Ford with zero-source mode for optimality potentials."""
    distance = [0 if start is None or v == start else None for v in range(n)]
    for _ in range(n):
        changed = False
        for u, v, cost in arcs:
            if distance[u] is None:
                continue
            new = distance[u] + cost
            if distance[v] is None or distance[v] > new:
                distance[v] = new
                changed = True
        if not changed:
            return distance
    if n:
        raise AssertionError("negative residual circuit")
    return distance


def minimum_assignment(n, records):
    source, sink = 2 * n, 2 * n + 1
    base = [(u, n + v, price) for _, u, v, price in records]
    base += [(source, v, 0) for v in range(n)] + [(n + v, sink, 0) for v in range(n)]
    selected = [False] * len(base)
    for _ in range(n):
        residual = [(v, u, -cost) if used else (u, v, cost)
                    for (u, v, cost), used in zip(base, selected)]
        distances = shortest(2 * n + 2, residual, source)
        if distances[sink] is None:
            return None
        tight = [[] for _ in distances]
        for i, (u, v, cost) in enumerate(residual):
            if distances[u] is not None and distances[v] == distances[u] + cost:
                tight[u].append((v, i))
        parent = {source: (source, -1)}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, i in tight[u]:
                if v not in parent:
                    parent[v] = u, i
                    queue.append(v)
        v = sink
        while v != source:
            v, i = parent[v]
            selected[i] = not selected[i]
    return selected[:len(records)]


def choices(paid, level, metrics):
    stack = [(0, level, ())]
    while stack:
        start, remainder, selected = stack.pop()
        metrics["paid_nodes"] += 1
        if metrics["paid_nodes"] > 100000:
            raise Bound("paid-choice search")
        if remainder == 0:
            metrics["paid_vectors"] += 1
            yield selected
            continue
        for index in range(len(paid) - 1, start - 1, -1):
            if paid[index][2] <= remainder:
                stack.append((index + 1, remainder - paid[index][2], selected + (index,)))


def assignment(n, records, levels, method):
    anchor = minimum_assignment(n, records)
    if anchor is None:
        return {"status": "infeasible"}
    residual = [(n + v, u, -c) if used else (u, n + v, c)
                for (_, u, v, c), used in zip(records, anchor)]
    potential = shortest(2 * n, residual, None)
    reduced = [(u, v, c + potential[u] - potential[v]) for u, v, c in residual]
    assert all(c >= 0 for _, _, c in reduced)
    budget = max(levels)
    paid = [(*arc, i) for i, arc in enumerate(reduced) if 0 < arc[2] <= budget]
    zero_indices = [i for i, arc in enumerate(reduced) if arc[2] == 0]
    zero_arcs = [reduced[i][:2] + (1,) for i in zero_indices]
    terminals = sorted({v for u, w, _, _ in paid for v in (u, w)})
    require(len(terminals) <= 12, "paid terminals")
    terminal_index = {v: i for i, v in enumerate(terminals)}
    capacities = profile(2 * n, zero_arcs, terminals, budget) if method == "profile" else None
    cache = {}
    anchor_names = [record[0] for record, used in zip(records, anchor) if used]
    result = {
        "status": "ok", "anchor": anchor_names, "potential": potential,
        "opt": sum(record[3] for record, used in zip(records, anchor) if used),
        "levels": {}, "terminal_count": len(terminals),
        "cut_calls": max(0, (1 << len(terminals)) - 2) if capacities is not None else 0,
    }
    for level in levels:
        stats = dict(paid_nodes=0, paid_vectors=0, route_calls=0, cut_queries=0, cache_hits=0)
        witness = None
        if level == 0:
            witness = anchor_names
        else:
            for chosen in choices(paid, level, stats):
                demand = [0] * len(terminals)
                for index in chosen:
                    u, v, _, _ = paid[index]
                    demand[terminal_index[u]] -= 1
                    demand[terminal_index[v]] += 1
                demand = tuple(demand)
                if demand in cache:
                    stats["cache_hits"] += 1
                elif capacities is not None:
                    stats["cut_queries"] += 1
                    cache[demand] = violates(capacities, demand) is None
                else:
                    stats["route_calls"] += 1
                    cache[demand] = route(2 * n, zero_arcs, terminals, demand)
                if (cache[demand] if capacities is not None else cache[demand] is not None):
                    if capacities is not None:
                        stats["route_calls"] += 1
                        flow = route(2 * n, zero_arcs, terminals, demand)
                        assert flow is not None
                    else:
                        flow = cache[demand]
                    updated = list(anchor)
                    for index in chosen:
                        i = paid[index][3]
                        updated[i] = not updated[i]
                    for i, amount in zip(zero_indices, flow):
                        if amount:
                            updated[i] = not updated[i]
                    witness = [record[0] for record, used in zip(records, updated) if used]
                    break
        result["levels"][str(level)] = {
            "status": "present" if witness is not None else "empty",
            "witness": witness, **stats,
        }
    return result


def main():
    method, path = sys.argv[1:]
    with open(path, "rb") as file:
        data = file.read(262145)
    try:
        require(len(data) <= 262144, "input bytes")
        case = json.loads(data)
        args = parse(case)
        if case["kind"] == "assignment":
            result = assignment(*args, method)
        else:
            result = {"status": "ok", "profile": profile(*args)}
    except Bound as error:
        result = {"status": "bound", "reason": str(error)}
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
