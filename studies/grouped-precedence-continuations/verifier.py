"""Independent native replay. No route tables, candidate masks or SMT models."""
from collections import deque
from itertools import product


def oriented(records, setting):
    edges = {}
    for edge in records:
        tail, head = edge.tail, edge.head
        if edge.literal is not None:
            control, forward = edge.literal
            if setting[control] != forward:
                tail, head = head, tail
        if edge.name in edges:
            raise AssertionError("duplicate original record")
        edges[edge.name] = tail, head
    return edges


def order(vertices, edges):
    indegree = dict.fromkeys(vertices, 0)
    outgoing = {v: [] for v in vertices}
    for start, end in edges.values():
        outgoing[start].append(end)
        indegree[end] += 1
    ready = deque(v for v in vertices if indegree[v] == 0)
    result = []
    while ready:
        vertex = ready.popleft()
        result.append(vertex)
        for target in outgoing[vertex]:
            indegree[target] -= 1
            if indegree[target] == 0:
                ready.append(target)
    return result if len(result) == len(vertices) else None


def verify_order(vertices, edges, ordering):
    assert len(ordering) == len(vertices) and set(ordering) == set(vertices)
    index = {v: i for i, v in enumerate(ordering)}
    assert all(index[u] < index[v] for u, v in edges.values())


def verify_result(instance, result):
    minimum = result["minimum"]
    if minimum is None:
        assert result["cycle"] is None and result["setting"] is None and not result["within_budget"]
        return
    setting = result["setting"]
    assert set(setting) == set(instance.baseline)
    assert all(type(value) is int and value in (0, 1) for value in setting.values())
    assert sum(setting[key] != value for key, value in instance.baseline.items()) == minimum
    assert result["within_budget"] == (minimum <= instance.budget)
    edges = oriented(instance.records, setting)
    cycle = [edges[name] for name in result["cycle"]]
    assert cycle and len({u for u, _ in cycle}) == len(cycle)
    assert all(cycle[i - 1][1] == u for i, (u, _) in enumerate(cycle))
    assert order(instance.vertices, edges) is None


def exhaustive(instance, cap=12):
    if len(instance.baseline) > cap:
        raise ValueError("exhaustive control cap")
    minimum = None
    table = {}
    safe = {}
    for values in product((0, 1), repeat=len(instance.baseline)):
        setting = dict(zip(instance.baseline, values))
        edges = oriented(instance.records, setting)
        ordering = order(instance.vertices, edges)
        key = "".join(map(str, values))
        table[key] = ordering is None
        if ordering is None:
            distance = sum(setting[g] != instance.baseline[g] for g in setting)
            minimum = distance if minimum is None else min(minimum, distance)
        else:
            verify_order(instance.vertices, edges, ordering)
            safe[key] = ordering
    return minimum, table, safe
