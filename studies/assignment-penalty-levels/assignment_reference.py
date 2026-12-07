"""Independent controls for named assignments and integer terminal transport."""

from collections import defaultdict, deque
from itertools import product

import z3


def enumerate_native(size, records, query_limit):
    """Read original records only. At call sites the native trial bound is enforced."""
    rows = [[] for _ in range(size)]
    for key, row, column, price in records:
        rows[row].append((key, column, price))
    if any(not row for row in rows):
        return None, {}
    count = 1
    for row in rows:
        count *= len(row)
        if count > query_limit:
            raise ValueError("native enumeration work bound")
    by_cost = {}
    for selection in product(*rows):
        if len({edge[1] for edge in selection}) == size:
            price = sum(edge[2] for edge in selection)
            by_cost.setdefault(price, [edge[0] for edge in selection])
    return (min(by_cost) if by_cost else None), by_cost


def exact_native_levels(size, records, optimum, levels):
    decisions = {}
    solver = z3.Solver()
    solver.set(timeout=3000)
    variables = [z3.Bool(f"record_{index}") for index in range(len(records))]
    for side in (1, 2):
        for role in range(size):
            choices = [(x, 1) for x, edge in zip(variables, records) if edge[side] == role]
            solver.add(z3.PbEq(choices, 1) if choices else z3.BoolVal(False))
    cost = z3.Sum([z3.If(x, edge[3], 0) for x, edge in zip(variables, records)])
    for level in levels:
        solver.push()
        if optimum is not None:
            solver.add(cost == optimum + level)
        result = solver.check()
        if result not in (z3.sat, z3.unsat):
            raise AssertionError(f"ordinary exact solver returned {result}")
        if result == z3.sat:
            assert optimum is not None
            model = solver.model()
            decisions[level] = [edge[0] for x, edge in zip(variables, records)
                                if z3.is_true(model.eval(x, model_completion=True))]
        else:
            decisions[level] = None
        solver.pop()
    return decisions


def verify_native(size, records, witness, price):
    by_identity = {record[0]: record for record in records}
    assert isinstance(witness, (tuple, list)) and len(set(witness)) == len(witness) == size
    selected = [by_identity[key] for key in witness]
    for side in (1, 2):
        assert sorted(edge[side] for edge in selected) == list(range(size))
    assert sum(edge[3] for edge in selected) == price


def exact_profile(size, arcs, terminals, budget):
    """Enumerate original vertex shores, independently of cut-solver machinery."""
    if size > 12:
        raise ValueError("native shore enumeration work bound")
    result = {}
    for shore in range(1 << size):
        mask = sum(((shore >> vertex) & 1) << index for index, vertex in enumerate(terminals))
        capacity = sum(cap for source, target, cap in arcs
                       if shore & (1 << source) and not shore & (1 << target))
        result[mask] = min(result.get(mask, budget), capacity)
    return result


def exact_routes(size, arcs, terminals, demand):
    """Ordinary Edmonds-Karp on original arcs. No profile precomputation."""
    balances = dict(zip(terminals, demand))
    if sum(demand) != 0 or len(balances) != len(demand):
        raise ValueError("malformed demand")
    source, sink = size, size + 1
    total = sum(max(0, amount) for amount in demand)
    original = list(arcs)
    supply = [(source, v, amount) for v, amount in balances.items() if amount > 0]
    consume = [(v, sink, -amount) for v, amount in balances.items() if amount < 0]
    adjacency = defaultdict(list)
    graph = []
    for u, v, capacity in original + supply + consume:
        first = len(graph)
        adjacency[u].append(first)
        adjacency[v].append(first + 1)
        graph.extend([[u, v, capacity], [v, u, 0]])
    transported = 0
    while transported < total:
        predecessor = {source: None}
        search = deque([source])
        while search and sink not in predecessor:
            origin = search.popleft()
            for index in adjacency[origin]:
                _, target, capacity = graph[index]
                if capacity and target not in predecessor:
                    predecessor[target] = index
                    search.append(target)
        if sink not in predecessor:
            return None
        path = []
        vertex = sink
        while vertex != source:
            index = predecessor[vertex]
            path.append(index)
            vertex = graph[index][0]
        residual = min(graph[index][2] for index in path)
        for index in path:
            graph[index][2] -= residual
            graph[index ^ 1][2] += residual
        transported += residual
    flow = [graph[2 * index + 1][2] for index in range(len(original))]
    verify_routes(size, arcs, terminals, demand, flow)
    return flow


def verify_routes(size, arcs, terminals, demand, flow):
    observed = [0] * size
    assert len(arcs) == len(flow)
    for (source, target, cap), amount in zip(arcs, flow):
        assert type(amount) is int and 0 <= amount <= cap
        observed[source] += amount
        observed[target] -= amount
    expected = dict(zip(terminals, demand))
    assert observed == [expected.get(vertex, 0) for vertex in range(size)]


def bounded_demands(terminals, budget):
    work = (2 * budget + 1) ** len(terminals)
    if work > 200_000:
        raise ValueError("native demand enumeration work bound")
    return [demand for demand in product(range(-budget, budget + 1), repeat=len(terminals))
            if sum(demand) == 0 and sum(max(0, value) for value in demand) <= budget]


def admitted_by_profile(profile, demand):
    return all(sum(value for index, value in enumerate(demand) if mask & (1 << index)) <= bound
               for mask, bound in profile.items())
