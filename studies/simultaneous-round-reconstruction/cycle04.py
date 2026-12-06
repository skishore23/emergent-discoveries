"""Exact two-alternative-round quota embedding and native replay."""
import argparse
from collections import deque
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random
import time

import z3


def cycles(permutation):
    remaining = set(range(len(permutation)))
    result = []
    for start in range(len(permutation)):
        if start not in remaining:
            continue
        cycle = []
        dart = start
        while dart in remaining:
            remaining.remove(dart)
            cycle.append(dart)
            dart = permutation[dart]
        assert dart == start
        result.append(cycle)
    return result


def rotation(groups, size):
    permutation = [None] * size
    for group in groups:
        for dart, following in zip(group, group[1:] + group[:1]):
            permutation[dart] = following
    return permutation


def embed(edges, quotas):
    m = len(edges)
    if not m or len(quotas) != 3 or any(len(edge) != 3 for edge in edges):
        raise ValueError("expected a nonempty tripartite edge list")
    partitions = []
    for axis, values in enumerate(quotas):
        if not values or any(type(value) is not int or value < 0 for value in values):
            raise ValueError("quotas must be nonnegative integers")
        groups = [[] for _ in values]
        for edge_id, edge in enumerate(edges):
            vertex = edge[axis]
            if type(vertex) is not int or not 0 <= vertex < len(values):
                raise ValueError("edge vertex out of range")
            groups[vertex].append(edge_id)
        if not all(groups):
            raise ValueError("isolated vertex")
        partitions.append(groups)

    origin = rotation(partitions[0], m)
    sigma = origin + [None] * (3 * m)
    lengths = {min(group): len(group) + quota
               for group, quota in zip(partitions[0], quotas[0])}
    for layer in (1, 2):
        target = rotation(partitions[layer], m)
        for dart in range(m):
            sigma[layer * m + origin[dart]] = layer * m + target[dart]
        for group in cycles([dart - layer * m for dart in sigma[layer*m:(layer+1)*m]]):
            lengths[layer*m + min(group)] = len(group)
    for dart in range(m):
        sigma[3*m + dart] = 3*m + dart
        lengths[3*m + dart] = 1

    rounds = []
    for layer in (1, 2):
        other = 3 - layer
        partner = {0: layer, layer: 0, other: 3, 3: other}
        alpha = [partner[dart // m]*m + dart % m for dart in range(4*m)]
        targets = {min(group): 2*len(group) + quota
                   for group, quota in zip(partitions[layer], quotas[layer])}
        for group in cycles([alpha[dart] for dart in sigma]):
            if min(group) >= m:
                targets[min(group)] = len(group)
        rounds.append((alpha, targets))
    return sigma, lengths, rounds


def equations(layout, selected=(0, 1)):
    sigma, lengths, rounds = layout
    yield [(group, lengths[group[0]] - len(group)) for group in cycles(sigma)]
    for index in selected:
        alpha, targets = rounds[index]
        yield [(group, targets[group[0]] - len(group))
               for group in cycles([alpha[dart] for dart in sigma])]


def joint(layout, integer, selected=(0, 1)):
    variables = [z3.Int(f"g{dart}") if integer else z3.Real(f"g{dart}")
                 for dart in range(len(layout[0]))]
    solver = z3.SolverFor("QF_LIA" if integer else "QF_LRA")
    solver.add(*(value >= 0 for value in variables))
    for layer in equations(layout, selected):
        for group, quota in layer:
            solver.add(z3.Sum([variables[dart] for dart in group]) == quota)
    result = solver.check()
    if result == z3.unsat:
        return None
    if result != z3.sat:
        raise RuntimeError(solver.reason_unknown())
    model = solver.model()
    return [value.as_long() if integer else value.as_fraction()
            for value in (model.eval(variable) for variable in variables)]


def flow(layout, index):
    left, right = list(equations(layout, (index,)))
    total = sum(quota for _, quota in left)
    if any(quota < 0 for _, quota in left + right) or total != sum(q for _, q in right):
        return False
    source, sink = len(left) + len(right), len(left) + len(right) + 1
    capacity = [{} for _ in range(sink + 1)]

    def add(u, v, amount):
        capacity[u][v] = capacity[u].get(v, 0) + amount
        capacity[v].setdefault(u, 0)

    for u, (_, quota) in enumerate(left):
        add(source, u, quota)
    destinations = {}
    for v, (group, quota) in enumerate(right, start=len(left)):
        add(v, sink, quota)
        destinations.update((dart, v) for dart in group)
    for u, (group, _) in enumerate(left):
        for dart in group:
            add(u, destinations[dart], total)

    sent = 0
    while sent < total:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, residual in capacity[u].items():
                if residual and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return False
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        amount = min(capacity[u][v] for u, v in path)
        for u, v in path:
            capacity[u][v] -= amount
            capacity[v][u] += amount
        sent += amount
    return True


def replay(layout, extras, selected=(0, 1)):
    """Verify by explicit station walks after actual outgoing-label swaps."""
    sigma, lengths, rounds = layout
    if len(extras) != len(sigma) or any(type(x) is not int or x < 0 for x in extras):
        return None
    assert sorted(sigma) == list(range(len(sigma)))
    injection = {}
    successor = []
    for group in cycles(sigma):
        length = lengths[group[0]]
        if sum(extras[dart] + 1 for dart in group) != length:
            return None
        start = len(successor)
        successor.extend(list(range(start + 1, start + length)) + [start])
        position = start
        for dart in group:
            injection[dart] = position
            position += 1 + extras[dart]

    for index in selected:
        alpha, targets = rounds[index]
        assert all(alpha[alpha[dart]] == dart and alpha[dart] != dart
                   for dart in range(len(sigma)))
        edited = successor.copy()
        for dart, partner in enumerate(alpha):
            if dart < partner:
                u, v = injection[dart], injection[partner]
                edited[u], edited[v] = edited[v], edited[u]
        native_orbits = {}
        for orbit in cycles(edited):
            for station in orbit:
                native_orbits[station] = (orbit[0], len(orbit))
        seen = set()
        for group in cycles([alpha[dart] for dart in sigma]):
            orbit = native_orbits[successor[injection[group[0]]]]
            if orbit[1] != targets[group[0]] or orbit[0] in seen:
                return None
            if any(native_orbits[successor[injection[dart]]] != orbit for dart in group):
                return None
            seen.add(orbit[0])
        if len(seen) != len({orbit[0] for orbit in native_orbits.values()}):
            return None
    return injection


def read_native(data):
    sigma = data["sigma"]
    size = len(sigma)
    labels = list(range(size))
    if not size or any(type(dart) is not int for dart in sigma) or sorted(sigma) != labels:
        raise ValueError("sigma must be a nonempty permutation")

    def margins(values, permutation):
        values = {int(root): length for root, length in values.items()}
        if set(values) != {group[0] for group in cycles(permutation)}:
            raise ValueError("use the least slot as the key for every orbit")
        if any(type(length) is not int or length <= 0 for length in values.values()):
            raise ValueError("lengths must be positive integers")
        return values

    if len(data["rounds"]) != 2:
        raise ValueError("expected two alternative rounds")
    rounds = []
    for row in data["rounds"]:
        alpha = row["alpha"]
        if any(type(dart) is not int for dart in alpha) or sorted(alpha) != labels:
            raise ValueError("alpha must be a permutation")
        if any(alpha[dart] == dart or alpha[alpha[dart]] != dart for dart in labels):
            raise ValueError("alpha must be a fixed-point-free involution")
        rounds.append((alpha, margins(row["targets"], [alpha[dart] for dart in sigma])))
    return sigma, margins(data["lengths"], sigma), rounds


def native_placements(layout):
    sigma, lengths, _ = layout
    choices = []
    for group in cycles(sigma):
        length = lengths[group[0]]
        rows = []
        for positions in combinations(range(1, length), len(group)-1):
            stations = (0,) + positions + (length,)
            rows.append({dart: stop - start - 1
                         for dart, start, stop in zip(group, stations, stations[1:])})
        choices.append(rows)
    for rows in product(*choices):
        extras = [0] * len(sigma)
        for row in rows:
            for dart, value in row.items():
                extras[dart] = value
        yield extras


def direct_quota(edges, quotas):
    """Bounded exhaustive search in the original hypergraph variables."""
    bounds = [min(quotas[axis][vertex] for axis, vertex in enumerate(edge))
              for edge in edges]
    for weights in product(*(range(bound+1) for bound in bounds)):
        totals = [[0]*len(values) for values in quotas]
        for edge, weight in zip(edges, weights):
            for axis, vertex in enumerate(edge):
                totals[axis][vertex] += weight
        if totals == quotas:
            yield list(weights)


def check_embedding(edges, quotas, layout):
    m = len(edges)
    assert len(layout[0]) == 4*m and all(len(alpha) == 4*m for alpha, _ in layout[2])
    original, *edits = list(equations(layout))
    assert all(not any(dart < m for dart in group) and quota == 0
               for group, quota in original if group[0] >= m)
    for axis, layer in enumerate([original] + edits):
        expected = {tuple(i for i, edge in enumerate(edges) if edge[axis] == vertex): quota
                    for vertex, quota in enumerate(quotas[axis])}
        actual = {}
        for group, quota in layer:
            base = tuple(sorted(dart for dart in group if dart < m))
            if base:
                actual[base] = quota
            else:
                assert quota == 0
        assert actual == expected


def obstruction():
    # Original pairs ab, cd. Alternative face pairs ac, bd and ad, bc.
    return ([1, 0, 3, 2], {0: 3, 2: 3},
            [([3, 2, 1, 0], {0: 3, 1: 3}), ([2, 3, 0, 1], {0: 3, 1: 3})])


def selftest():
    start = time.monotonic()
    layout = obstruction()
    placements = list(native_placements(layout))
    assert len(placements) == 4
    assert [sum(replay(layout, x, (i,)) is not None for x in placements)
            for i in (0, 1)] == [2, 2]
    assert [flow(layout, i) for i in (0, 1)] == [True, True]
    assert all(replay(layout, x) is None for x in placements)
    assert joint(layout, False) == [Fraction(1, 2)] * 4
    assert joint(layout, True) is None

    full = list(product(range(2), repeat=3))
    cases = []
    for size in range(2, 9):
        for edges in combinations(full, size):
            if all({edge[axis] for edge in edges} == {0, 1} for axis in range(3)):
                cases.append((edges, [[1, 1] for _ in range(3)]))
    rng = random.Random(4001)
    for i in range(36):
        edges = [(0, 0, 0), (1, 1, 1)] + rng.choices(full, k=3)
        quotas = [[0, 0] for _ in range(3)]
        for edge in edges:
            weight = rng.randrange(3)
            for axis, vertex in enumerate(edge):
                quotas[axis][vertex] += weight
        if i % 3 == 0:
            quotas[0][0] += 1
        if i % 3 == 1 and quotas[1][0]:
            quotas[1][0] -= 1
            quotas[1][1] += 1
        cases.append((edges, quotas))
    sat = rational_only = replayed = native_count = 0
    individual_flow_checks = 0
    for case, (edges, quotas) in enumerate(cases):
        layout = embed(edges, quotas)
        check_embedding(edges, quotas, layout)
        expected = list(direct_quota(edges, quotas))
        assert all(replay(layout, x + [0]*(3*len(edges))) is not None for x in expected)
        replayed += len(expected)
        integer = joint(layout, True)
        rational = joint(layout, False)
        assert (integer is not None) == bool(expected)
        if integer is not None:
            assert integer[:len(edges)] in expected and replay(layout, integer) is not None
            sat += 1
        if rational is not None:
            assert all(x >= 0 for x in rational)
            assert all(sum(rational[d] for d in group) == q
                       for layer in equations(layout) for group, q in layer)
            rational_only += integer is None
        for i in (0, 1):
            assert flow(layout, i) == (joint(layout, True, (i,)) is not None)
            individual_flow_checks += 1
        if case % 12 == 0:
            native = set()
            for x in native_placements(layout):
                if replay(layout, x) is not None:
                    native.add(tuple(x[:len(edges)]))
                native_count += 1
            assert native == {tuple(x) for x in expected}
    return dict(cases=len(cases), sat=sat, rational_only=rational_only,
                quota_witness_replays=replayed, native_placements=native_count+4,
                individual_flow_checks=individual_flow_checks+2,
                seconds=time.monotonic()-start, z3=z3.get_version_string())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("instance", nargs="?", type=Path)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    if args.selftest:
        print(json.dumps(selftest(), sort_keys=True))
        return
    if args.instance is None:
        parser.error("supply an instance or --selftest")
    data = json.loads(args.instance.read_text())
    if "sigma" in data:
        layout = read_native(data)
    else:
        edges, quotas = data["edges"], data["quotas"]
        layout = embed(edges, quotas)
        check_embedding(edges, quotas, layout)
    integer, rational = joint(layout, True), joint(layout, False)
    # Native replay materializes every station; the hardness proof uses the succinct model.
    witness = None if integer is None else replay(layout, integer)
    if integer is not None:
        assert witness is not None
    print(json.dumps(dict(darts=len(layout[0]), integer=integer, injection=witness,
                          rational=None if rational is None else list(map(str, rational)),
                          individual_flows=[flow(layout, i) for i in (0, 1)]),
                     sort_keys=True))


if __name__ == "__main__":
    main()
