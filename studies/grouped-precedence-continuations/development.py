"""Development audit of original precedence arcs and exact continuation rows."""

from collections import defaultdict, deque
from itertools import product
import json


def native_records(stage_routes):
    fixed = [(f"s{len(stage_routes)}", "s0")]
    controlled = []
    vertices = {f"s{stage}" for stage in range(len(stage_routes) + 1)}
    for stage, routes in enumerate(stage_routes):
        for route_index, route in enumerate(routes):
            current = f"s{stage}"
            for step, (bit, required) in enumerate(route):
                first = f"left-{stage}-{route_index}-{step}"
                second = f"right-{stage}-{route_index}-{step}"
                vertices.update((first, second))
                fixed.append((current, first))
                controlled.append((first, second, bit, required))
                current = second
            fixed.append((current, f"s{stage + 1}"))
    return vertices, fixed, controlled


def topological_order(vertices, arcs):
    adjacency = defaultdict(list)
    incoming = dict.fromkeys(vertices, 0)
    for source, target in arcs:
        incoming[target] += 1
        adjacency[source].append(target)
    frontier = deque(sorted(vertex for vertex, count in incoming.items() if not count))
    finished = []
    while frontier:
        source = frontier.popleft()
        finished.append(source)
        for target in sorted(adjacency[source]):
            incoming[target] -= 1
            if incoming[target] == 0:
                frontier.append(target)
    return finished if len(finished) == len(vertices) else None


def exact_native(stage_routes, baseline):
    bounds = {}
    candidates = []
    vertices, fixed, controlled = native_records(stage_routes)
    labels = sorted(baseline)
    for values in product((0, 1), repeat=len(labels)):
        setting = dict(zip(labels, values))
        decisions = [(left, right) if setting[bit] == required else (right, left)
                     for left, right, bit, required in controlled]
        order = topological_order(vertices, fixed + decisions)
        bounds["".join(map(str, values))] = order is None
        if order is None:
            candidates.append(sum(baseline[bit] != setting[bit] for bit in labels))
    return {"minimum": min(candidates, default=None), "settings": bounds}


def formula_stages(clauses):
    variables = sorted({abs(literal) for clause in clauses for literal in clause})
    by_var = {var: [[], []] for var in variables}
    final_stages = []
    for column, clause in enumerate(clauses):
        choices = []
        for index, literal in enumerate(clause):
            bit = f"clause-{column}-entry-{index}"
            by_var[abs(literal)][int(literal < 0)].append((bit, 1))
            choices.append([(bit, 0)])
        final_stages.append(choices)
    return [by_var[var] for var in variables] + final_stages


def matrix_rank(rows, modulus):
    data = [row.copy() for row in rows]
    rank = 0
    for column in range(len(data[0])):
        pivot = next((index for index in range(rank, len(data)) if data[index][column] % modulus), None)
        if pivot is None:
            continue
        data[rank], data[pivot] = data[pivot], data[rank]
        inverse = pow(data[rank][column], -1, modulus)
        for index in range(rank + 1, len(data)):
            coefficient = data[index][column] * inverse
            if coefficient:
                data[index] = [(left - coefficient * right) % modulus
                               for left, right in zip(data[index], data[rank])]
        rank += 1
    return rank


if __name__ == "__main__":
    cases = {
        "one-switch": exact_native([[[("x", 1)], [("y", 1)]], [[("x", 0)]]], {"x": 0, "y": 0}),
        "unrealizable-union-path": exact_native([[[("x", 1)]], [[("x", 0)]]], {"x": 0}),
        "one-stage-opposites": exact_native([[[("x", 1), ("x", 0)], [("y", 1)]]], {"x": 1, "y": 0}),
        "duplicate-looking-records": exact_native([[[], []], [[("x", 1)], [("x", 0)]]], {"x": 0}),
    }
    assert [case["minimum"] for case in cases.values()] == [1, None, 1, 0]
    for label, formula, desired in [("contradiction", [(1, 1, 1), (-1, -1, -1)], False),
                                    ("satisfiable", [(1, -2, 3), (-1, 2, -3), (1, 2, 3)], True)]:
        routes = formula_stages(formula)
        controls = {bit: 0 for stage in routes for route in stage for bit, _ in route}
        check = exact_native(routes, controls)
        assert (check["minimum"] is not None) == desired
        cases[label] = {"minimum": check["minimum"], "settings_checked": len(check["settings"])}
    for width in (1, 3, 5):
        matrix = [[int(not (left & right)) for right in range(1 << width)] for left in range(1 << width)]
        assert len({tuple(row) for row in matrix}) == matrix_rank(matrix, 2) == matrix_rank(matrix, 3) == 1 << width
        cases[f"continuation-{width}"] = {"rows": len(matrix), "rank_f2": len(matrix), "rank_f3": len(matrix)}
    print(json.dumps(cases,indent=2))
