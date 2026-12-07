"""Exact bounded reference solver for ranked shipment endpoint policies."""

import itertools
import json
import math
import re
import sys
from fractions import Fraction


LIMITS = {
    "input_bytes": 65536,
    "nodes": 24,
    "lanes": 16,
    "input_bits": 96,
    "forest_trials": 200000,
    "vertices": 256,
    "face_trials": 100000,
    "scenarios": 10000,
    "weighted_rows": 256,
    "rank_work": 24000000,
}


class Refusal(ValueError):
    """An invalid input or an instance outside the registered scope."""


def require(condition, reason):
    if not condition:
        raise Refusal(reason)


def integer(value, minimum=0):
    require(
        type(value) is int and value >= minimum
        and value.bit_length() <= LIMITS["input_bits"],
        "integer",
    )
    return value


def price(value):
    require(type(value) in (int, str, Fraction), "price")
    if type(value) is str:
        require(
            len(value) <= 100 and re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", value),
            "price",
        )
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise Refusal("price") from error
    require(
        max(result.numerator.bit_length(), result.denominator.bit_length())
        <= LIMITS["input_bits"],
        "price",
    )
    return result


def incidence_graph(lanes, count):
    adjacent = [[] for _ in range(count)]
    for index, (tail, head, _) in enumerate(lanes):
        adjacent[tail].append((head, index, -1))
        adjacent[head].append((tail, index, 1))
    return adjacent


def forest_rank(graph, allowed):
    seen = set()
    rank = 0
    for root in range(len(graph)):
        if root in seen:
            continue
        seen.add(root)
        stack = [root]
        while stack:
            for neighbor, index, _ in graph[stack.pop()]:
                if index in allowed and neighbor not in seen:
                    seen.add(neighbor)
                    stack.append(neighbor)
                    rank += 1
    return rank


def forest_order(graph, allowed):
    """Return directions for leaf elimination, or None if there is a cycle."""
    seen = set()
    order = []
    roots = []
    for root in range(len(graph)):
        if root in seen:
            continue
        roots.append(root)
        seen.add(root)
        stack = [(root, None)]
        while stack:
            node, parent_edge = stack.pop()
            for neighbor, index, sign in graph[node]:
                if index == parent_edge or index not in allowed:
                    continue
                if neighbor in seen:
                    return None
                seen.add(neighbor)
                order.append((neighbor, node, index, -sign))
                stack.append((neighbor, index))
    return order[::-1], roots


def vertices_of(lanes, graph, balance):
    positive = {i for i, (_, _, capacity) in enumerate(lanes) if capacity}
    rank = forest_rank(graph, positive)
    trials = math.comb(len(positive), rank) * 2 ** (len(positive) - rank)
    require(trials <= LIMITS["forest_trials"], "forest_trials")
    vertices = set()
    for tree in itertools.combinations(sorted(positive), rank):
        traversal = forest_order(graph, set(tree))
        if traversal is None:
            continue
        order, roots = traversal
        chords = sorted(positive.difference(tree))
        for flags in itertools.product((0, 1), repeat=len(chords)):
            residual = balance.copy()
            point = [0] * len(lanes)
            for index, flag in zip(chords, flags):
                tail, head, capacity = lanes[index]
                point[index] = flag * capacity
                residual[tail] += point[index]
                residual[head] -= point[index]
            for node, parent, index, sign in order:
                point[index] = sign * residual[node]
                if not 0 <= point[index] <= lanes[index][2]:
                    break
                residual[parent] += residual[node]
            else:
                if all(residual[root] == 0 for root in roots):
                    vertices.add(tuple(point))
                    require(len(vertices) <= LIMITS["vertices"], "vertices")
    return sorted(vertices)


def query_count(m, k):
    return sum(math.comb(2 * m, size) for size in range(k + 1))


def clause_mask(vertices, lane, target):
    return sum(1 << i for i, point in enumerate(vertices) if point[lane] == target)


def moving_lanes(vertices, mask):
    points = [point for i, point in enumerate(vertices) if mask & (1 << i)]
    return {
        lane for lane, values in enumerate(zip(*points))
        if min(values) != max(values)
    }


def face_data(vertices, lanes, graph):
    full = (1 << len(vertices)) - 1
    moving = moving_lanes(vertices, full)
    dimension = len(moving) - forest_rank(graph, moving)
    facets = {}
    clauses = []
    for lane, (_, _, capacity) in enumerate(lanes):
        for side, target in enumerate((0, capacity)):
            mask = clause_mask(vertices, lane, target)
            if mask in (0, full):
                clauses.append((mask, None))
                continue
            if mask not in facets:
                varying = moving_lanes(vertices, mask)
                dim = len(varying) - forest_rank(graph, varying)
                require(dim == dimension - 1, "nonfacet")
                facets[mask] = (len(facets), (lane, side))
            clauses.append((mask, facets[mask][0]))
    incident = [
        frozenset(index for mask, (index, _) in facets.items() if mask & (1 << i))
        for i in range(len(vertices))
    ]
    require(all(len(row) == dimension for row in incident), "nonsimple")
    require(len(vertices) * 2 ** dimension <= LIMITS["face_trials"], "face_trials")
    faces = [set() for _ in range(dimension + 1)]
    for row in incident:
        ordered = sorted(row)
        for size, supports in enumerate(faces):
            supports.update(itertools.combinations(ordered, size))
    f = list(map(len, faces))
    h = [
        sum(
            (-1) ** (degree - j) * math.comb(dimension - j, degree - j) * f[j]
            for j in range(degree + 1)
        )
        for degree in range(dimension + 1)
    ]
    return dimension, moving, list(facets.values()), clauses, incident, f, h


def exposure(order, incident, dimension, facet_labels):
    earlier = set()
    result = [None] * len(incident)
    for vertex in order:
        blocked = set()
        for neighbor in earlier:
            distinct = incident[vertex] - incident[neighbor]
            if len(distinct) == 1 and dimension:
                blocked.update(distinct)
        result[vertex] = [facet_labels[i] for i in sorted(blocked)]
        earlier.add(vertex)
    return result


def circulation_rows(lanes, graph, moving):
    """Use one integer circulation per chord in the relative lane graph."""
    forest = set()
    chords = []
    for index in sorted(moving):
        if forest_order(graph, forest | {index}) is None:
            chords.append(index)
        else:
            forest.add(index)
    order, roots = forest_order(graph, forest)
    rows = []
    for index in chords:
        tail, head, _ = lanes[index]
        values = [0] * len(lanes)
        values[index] = 1
        residual = [0] * len(graph)
        residual[tail] = 1
        residual[head] = -1
        for node, parent, lane, sign in order:
            values[lane] = sign * residual[node]
            residual[parent] += residual[node]
        assert all(residual[root] == 0 for root in roots)
        rows.append(values)
    return rows


def square_solve(matrix, target):
    size = len(target)
    rows = [
        [Fraction(entry) for entry in row] + [Fraction(value)]
        for row, value in zip(matrix, target)
    ]
    for column in range(size):
        pivot = next(i for i in range(column, size) if rows[i][column])
        rows[pivot], rows[column] = rows[column], rows[pivot]
        unit = rows[column][column]
        rows[column] = [value / unit for value in rows[column]]
        for i, row in enumerate(rows):
            if i != column and row[column]:
                multiplier = row[column]
                rows[i] = [a - multiplier * b for a, b in zip(row, rows[column])]
    return [row[-1] for row in rows]


def support_points(lanes, graph, moving, incident, facet_labels, dimension):
    normals = circulation_rows(lanes, graph, moving)
    assert len(normals) == dimension
    base = 2 * math.factorial(max(0, dimension - 1)) + 2
    target = [base ** i for i in range(dimension)]
    points = []
    for facets in incident:
        ordered = sorted(facets)
        indices = [facet_labels[i][0] for i in ordered]
        matrix = [[row[i] for i in indices] for row in normals]
        values = square_solve(matrix, target)
        assert all(value and value.denominator == 1 for value in values)
        points.append(dict(zip(ordered, map(int, values))))
    return points


def weighted_retention(rows, points, basis):
    require(len(rows) * len(basis) ** 2 <= LIMITS["rank_work"], "rank_work")
    pivots = {}
    kept = []
    for vertex, identifier in rows:
        point = points[vertex]
        values = [
            Fraction(math.prod(point.get(facet, 0) for facet in support))
            for support in basis
        ]
        for column, pivot in sorted(pivots.items()):
            if values[column]:
                factor = values[column]
                values = [a - factor * b for a, b in zip(values, pivot)]
        first = next((i for i, value in enumerate(values) if value), None)
        if first is not None:
            scale = values[first]
            pivots[first] = [value / scale for value in values]
            kept.append((vertex, identifier))
    return kept


def first_id(rows, mask):
    return next((identifier for i, identifier in rows if mask & (1 << i)), None)


def parse(data):
    allowed = {"supply", "demand", "lanes", "k", "cost", "costs", "weighted"}
    require(type(data) is dict and set(data) <= allowed, "input")
    require({"supply", "demand", "lanes", "k"} <= set(data), "input")
    supply, demand, raw_lanes = (data[key] for key in ("supply", "demand", "lanes"))
    require(all(type(row) is list for row in (supply, demand, raw_lanes)), "input")
    require(len(supply) + len(demand) <= LIMITS["nodes"], "nodes")
    require(len(raw_lanes) <= LIMITS["lanes"], "lanes")
    balance = [-integer(value) for value in supply] + [integer(value) for value in demand]
    lanes = []
    for lane in raw_lanes:
        require(type(lane) is list and len(lane) == 3, "lane")
        left, right, cap = map(integer, lane)
        require(left < len(supply) and right < len(demand), "endpoint")
        lanes.append((left, len(supply) + right, cap))
    k = integer(data["k"])
    require(not {"cost", "costs"} <= set(data), "cost")
    costs = data.get("costs", data.get("cost", [0] * len(lanes)))
    require(type(costs) is list and len(costs) == len(lanes), "cost")
    costs = list(map(price, costs))
    weighted = data.get("weighted", [])
    require(type(weighted) is list and len(weighted) <= LIMITS["weighted_rows"], "weighted")
    rows = []
    identifiers = set()
    for i, row in enumerate(weighted):
        require(type(row) is dict and set(row) == {"id", "vector", "weight"}, "weighted")
        identifier = row["id"]
        require(type(identifier) in (str, int), "id")
        if type(identifier) is int:
            require(identifier.bit_length() <= LIMITS["input_bits"], "id")
        else:
            require(len(identifier) <= 128, "id")
        require(identifier not in identifiers, "duplicate_id")
        identifiers.add(identifier)
        vector = row["vector"]
        require(type(vector) is list and len(vector) == len(lanes), "vector")
        rows.append((price(row["weight"]), i, tuple(map(integer, vector)), identifier))
    return lanes, balance, min(k, 2 * len(lanes)), costs, sorted(rows)


def solve(data):
    lanes, balance, k, costs, weighted = parse(data)
    count = query_count(len(lanes), k)
    require(count <= LIMITS["scenarios"], "scenarios")
    graph = incidence_graph(lanes, len(balance))
    vertices = vertices_of(lanes, graph, balance) if sum(balance) == 0 else []
    if not vertices:
        require(not weighted, "not_extreme")
        return {"status": "infeasible"}
    position = {vertex: i for i, vertex in enumerate(vertices)}
    require(all(vector in position for _, _, vector, _ in weighted), "not_extreme")
    ranked = [(position[vector], identifier) for _, _, vector, identifier in weighted]
    dimension, moving, facets, clauses, incident, f, h = face_data(vertices, lanes, graph)
    capacity = sum(h[:k + 1])
    facet_labels = [label for _, label in facets]
    face_ids = {label: i for i, label in enumerate(facet_labels)}
    objective = [sum(c * value for c, value in zip(costs, point)) for point in vertices]
    order = sorted(range(len(vertices)), key=lambda i: (objective[i], vertices[i]))
    certificates = exposure(order, incident, dimension, facet_labels)
    histogram = [sum(len(cert) == j for cert in certificates) for j in range(dimension + 1)]
    assert histogram == h
    basis = [
        [face_ids[label] for label in certificates[i]]
        for i in order if len(certificates[i]) <= k
    ]
    if ranked:
        points = support_points(lanes, graph, moving, incident, facet_labels, dimension)
        kept = weighted_retention(ranked, points, basis)
    else:
        kept = []
    full = (1 << len(vertices)) - 1
    scenarios = []
    minimum_seen = {}
    for size in range(k + 1):
        for choice in itertools.combinations(range(len(clauses)), size):
            mask = full
            for clause in choice:
                mask &= clauses[clause][0]
            winner = next((i for i in order if mask & (1 << i)), None)
            row = {"requirements": [divmod(clause, 2) for clause in choice], "winner": winner}
            if winner is not None:
                minimum_seen.setdefault(winner, size)
            if "weighted" in data:
                row["weighted_winner"] = first_id(ranked, mask)
                assert row["weighted_winner"] == first_id(kept, mask)
            scenarios.append(row)
    expected = {i: len(cert) for i, cert in enumerate(certificates) if len(cert) <= k}
    assert minimum_seen == expected and len(minimum_seen) == capacity
    assert len(kept) <= capacity
    answer = {
        "status": "ok",
        "dimension": dimension,
        "f": f,
        "h": h,
        "capacity": capacity,
        "facets": facet_labels,
        "vertices": [
            {"vector": point, "cost": str(objective[i]), "exposure": certificates[i]}
            for i, point in enumerate(vertices)
        ],
        "scenarios": scenarios,
    }
    if "weighted" in data:
        answer["retained"] = [identifier for _, identifier in kept]
    return answer


def json_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate_key")
        result[key] = value
    return result


def json_decimal(value):
    require(len(value) <= 100, "price")
    _, marker, exponent = value.lower().partition("e")
    require(not marker or abs(int(exponent)) <= 100, "price")
    return Fraction(value)


def main():
    try:
        raw = sys.stdin.buffer.read(LIMITS["input_bytes"] + 1)
        require(len(raw) <= LIMITS["input_bytes"], "input_bytes")
        data = json.loads(raw, object_pairs_hook=json_object, parse_float=json_decimal)
        answer = solve(data)
    except Refusal as error:
        answer = {"status": "refused", "reason": str(error)}
    except (ValueError, RecursionError):
        answer = {"status": "refused", "reason": "json"}
    print(json.dumps(answer, separators=(",", ":"), ensure_ascii=True))


if __name__ == "__main__":
    main()
