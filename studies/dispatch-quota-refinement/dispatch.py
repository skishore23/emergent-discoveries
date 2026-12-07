"""Exact bounded dispatch and universal refinement for two arc counters."""

import itertools
import json
import math
import re
import sys
from fractions import Fraction


LIMITS = {"input_bytes": 65536, "vertices": 32, "arcs": 16, "integer_bits": 128,
          "lp_bound_choices": 150000, "native_free_assignments": 200000}


class Refused(ValueError):
    """A declared finite-work limit was exceeded."""


def integer(value):
    if type(value) is not int:
        raise ValueError("expected integer")
    if value.bit_length() > LIMITS["integer_bits"]:
        raise Refused("integer_bits")
    return value


def rational(value):
    if type(value) is int:
        return Fraction(integer(value))
    if not isinstance(value, str) or not re.fullmatch(r"[+-]?[0-9]+(/[0-9]+)?", value):
        raise ValueError("expected exact integer or numerator/denominator cost")
    if len(value) > 81:
        raise Refused("integer_bits")
    parts = [integer(int(part)) for part in value.split("/")]
    if len(parts) == 2 and parts[1] == 0:
        raise ValueError("zero cost denominator")
    return Fraction(*parts)


def vector(value, size, convert=integer):
    if not isinstance(value, list) or len(value) != size:
        raise ValueError(f"expected a list of length {size}")
    return [convert(entry) for entry in value]


def parse(request):
    if not isinstance(request, dict) or not {"vertices", "arcs"} <= request.keys():
        raise ValueError("expected vertices and arcs")
    if request.keys() - {"vertices", "arcs", "instance"}:
        raise ValueError("unknown request field")
    n = integer(request["vertices"])
    if n < 0:
        raise ValueError("negative vertex count")
    if n > LIMITS["vertices"]:
        raise Refused("vertices")
    if not isinstance(request["arcs"], list):
        raise ValueError("arcs must be a list")
    m = len(request["arcs"])
    if m > LIMITS["arcs"]:
        raise Refused("arcs")
    arcs = [vector(record, 4) for record in request["arcs"]]
    for tail, head, first, second in arcs:
        if not (0 <= tail < n and 0 <= head < n and first in (0, 1) and second in (0, 1)):
            raise ValueError("invalid endpoint or binary mark")
    if "instance" not in request:
        return n, arcs, None
    instance = request["instance"]
    if not isinstance(instance, dict) or instance.keys() != {"lower", "upper", "balance", "quota", "cost"}:
        raise ValueError("expected lower, upper, balance, quota and cost")
    lower = vector(instance["lower"], m)
    upper = vector(instance["upper"], m)
    if any(low > high for low, high in zip(lower, upper)):
        raise ValueError("inverted arc bounds")
    return n, arcs, (
        lower, upper, vector(instance["balance"], n), vector(instance["quota"], 2),
        vector(instance["cost"], m, rational),
    )


def cycle_basis(n, arcs, support):
    """Build signed fundamental cycles. Return None for nullity above two."""
    root = list(range(n))
    forest = [[] for _ in range(n)]
    chords = []

    def component(vertex):
        while root[vertex] != vertex:
            vertex = root[vertex]
        return vertex

    for edge in support:
        tail, head, _, _ = arcs[edge]
        left, right = component(tail), component(head)
        if left == right:
            chords.append(edge)
            if len(chords) > 2:
                return None
        else:
            root[left] = right
            forest[tail].append((head, edge, 1))
            forest[head].append((tail, edge, -1))
    basis = []
    for edge in chords:
        tail, head, _, _ = arcs[edge]
        pending = [(head, -1, [(edge, 1)])]
        while pending:
            vertex, previous, path = pending.pop()
            if vertex == tail:
                basis.append(sorted(path))
                break
            for neighbor, tree_edge, sign in forest[vertex]:
                if neighbor != previous:
                    pending.append((neighbor, vertex, path + [(tree_edge, sign)]))
    return basis


def structure(n, arcs):
    joint = 1
    individual = [1, 1]
    certificates = {}
    for mask in range(1, 1 << len(arcs)):
        support = [edge for edge in range(len(arcs)) if mask & (1 << edge)]
        basis = cycle_basis(n, arcs, support)
        if not basis:
            continue
        scores = [
            [sum(sign * arcs[edge][mark] for edge, sign in cycle) for mark in (2, 3)]
            for cycle in basis
        ]
        determinant = None
        if len(basis) == 1:
            for index, score in enumerate(scores[0]):
                if score:
                    individual[index] = math.lcm(individual[index], abs(score))
            exponent = math.gcd(*scores[0])
        else:
            (a, b), (c, d) = scores
            determinant = a * d - b * c
            if determinant == 0:
                continue
            exponent = abs(determinant) // math.gcd(a, b, c, d)
        if exponent <= 1:
            continue
        joint = math.lcm(joint, exponent)
        if exponent not in certificates:
            certificates[exponent] = {
                "support": support, "cycles": basis, "scores": scores,
                "determinant": determinant, "exponent": exponent,
            }
    return {"D": joint, "individual_D": individual,
            "obstructions": [certificates[key] for key in sorted(certificates)]}


def affine(rows, width):
    """Solve exact equations, with directions indexed by the free coordinates."""
    rows = [[Fraction(value) for value in row] for row in rows]
    pivots = []
    for col in range(width):
        active = len(pivots)
        pivot = next((index for index in range(active, len(rows)) if rows[index][col]), None)
        if pivot is None:
            continue
        rows[active], rows[pivot] = rows[pivot], rows[active]
        lead = rows[active][col]
        rows[active] = [value / lead for value in rows[active]]
        for index, row in enumerate(rows):
            if index != active and row[col]:
                scale = row[col]
                rows[index] = [value - scale * entry for value, entry in zip(row, rows[active])]
        pivots.append(col)
    if any(row[-1] for row in rows[len(pivots):]):
        return None
    free = [col for col in range(width) if col not in pivots]
    base = [Fraction(0)] * width
    for index, col in enumerate(pivots):
        base[col] = rows[index][-1]
    directions = []
    for col in free:
        direction = [Fraction(0)] * width
        direction[col] = Fraction(1)
        for index, pivot in enumerate(pivots):
            direction[pivot] = -rows[index][col]
        directions.append(direction)
    return base, directions, free


def dot(first, second):
    return sum((x * y for x, y in zip(first, second)), Fraction(0))


def optimize(n, arcs, data, refinement):
    lower, upper, balance, quota, price = data
    m = len(arcs)
    rows = [[0] * m + [target] for target in balance + quota]
    for index, (tail, head, first, second) in enumerate(arcs):
        rows[tail][index] -= 1
        rows[head][index] += 1
        rows[n][index] = first
        rows[n + 1][index] = second
    variable = []
    for index, (low, high) in enumerate(zip(lower, upper)):
        if low == high:
            fixed = [0] * m + [low]
            fixed[index] = 1
            rows.append(fixed)
        else:
            variable.append(index)
    empty = {"original": None, "refined": None, "relaxed_optimum": None}
    parameterization = affine(rows, m)
    if parameterization is None:
        return empty
    base, directions, free = parameterization
    coefficients = list(zip(*directions)) if directions else [()] * m
    dimension = len(free)
    if math.comb(len(variable), dimension) * (1 << dimension) > LIMITS["lp_bound_choices"]:
        raise Refused("lp_bound_choices")

    def lift(parameters):
        return tuple(origin + dot(row, parameters) for origin, row in zip(base, coefficients))

    def accepts(values):
        return all(low <= value <= high for low, value, high in zip(lower, values, upper))

    relaxed = None
    bounds = list(zip(lower, upper))
    for active in itertools.combinations(variable, dimension):
        for sides in itertools.product((0, 1), repeat=dimension):
            tight = [
                list(coefficients[index]) + [bounds[index][side] - base[index]]
                for index, side in zip(active, sides)
            ]
            solution = affine(tight, dimension)
            if solution is None or solution[2]:
                continue
            values = lift(solution[0])
            if accepts(values):
                candidate = dot(price, values), values
                if relaxed is None or candidate < relaxed:
                    relaxed = candidate
    if relaxed is None:
        return empty

    relaxed_cost, relaxed_vector = relaxed
    refined_vector = [value * refinement for value in relaxed_vector]
    if any(value.denominator != 1 for value in refined_vector):
        raise ArithmeticError("refinement failed to lift an LP vertex")
    original = relaxed
    if any(value.denominator != 1 for value in relaxed_vector):
        if math.prod(upper[index] - lower[index] + 1 for index in free) > LIMITS["native_free_assignments"]:
            raise Refused("native_free_assignments")
        original = None
        ranges = [range(lower[index], upper[index] + 1) for index in free]
        for parameters in itertools.product(*ranges):
            values = lift(parameters)
            if accepts(values) and all(value.denominator == 1 for value in values):
                candidate = dot(price, values), values
                if original is None or candidate < original:
                    original = candidate
    return {
        "original": None if original is None else {
            "cost": str(original[0]), "flow": [int(value) for value in original[1]],
        },
        "refined": {"cost": str(relaxed_cost), "flow": [int(value) for value in refined_vector]},
        "relaxed_optimum": str(relaxed_cost),
    }


def solve(request):
    n, arcs, instance = parse(request)
    result = structure(n, arcs)
    if instance is not None:
        result["optimization"] = optimize(n, arcs, instance, result["D"])
    return {"status": "ok", **result}


def unique_object(pairs):
    result = {}
    for name, value in pairs:
        if name in result:
            raise ValueError("duplicate JSON field")
        result[name] = value
    return result


def main():
    try:
        content = sys.stdin.buffer.read(LIMITS["input_bytes"] + 1)
        if len(content) > LIMITS["input_bytes"]:
            raise Refused("input_bytes")
        result = solve(json.loads(content, object_pairs_hook=unique_object))
    except Refused as failure:
        result = {"status": "refused", "reason": str(failure)}
    except (ValueError, RecursionError) as failure:
        result = {"status": "invalid", "reason": str(failure)}
    print(json.dumps(result, sort_keys=True, allow_nan=False))
    return 0 if result["status"] == "ok" else 2


if __name__ == "__main__":
    sys.exit(main())
