"""Original-domain verification for named bounded dispatch with two quotas."""

from fractions import Fraction
from itertools import combinations, product
from math import lcm

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

import z3


def native_rows(vertices, arcs):
    rows = [[int(head == v) - int(tail == v) for tail, head, _, _ in arcs]
            for v in range(vertices)]
    rows.extend([[arc[k] for arc in arcs] for k in (2, 3)])
    return rows


def smith_profile(vertices, arcs):
    rows = native_rows(vertices, arcs)
    column_indexes = range(len(arcs))
    profiles = {}
    for name, matrix in (("first", rows[:-1]),
                         ("second", rows[:-2] + [rows[-1]]),
                         ("joint", rows)):
        exponents = {}
        for width in range(1, min(len(matrix), len(arcs)) + 1):
            for indexes in combinations(column_indexes, width):
                block = Matrix([[row[i] for i in indexes] for row in matrix])
                smith = smith_normal_form(block, domain=ZZ)
                exponent = abs(int(smith[width - 1, width - 1]))
                if exponent and exponent not in exponents:
                    exponents[exponent] = list(indexes)
        profiles[name] = {"D": lcm(*exponents), "by_exponent": exponents}
    return profiles


def verify_native(task, vector, refined_by=1):
    arcs = task["arcs"]
    case = task["instance"]
    if len(vector) != len(arcs):
        raise AssertionError("Wrong number of named arcs")
    assert all((x * refined_by).denominator == 1 for x in vector)
    assert all(l <= x <= u for l, u, x in zip(case["lower"], case["upper"], vector, strict=True))
    rhs = [*case["balance"], *case["quota"]]
    rows = native_rows(task["vertices"], arcs)
    assert all(sum(a * x for a, x in zip(row, vector, strict=True)) == b
               for row, b in zip(rows, rhs, strict=True))
    return sum((Fraction(cost) * x for cost, x in zip(case["cost"], vector, strict=True)),
               start=Fraction())


def direct_integer(task):
    arcs = task["arcs"]
    case = task["instance"]
    rows = native_rows(task["vertices"], arcs)
    rhs = [*case["balance"], *case["quota"]]
    weights = [Fraction(cost) for cost in case["cost"]]
    best = None
    valid = 0
    for vector in product(*(range(l, u+1) for l, u in
                            zip(case["lower"], case["upper"], strict=True))):
        if any(sum(a * x for a, x in zip(row, vector, strict=True)) != b
               for row, b in zip(rows, rhs, strict=True)):
            continue
        valid += 1
        price = sum((w * x for w, x in zip(weights, vector, strict=True)), start=Fraction())
        if best is None or (price, vector) < best:
            best = price, vector
    return {"objective": str(best[0]) if best is not None else None,
            "witness": best[1] if best is not None else None, "valid_dispatches": valid}


def exact_z3(task, variable_type):
    case = task["instance"]
    rows = native_rows(task["vertices"], task["arcs"])
    rhs = [*case["balance"], *case["quota"]]
    variables = [variable_type(f"arc-{i}") for i, _ in enumerate(task["arcs"])]
    opt = z3.Optimize()
    opt.set(timeout=8000)
    for x, lower, upper in zip(variables, case["lower"], case["upper"], strict=True):
        opt.add(lower <= x, x <= upper)
    for row, b in zip(rows, rhs, strict=True):
        opt.add(sum((c * x for c, x in zip(row, variables, strict=True)), z3.IntVal(0)) == b)
    objective = sum((z3.RealVal(str(Fraction(w))) * x for w, x in
                     zip(case["cost"], variables, strict=True)), z3.RealVal(0))
    price = opt.minimize(objective)
    state = opt.check()
    if state == z3.unsat:
        return {"objective": None, "witness": None}
    if state != z3.sat:
        raise AssertionError(f"Exact optimization unknown: {opt.reason_unknown()}")
    model = opt.model()
    value = Fraction(str(opt.lower(price)))
    witness = [Fraction(str(model.eval(x))) for x in variables]
    return {"objective": str(value), "witness": list(map(str, witness))}


def independent_columns(rows):
    """Express a consistent RHS in the given columns, returning None otherwise."""
    if not rows or not rows[0]:
        return lambda rhs: () if not any(rhs) else None
    width = len(rows[0])
    height = len(rows)
    transformed = [[*map(Fraction, row), *(Fraction(i == j) for j in range(height))]
                   for i, row in enumerate(rows)]
    for column in range(width):
        pivot = next((i for i in range(column, height) if transformed[i][column]), None)
        if pivot is None:
            return None
        transformed[column], transformed[pivot] = transformed[pivot], transformed[column]
        row = [x / transformed[column][column] for x in transformed[column]]
        transformed[column] = row
        for i in range(height):
            if i != column and (rate := transformed[i][column]):
                transformed[i] = [x - rate * y for x, y in zip(transformed[i], row, strict=True)]
    def solve(rhs):
        target = [sum(a * b for a, b in zip(row[width:], rhs, strict=True)) for row in transformed]
        return None if any(target[width:]) else target[:width]
    return solve


def direct_relaxation(task):
    """Enumerate original bound faces and recover all original rational vertices."""
    rows = native_rows(task["vertices"], task["arcs"])
    case = task["instance"]
    lower, upper = case["lower"], case["upper"]
    weights = tuple(map(Fraction, case["cost"]))
    rhs = [*case["balance"], *case["quota"]]
    movable = [j for j, (a, b) in enumerate(zip(lower, upper, strict=True)) if a < b]
    vertices = set()
    for width in range(min(len(rows), len(movable)) + 1):
        for free in combinations(movable, width):
            fixed = [j for j in range(len(lower)) if j not in free]
            solve = independent_columns([[row[j] for j in free] for row in rows])
            if solve is None:
                continue
            for bound in product(*(sorted({lower[j], upper[j]}) for j in fixed)):
                remainder = [b - sum(row[j] * x for j, x in zip(fixed, bound, strict=True))
                             for row, b in zip(rows, rhs, strict=True)]
                values = solve(remainder)
                if values is None or any(not lower[j] <= x <= upper[j]
                                         for j, x in zip(free, values, strict=True)):
                    continue
                vector = [Fraction()] * len(lower)
                for j, x in zip(fixed, bound, strict=True):
                    vector[j] = Fraction(x)
                for j, x in zip(free, values, strict=True):
                    vector[j] = x
                vertices.add(tuple(vector))
    minimum = min(((sum(x * w for x, w in zip(v, weights, strict=True)), v)
                   for v in vertices), default=None)
    denominator = lcm(*(x.denominator for vertex in vertices for x in vertex))
    return {"objective": str(minimum[0]) if minimum else None,
            "witness": list(map(str, minimum[1])) if minimum else None,
            "vertices": len(vertices), "vertex_denominator": denominator}
