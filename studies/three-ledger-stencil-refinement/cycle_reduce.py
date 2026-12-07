"""Recover the cycle variables when only the original named stencil is supplied."""
from collections import deque
from fractions import Fraction
from math import lcm

import z3

from native_verify import replay, validate_source
from stencil import layer_intervals, valid_scale


class OutOfGuard(ValueError):
    pass


def cycle_equations(stencil):
    validate_source(stencil)
    neighbors = {cell: [] for cell in stencil["cells"]}
    for axis, label_index in (("rows", 0), ("columns", 1)):
        groups = {label: [] for label in stencil[axis]}
        for cell, labels in stencil["cells"].items():
            groups[labels[label_index]].append(cell)
        for label, cells in groups.items():
            if stencil[axis][label] != 1 or len(cells) != 2:
                raise OutOfGuard("the first two ledgers require degree two and quota one")
            a, b = cells
            neighbors[a].append(b)
            neighbors[b].append(a)

    signed_components = {}
    components = 0
    for cell in stencil["cells"]:
        if cell in signed_components:
            continue
        signed_components[cell] = (components, 1)
        queue = deque([cell])
        while queue:
            a = queue.popleft()
            _, sign = signed_components[a]
            expected = (components, -sign)
            for b in neighbors[a]:
                if b not in signed_components:
                    signed_components[b] = expected
                    queue.append(b)
                elif signed_components[b] != expected:
                    raise OutOfGuard("nonalternating row-column component")
        components += 1
    coefficients = {label: [0] * components for label in stencil["bins"]}
    rhs = stencil["bins"].copy()
    for cell, (component, sign) in signed_components.items():
        label = stencil["cells"][cell][2]
        coefficients[label][component] += sign
        rhs[label] -= int(sign < 0)
    equations = [(coefficients[label], rhs[label]) for label in coefficients]
    return components, signed_components, equations


def solve_equalities(n, equations):
    """Eliminate the cycle parameters, retaining explicit box status."""
    matrix = [[Fraction(x) for x in (*row, rhs)] for row, rhs in equations]
    rank = 0
    for column in range(n):
        pivot = next((i for i in range(rank, len(matrix)) if matrix[i][column]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        divisor = matrix[rank][column]
        matrix[rank] = [x / divisor for x in matrix[rank]]
        for i, row in enumerate(matrix):
            if i != rank and row[column]:
                matrix[i] = [x - row[column] * y for x, y in zip(row, matrix[rank])]
        rank += 1
    if any(row[-1] for row in matrix[rank:]):
        return "inconsistent", None
    if rank < n:
        return "free", None
    point = [row[-1] for row in matrix[:rank]]
    if any(not 0 <= coordinate <= 1 for coordinate in point):
        return "outside_box", None
    return "unique", point


class ReducedStencil:
    def __init__(self, stencil):
        self.stencil = stencil
        n, self.components, equations = cycle_equations(stencil)
        self.status, self.point = solve_equalities(n, equations)
        self.factor = lcm(*(x.denominator for x in self.point)) if self.status == "unique" else None
        if self.status == "free":
            self.solver = z3.Solver()
            self.solver.set(timeout=10000)
            self.q = z3.Int("reduced_scale")
            self.variables = [z3.Int(f"component_{i}") for i in range(n)]
            self.solver.add(self.q > 0)
            for var in self.variables:
                self.solver.add(0 <= var, var <= self.q)
            for row, rhs in equations:
                self.solver.add(z3.Sum([a * var for a, var in zip(row, self.variables) if a])
                                == rhs * self.q)

    def query(self, q):
        if not valid_scale(q):
            raise ValueError("invalid scale")
        if self.status == "unique":
            if q % self.factor:
                return None
            values = [int(q * coordinate) for coordinate in self.point]
        elif self.status == "free":
            verdict = self.solver.check(self.q == q)
            if verdict == z3.unsat:
                return None
            if verdict != z3.sat:
                raise RuntimeError(f"reduced SMT returned {self.solver.reason_unknown()}")
            model = self.solver.model()
            values = [model.eval(v, model_completion=True).as_long() for v in self.variables]
        else:
            return None
        counts = {name: values[i] if sign > 0 else q - values[i]
                  for name, (i, sign) in self.components.items()}
        replay(self.stencil, q, counts, intervals=layer_intervals(counts))
        return counts

