"""Exact ordinary controls constructed directly from the three original ledgers."""
from collections import deque
from fractions import Fraction
from itertools import combinations
from math import lcm

import z3

from native_verify import AXES, replay, validate_source


def ledger_groups(stencil):
    groups = {axis: {label: [] for label in stencil[axis]} for axis in AXES}
    for cell, labels in stencil["cells"].items():
        for axis, label in zip(AXES, labels):
            groups[axis][label].append(cell)
    return groups


def pair_flow(stencil, axes, q=1):
    """Edmonds–Karp with cell vertices preserving separate parallel names."""
    validate_source(stencil)
    left, right = axes
    start, end = (3, "source"), (3, "sink")
    adjacency = {start: {}, end: {}}

    def edge(a, b, capacity):
        adjacency.setdefault(a, {})[b] = capacity
        adjacency.setdefault(b, {})[a] = 0

    for label, quota in stencil[left].items():
        edge(start, (0, label), q * quota)
    for label, quota in stencil[right].items():
        edge((1, label), end, q * quota)
    if sum(adjacency[start].values()) != q * sum(stencil[right].values()):
        return None
    for cell, labels in stencil["cells"].items():
        a, b = labels[AXES.index(left)], labels[AXES.index(right)]
        edge((0, a), (2, cell), q)
        edge((2, cell), (1, b), q)
    while True:
        parent = {start: None}
        queue = deque([start])
        while queue and end not in parent:
            a = queue.popleft()
            for b, capacity in adjacency[a].items():
                if capacity and b not in parent:
                    parent[b] = a
                    queue.append(b)
        if end not in parent:
            break
        path = []
        node = end
        while node != start:
            previous = parent[node]
            path.append((previous, node))
            node = previous
        delta = min(adjacency[a][b] for a, b in path)
        for a, b in path:
            adjacency[a][b] -= delta
            adjacency[b][a] += delta
    if any(adjacency[start].values()):
        return None
    counts = {
        cell: q - adjacency[0, labels[AXES.index(left)]][2, cell]
        for cell, labels in stencil["cells"].items()
    }
    replay(stencil, q, counts, axes)
    return counts


def all_pairs(stencil):
    return {"+".join(axes): pair_flow(stencil, axes)
            for axes in combinations(AXES, 2)}


def exact_equalities(stencil):
    """Sparse rational elimination. A free system is reported without a box claim."""
    validate_source(stencil)
    names = list(stencil["cells"])
    index = {name: i for i, name in enumerate(names)}
    groups = ledger_groups(stencil)
    basis = {}
    rhs_index = len(names)
    for axis in AXES:
        for label, members in groups[axis].items():
            row = {index[cell]: Fraction(1) for cell in members}
            rhs = stencil[axis][label]
            if rhs:
                row[rhs_index] = Fraction(rhs)
            while row:
                pivot = min(row)
                if pivot == rhs_index:
                    return "inconsistent", None
                if pivot not in basis:
                    coeff = row[pivot]
                    basis[pivot] = {j: value / coeff for j, value in row.items()}
                    break
                multiple = row[pivot]
                for j, value in basis[pivot].items():
                    new = row.get(j, 0) - multiple * value
                    if new:
                        row[j] = new
                    else:
                        row.pop(j, None)
    if len(basis) < len(names):
        return "free", None
    values = {}
    for pivot in sorted(basis, reverse=True):
        row = basis[pivot]
        value = row.get(rhs_index, Fraction(0))
        values[pivot] = value - sum(
            coefficient * values[j]
            for j, coefficient in row.items() if pivot < j < rhs_index
        )
    if any(not 0 <= value <= 1 for value in values.values()):
        return "outside_box", None
    return "unique", {name: values[i] for i, name in enumerate(names)}


def scale_factor(values):
    return lcm(*(value.denominator for value in values.values()))


class WarmNative:
    def __init__(self, stencil):
        validate_source(stencil)
        self.stencil = stencil
        self.solver = z3.Solver()
        self.solver.set(timeout=10000)
        self.scale = z3.Int("scale")
        self.variables = {cell: z3.Int(f"cell_{i}")
                          for i, cell in enumerate(stencil["cells"])}
        self.solver.add(self.scale > 0)
        for var in self.variables.values():
            self.solver.add(var >= 0, var <= self.scale)
        for axis, groups in ledger_groups(stencil).items():
            for label, cells in groups.items():
                self.solver.add(
                    z3.Sum([self.variables[cell] for cell in cells])
                    == self.scale * stencil[axis][label]
                )

    def query(self, q):
        result = self.solver.check(self.scale == q)
        if result == z3.unsat:
            return None
        if result != z3.sat:
            raise RuntimeError(f"native SMT returned {self.solver.reason_unknown()}")
        model = self.solver.model()
        counts = {cell: model.eval(var, model_completion=True).as_long()
                  for cell, var in self.variables.items()}
        replay(self.stencil, q, counts)
        return counts

