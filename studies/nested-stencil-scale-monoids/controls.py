"""Full original SMT and ordinary exact residue shortest paths."""
from collections import Counter, defaultdict
from heapq import heappop, heappush

import z3


class Residues:
    def __init__(self, generators):
        self.base = min(generators)
        self.distances = {0: 0}
        self.parents = {}
        steps = sorted(set(generators) - {self.base})
        queue = [(0, 0)]
        while queue:
            distance, residue = heappop(queue)
            if self.distances[residue] != distance:
                continue
            for d in steps:
                new_distance = distance + d
                new_residue = new_distance % self.base
                if new_residue not in self.distances or new_distance < self.distances[new_residue]:
                    self.distances[new_residue] = new_distance
                    self.parents[new_residue] = residue, d
                    heappush(queue, (new_distance, new_residue))

    def select(self, q):
        residue = q % self.base
        minimum = self.distances.get(residue)
        if minimum is None or q < minimum:
            return None
        counts = Counter({self.base: (q - minimum) // self.base})
        while residue:
            residue, d = self.parents[residue]
            counts[d] += 1
        return dict(counts)


class Native:
    def __init__(self, stencil, axes, timeout_ms=4000):
        self.solver = z3.Solver()
        self.solver.set(timeout=timeout_ms, random_seed=0)
        self.scale = z3.Int("scale")
        self.cells = {key: z3.Int(key) for key in stencil["cells"]}
        incidence = defaultdict(list)
        for key, labels in stencil["cells"].items():
            atom = self.cells[key]
            self.solver.add(atom >= 0, atom <= self.scale)
            for axis in axes:
                incidence[axis, labels[axis]].append(atom)
        for axis in axes:
            for name, quota in stencil["quotas"][axis].items():
                self.solver.add(z3.Sum(incidence[axis, name]) == self.scale * quota)
        self.tariff = z3.Sum([self.cells[key] for key in stencil["tariff"]])

    def solve(self, q, zero=False):
        self.solver.push()
        try:
            self.solver.add(self.scale == q)
            if zero:
                self.solver.add(self.tariff == 0)
            decision = self.solver.check()
            if decision == z3.unknown:
                raise RuntimeError(self.solver.reason_unknown())
            if decision == z3.unsat:
                return None
            model = self.solver.model()
            return {key: [0, model.eval(atom).as_long()] for key, atom in self.cells.items()}
        finally:
            self.solver.pop()

