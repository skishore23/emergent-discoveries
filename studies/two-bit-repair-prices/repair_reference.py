"""Independent original exact rational controls for two-bit repairs and phases."""

from fractions import Fraction
from functools import reduce
from operator import xor
import z3


def weight(value):
    value = Fraction(value)
    return z3.Q(value.numerator, value.denominator)


def objective(solver, terms, variables):
    costs = z3.Sum(terms)
    optimum = solver.minimize(costs)
    status = solver.check()
    if status != z3.sat:
        raise AssertionError(f"original weighted optimization returned {status}: {solver.reason_unknown()}")
    native = solver.model()
    chosen = [native.eval(variable, model_completion=True).as_long() for variable in variables]
    value = native.eval(costs, model_completion=True)
    assert z3.simplify(optimum.lower() - value).as_fraction() == 0
    return value.as_fraction(), chosen


def exact_current(edges, defects, bits=2):
    solver = z3.Optimize()
    solver.set(timeout=4500)
    currents = [z3.BitVec(f"current-{index}", bits) for index in range(len(edges))]
    incoming = [[] for _ in defects]
    for (u, v, _), current in zip(edges, currents):
        incoming[u].append(current)
        incoming[v].append(current)
    for index, charge in enumerate(defects):
        solver.add(reduce(xor, incoming[index], z3.BitVecVal(0, bits)) == charge)
    terms = [z3.If(current == 0, z3.Q(0, 1), weight(tariff))
             for (_, _, tariff), current in zip(edges, currents)]
    return objective(solver, terms, currents)


def exact_phase(edges, size, anchor, value, bits=2):
    solver = z3.Optimize()
    solver.set(timeout=4500)
    variables = [z3.BitVec(f"site-{index}", bits) for index in range(size)]
    solver.add(variables[anchor] == value)
    terms = [z3.If(variables[u] ^ variables[v] == offset, z3.Q(0, 1), weight(tariff))
             for u, v, tariff, offset in edges]
    return objective(solver, terms, variables)


def verify_current(edges, defects, currents, claimed):
    assert len(currents) == len(edges)
    assert all(type(value) is int and 0 <= value <= 3 for value in currents)
    observed = [0] * len(defects)
    for (u, v, _), value in zip(edges, currents):
        observed[u] ^= value
        observed[v] ^= value
    assert observed == defects
    assert sum(Fraction(edge[2]) for edge, value in zip(edges, currents) if value) == claimed


def verify_phase(edges, size, anchor, value, phases, claimed):
    assert len(phases) == size and phases[anchor] == value
    assert all(type(phase) is int and 0 <= phase <= 3 for phase in phases)
    cost = sum(Fraction(tariff) for u, v, tariff, offset in edges if phases[u] ^ phases[v] != offset)
    assert cost == claimed


def all_distances(edges, count):
    distances = [[None] * count for _ in range(count)]
    for index in range(count):
        distances[index][index] = Fraction(0)
    for u, v, cost in edges:
        cost = Fraction(cost)
        old = distances[u][v]
        if old is None or cost < old:
            distances[u][v] = distances[v][u] = cost
    for pivot in range(count):
        for u in range(count):
            for v in range(count):
                if distances[u][pivot] is None or distances[pivot][v] is None:
                    continue
                joined = distances[u][pivot] + distances[pivot][v]
                if distances[u][v] is None or joined < distances[u][v]:
                    distances[u][v] = joined
    return distances


def ordinary_steiner_three(edges, defects):
    terminals = [index for index, defect in enumerate(defects) if defect]
    assert len(terminals) == 3 and len({defects[index] for index in terminals}) == 3
    return min(sum(row[index] for index in terminals) for row in all_distances(edges, len(defects)))
