"""Independent exact references for anchored two-round quota reconstruction."""

from fractions import Fraction

from native_obstruction import orbit, successor


def placements(quota, triples):
    """Enumerate integer edge multiplicities directly in the source domain."""
    remaining = [list(axis) for axis in quota]

    def generate(edge):
        if edge == len(triples):
            if not any(value for axis in remaining for value in axis):
                yield ()
            return
        triple = triples[edge]
        for amount in range(1 + min(remaining[i][v] for i, v in enumerate(triple))):
            for axis, vertex in enumerate(triple):
                remaining[axis][vertex] -= amount
            for suffix in generate(edge + 1):
                yield (amount, *suffix)
            for axis, vertex in enumerate(triple):
                remaining[axis][vertex] += amount

    yield from generate(0)


def marginal_counts(quota, triples, values):
    assert len(triples) == len(values)
    totals = [[0] * len(axis) for axis in quota]
    for triple, value in zip(triples, values, strict=True):
        assert value >= 0
        for i, vertex in enumerate(triple):
            totals[i][vertex] += value
    return totals


def part_lookup(rotations):
    result = {}
    for i, cycle in enumerate(rotations):
        result.update((dart, i) for dart in cycle)
    return result


def grouped_orbits(permutation):
    pending = set(range(len(permutation)))
    result = []
    while pending:
        first = min(pending)
        cycle = orbit(permutation, first)
        pending.difference_update(cycle)
        result.append(cycle)
    return result


def paired_profile(rotation, matching):
    size = len(rotation)
    assert set(rotation) == set(range(size))
    assert set(matching) == set(range(size))
    assert all(i != match and matching[match] == i for i, match in enumerate(matching))
    return grouped_orbits(tuple(matching[rotation[i]] for i in range(size)))


def model_feasible(quota, triples, *, integer, solver_module):
    solver = solver_module.Solver()
    solver.set(random_seed=0)
    factory = solver_module.Int if integer else solver_module.Real
    variables = [factory(f"edge_{i}") for i in range(len(triples))]
    solver.add(*(v >= 0 for v in variables))
    for axis, margins in enumerate(quota):
        for vertex, value in enumerate(margins):
            matching = [variables[i] for i, edge in enumerate(triples) if edge[axis] == vertex]
            solver.add(solver_module.Sum(matching) == value)
    state = solver.check()
    if state == solver_module.unsat:
        return None
    assert state == solver_module.sat
    model = solver.model()
    values = tuple(Fraction(str(model.eval(var, model_completion=True))) for var in variables)
    assert marginal_counts(quota, triples, values) == quota
    if integer:
        assert all(value.denominator == 1 for value in values)
    return values


def check_anchored_lift(rotation, matchings, original_lengths, target_lengths, gaps):
    """Expand each original cycle, then apply each swap round in original labels."""
    stations, endpoint_indices = [], {}
    original_cycles = grouped_orbits(rotation)
    assert len(original_cycles) == len(original_lengths)
    for cycle_id, (darts, count) in enumerate(zip(original_cycles, original_lengths, strict=True)):
        route = [(cycle_id, index) for index in range(count)]
        stations.append(route)
        index = 0
        for dart in darts:
            endpoint_indices[dart] = route[index]
            index += gaps[dart]
        assert index == count
    assert len(endpoint_indices) == len(set(endpoint_indices.values()))
    original = successor(stations)
    for matching, expected in zip(matchings, target_lengths, strict=True):
        edited = original.copy()
        for i, other in enumerate(matching):
            if i < other:
                u, v = endpoint_indices[i], endpoint_indices[other]
                edited[u], edited[v] = edited[v], edited[u]
        cycles = paired_profile(rotation, matching)
        assert len(cycles) == len(expected)
        recovered = set()
        for labels, length in zip(cycles, expected, strict=True):
            native_cycle = orbit(edited, original[endpoint_indices[labels[0]]])
            assert len(native_cycle) == length
            assert all(original[endpoint_indices[dart]] in native_cycle for dart in labels)
            assert not recovered.intersection(native_cycle)
            recovered.update(native_cycle)
        assert set(original) == recovered
