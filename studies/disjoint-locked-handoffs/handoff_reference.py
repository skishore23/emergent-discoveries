"""Independent original lock packing and named successor verification."""

from collections import Counter

import z3


def strongest_native_short(period, capacity, locks, target=None):
    """Pack original first-lap trajectories by selecting their names directly."""
    if capacity == 0:
        return 0, []
    solver = z3.Solver()
    solver.set(timeout=3500)
    take = [[[z3.Bool(f"native_{position}_{name}_{color}") for color in range(capacity)]
             for name in range(capacity)] for position in range(period)]
    use = [z3.Bool(f"color_{color}") for color in range(capacity)]
    for position in range(period):
        for name in range(capacity):
            solver.add(z3.AtMost(*take[position][name], 1))
        for color in range(capacity):
            count = z3.Sum([z3.If(take[position][name][color], 1, 0) for name in range(capacity)])
            solver.add(count == z3.If(use[color], 1, 0))
    for edge, source, destination in locks:
        for color in range(capacity):
            solver.add(take[edge][source][color] == take[(edge + 1) % period][destination][color])
    for color in range(capacity - 1):
        solver.add(z3.Implies(use[color + 1], use[color]))
        first = z3.Sum([z3.If(take[0][name][color], name, 0) for name in range(capacity)])
        second = z3.Sum([z3.If(take[0][name][color + 1], name, 0) for name in range(capacity)])
        solver.add(z3.Implies(use[color + 1], first < second))
    quantity = z3.Sum([z3.If(it, 1, 0) for it in use])
    for proposed in ([target, target + 1] if target is not None else range(capacity, -1, -1)):
        solver.push()
        solver.add(quantity == proposed)
        status = solver.check()
        if status not in (z3.sat, z3.unsat):
            raise AssertionError(f"independent original name packing {status}: {solver.reason_unknown()}")
        if status == z3.sat:
            model = solver.model()
            selected = [[next(name for name in range(capacity)
                              if z3.is_true(model.eval(take[position][name][color], model_completion=True)))
                         for position in range(period)] for color in range(proposed)]
            if target is not None:
                assert proposed == target
                solver.pop()
                solver.push()
                solver.add(quantity > target)
                proof = solver.check()
                if proof != z3.unsat:
                    raise AssertionError(f"claimed matched exact optimum not proved: {proof}")
            return proposed, selected
        if target is not None:
            raise AssertionError(f"target {target} has no original named short cover")
        solver.pop()
    raise AssertionError("empty selection must always be feasible")


def inspect_native(names, locks, successors):
    """Validate each original handoff and measure every original native return orbit."""
    found = {}
    for circuit in names:
        for position, row in enumerate(circuit["names"]):
            target = circuit["names"][(position + 1) % len(circuit["names"])]
            assert Counter(successors[name] for name in row) == Counter(target)
            for slot in row:
                assert slot not in found
                found[slot] = circuit["state_period"]
    assert set(found) == set(successors)
    assert all(successors[source] == destination for source, destination in locks)
    score = 0
    histograms = []
    for circuit in names:
        remaining = set(circuit["names"][0])
        n = len(circuit["names"])
        orbit_histogram = Counter()
        while remaining:
            origin = min(remaining)
            slot = origin
            laps = 0
            while True:
                remaining.remove(slot)
                for _ in range(n):
                    slot = successors[slot]
                laps += 1
                if slot == origin:
                    break
            orbit_histogram[laps] += 1
        score += orbit_histogram[1] * circuit["state_period"]
        histograms.append(dict(orbit_histogram))
    return score, histograms
