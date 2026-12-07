"""Original signed-edge time-independent decision controls."""

from collections import defaultdict
from itertools import product

import z3

from development import topological_order


def oriented(records, assignment):
    rows = {}
    for edge in records:
        name, source, target = edge["id"], edge["u"], edge["v"]
        if edge["control"] is not None and assignment[edge["control"]] != edge["value"]:
            source, target = target, source
        rows[name] = (source, target)
    return rows


def original_settings(vertices, records, baseline):
    labels = sorted(baseline)
    if len(labels) > 11 or len(labels) * (1 << len(labels)) > 30_000:
        raise ValueError("original exhaustive orientation work bound")
    best = None
    orders = []
    failing = 0
    for values in product((0, 1), repeat=len(labels)):
        assignment = dict(zip(labels, values))
        order = topological_order(vertices, list(oriented(records, assignment).values()))
        if order is None:
            failing += 1
            distance = sum(assignment[key] != baseline[key] for key in baseline)
            best = distance if best is None else min(best, distance)
        elif len(orders) < 3:
            orders.append({"setting": assignment, "order": order})
    return {"minimum": best, "native_safe_samples": orders,
            "settings_examined": 1 << len(labels), "failing_settings": failing}


def independent_native(vertices, records, baseline):
    """Exact incremental cycle oracle on original signed records."""
    controls = {name: z3.Bool(f"value-{index}") for index, name in enumerate(sorted(baseline))}
    outgoing, incoming = defaultdict(list), defaultdict(list)
    selected = []
    solver = z3.Solver()
    solver.set(timeout=4000)
    for index, row in enumerate(records):
        u, v = row["u"], row["v"]
        forward = z3.Bool(f"chosen-forward-{index}")
        selected.append(forward)
        outgoing[u].append(forward)
        incoming[v].append(forward)
        if row["control"] is not None:
            backward = z3.Bool(f"chosen-backward-{index}")
            selected.append(backward)
            outgoing[v].append(backward)
            incoming[u].append(backward)
            truth = controls[row["control"]] == z3.BoolVal(row["value"] == 1)
            solver.add(z3.Implies(forward, truth), z3.Implies(backward, z3.Not(truth)))
    solver.add(z3.Or(*selected))
    for vertex in vertices:
        count_in = z3.Sum([z3.If(bit, 1, 0) for bit in incoming[vertex]])
        count_out = z3.Sum([z3.If(bit, 1, 0) for bit in outgoing[vertex]])
        solver.add(count_in == count_out, count_in <= 1)
    costs = z3.Sum([z3.If(controls[key] == z3.BoolVal(baseline[key] == 1), 0, 1) for key in controls])
    constraints = 0

    def at_most(bound):
        nonlocal constraints
        constraints += 1
        solver.push()
        solver.add(costs <= bound)
        outcome = solver.check()
        if outcome not in (z3.sat, z3.unsat):
            raise AssertionError(f"exact native precedence returned {outcome}: {solver.reason_unknown()}")
        model = None
        if outcome == z3.sat:
            model = {name: int(z3.is_true(solver.model().eval(bit, model_completion=True)))
                     for name, bit in controls.items()}
        solver.pop()
        return model

    upper = len(controls)
    witness = at_most(upper)
    if witness is None:
        return {"minimum": None, "exact_calls": constraints, "setting": None}
    low = 0
    upper = sum(witness[key] != baseline[key] for key in controls)
    while low < upper:
        middle = (low + upper) // 2
        trial = at_most(middle)
        if trial is None:
            low = middle + 1
        else:
            witness = trial
            upper = sum(witness[key] != baseline[key] for key in controls)
    assert topological_order(vertices, list(oriented(records, witness).values())) is None
    assert sum(witness[key] != baseline[key] for key in controls) == low
    return {"minimum": low, "exact_calls": constraints, "setting": witness}


def verify_native_cycle(records, assignment, cycle):
    links = oriented(records, assignment)
    assert isinstance(cycle, (tuple, list)) and cycle and len(cycle) == len(set(cycle))
    arcs = [links[name] for name in cycle]
    assert len({source for source, _ in arcs}) == len(arcs)
    assert all(edge[1] == following[0] for edge, following in zip(arcs, arcs[1:] + arcs[:1]))


def verify_native_order(vertices, records, assignment, order):
    assert len(order) == len(vertices) and set(order) == set(vertices)
    position = {node: index for index, node in enumerate(order)}
    assert all(position[source] < position[target] for source, target in oriented(records, assignment).values())
