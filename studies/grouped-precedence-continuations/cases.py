"""Grouped replay fixtures. Transfer is generated only in the frozen phase."""
from itertools import product
from random import Random


def case(stages, baseline=None, budget=None):
    controls = dict.fromkeys(link[0] for stage in stages for route in stage for link in route
                             if link is not None)
    if baseline is None:
        baseline = dict.fromkeys(controls, 0)
    if budget is None:
        budget = len(baseline)
    return {"junctions": [f"J{i}" for i in range(len(stages) + 1)],
            "stages": [[{"name": f"stage{i}-route{j}", "links": route}
                        for j, route in enumerate(stage)] for i, stage in enumerate(stages)],
            "baseline": baseline, "budget": budget}


def formula_case(clauses, budget=None):
    variables = sorted({abs(lit) for clause in clauses for lit in clause})
    occurrences = [(f"c{i}p{j}", lit) for i, clause in enumerate(clauses)
                   for j, lit in enumerate(clause)]
    stages = []
    for var in variables:
        stages.append([[[g, 1] for g, lit in occurrences if abs(lit) == var
                        and truth != (lit > 0)] or [None] for truth in (False, True)])
    for i, clause in enumerate(clauses):
        stages.append([[[f"c{i}p{j}", 0]] for j in range(len(clause))])
    return case(stages, budget=budget)


def frontier(width, separated=True, bypass_second=True):
    starts = [[[[f"x{i}", 1]], [None]] for i in range(width)]
    ends = [[[[f"x{i}", 0]]] + ([[None]] if bypass_second else []) for i in range(width)]
    stages = starts + ends if separated else [stage for pair in zip(starts, ends) for stage in pair]
    return case(stages, {f"x{i}": i % 2 for i in range(width)}, 0)


def development():
    yield "one-switch", "boundary", case([[[["x", 1]], [["y", 1]]], [[["x", 0]]]], {"x": 0, "y": 0}, 0), 1
    yield "unrealizable-union-path", "boundary", case([[[["x", 1]]], [[["x", 0]]]]), None
    yield "one-stage-opposites", "boundary", case(
        [[[["x", 1]], [["x", 0]]], [[["y", 1]]]], {"x": 0, "y": 0}, 1), 1
    yield "internally-conflicting", "boundary", case([[[["x", 0], ["x", 1]], [[ "y", 1]]]]), 1
    yield "duplicate-looking-records", "boundary", case([[[None], [None], [["x", 1]]]]), 0
    yield "contradiction", "formula", formula_case([(1, 1, 1), (-1, -1, -1)]), None
    yield "satisfiable", "formula", formula_case([(1, 2, 3), (1, -2, -3), (-1, 2, -3)]), 3
    for w in (1, 3, 5):
        yield f"continuation-{w}", "frontier", frontier(w), 0


UNKNOWN = "compute independently"


def transfer(seed):
    rng = Random(seed)
    for parent in range(4):
        num_stages = rng.randint(3, 6)
        stages = [[[None] * rng.randint(1, 3) for _ in range(rng.randint(2, 3))]
                  for _ in range(num_stages)]
        coordinates = [(i, j, k) for i, stage in enumerate(stages)
                       for j, route in enumerate(stage) for k, _ in enumerate(route)]
        rng.shuffle(coordinates)
        for position, (i, j, k) in enumerate(coordinates[:16]):
            group = position // 2
            stages[i][j][k] = [f"p{group}", position % 2]
        all_controls = case(stages)["baseline"]
        baseline = {g: rng.randrange(2) for g in all_controls}
        for budget in (0, 2):
            yield f"random-{parent}-{budget}", f"random-{parent}", case(stages, baseline, budget), UNKNOWN
    for parent in range(4):
        if parent == 0:
            clauses = list(product((1, -1), (2, -2), (3, -3)))
        else:
            clauses = [tuple(rng.choice((-1, 1)) * v for v in rng.sample(tuple(range(1, 5)), 3))
                       for _ in range(parent + 3)]
        for budget in (0, len(clauses)):
            # Unit penalty is paid for each false formula occurrence on a variable route,
            # so independent truth enumeration also supplies the optimum for these cases.
            feasible = [sum(bits[abs(lit)-1] != (lit > 0) for clause in clauses for lit in clause)
                        for bits in product((0, 1), repeat=4)
                        if all(any(bits[abs(lit)-1] == (lit > 0) for lit in clause) for clause in clauses)]
            expected = min(feasible) if feasible else None
            yield f"formula-{parent}-{budget}", f"formula-{parent}", formula_case(clauses, budget), expected
    for width in (6, 9, 12, 14):
        for separated in (False, True):
            layout = "separated" if separated else "interleaved"
            yield f"frontier-{width}-{layout}", f"frontier-{width}", frontier(width, separated, False), width // 2
