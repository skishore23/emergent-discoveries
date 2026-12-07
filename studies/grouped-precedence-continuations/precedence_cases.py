"""Prospective grouped original precedence instances."""

from random import Random

from development import formula_stages


def abstract_cases(seed):
    rng = Random(seed)
    rows = []

    def declare(name, group, routes, baseline=None, formula=None):
        controls = sorted({bit for stage in routes for route in stage for bit, _ in route})
        if baseline is None:
            baseline = {bit: rng.randrange(2) for bit in controls}
        assert set(controls) == set(baseline)
        rows.append({"name": name, "group": group, "routes": routes,
                     "baseline": baseline, "formula": formula})

    declare("only-optimistic-path", "same-stage-and-parallel", [[[("h0", 1), ("h0", 0)]]], {"h0": 1})
    declare("one-condition-free-escape", "same-stage-and-parallel",
            [[[("x", 1)], [("x", 0)], []], [[("v", 1)], [("q", 1)]]], {"x": 0, "v": 0, "q": 0})
    declare("three-native-changes", "budget-boundary",
            [[[("a", 1)]], [[("b", 1)]], [[("c", 1)]]], {"a": 0, "b": 0, "c": 0})
    declare("distinct-parallel-fixed-records", "same-stage-and-parallel", [[[], []], [[], []]], {})
    declare("one-circuit-deadlock-at-baseline", "budget-boundary", [[[("ready", 1)]]], {"ready": 1})
    declare("private-choice", "exact-original-same-stage",
            [[[("cfg", 1), ("main", 0)], [("main", 1)]], [[("cfg", 0)]]])
    formulas = [
        [(1, 1, 1), (-1, -1, -1)],
        [(1, 1, 1), (-1, -1, 2), (-2, -2, -2)],
        [(1, -2, 3), (-3, -3, -3), (2, 2, 2), (1, 1, 1)],
        [(1, -2, -3), (-1, 2, 3), (1, -2, 3), (1, 2, -3)],
        [(1, 2, 3), (-1, -2, -3), (1, -2, 3), (-1, 2, -3), (4, 4, 4)],
        [(1, -2, 2), (2, -3, -3), (3, 3, -1), (4, -4, 1), (-4, -4, -4)],
    ]
    for number, formula in enumerate(formulas):
        declare(f"original-formula-{number}", "satisfiability-derived", formula_stages(formula), formula=formula)

    for width in (2, 4, 7, 12):
        initial = [[[], [(f"mate-{bit}", 1)]] for bit in range(width)]
        closing = [[[], [(f"mate-{bit}", 0)]] for bit in range(width)]
        baseline = {f"mate-{bit}": (bit % 2) for bit in range(width)}
        declare(f"separated-frontier-{width}", "crossover-frontier", initial + closing, baseline)
        declare(f"interleaved-frontier-{width}", "crossover-frontier",
                [stage for pair in zip(initial, closing) for stage in pair], baseline)

    for number in range(15):
        stages = [rng.randrange(1, 4) for _ in range(rng.randrange(2, 8))]
        routes = [[[] for _ in range(count)] for count in stages]
        controls = rng.randrange(2, 12)
        positions = [(stage, route) for stage, variants in enumerate(routes) for route in range(len(variants))]
        for bit in range(controls):
            name = f"control-{bit}"
            first = rng.randrange(2)
            for sign in [first, 1 - first][:rng.randrange(1, 3)]:
                stage, route = rng.choice(positions)
                routes[stage][route].append((name, sign))
        declare(f"generated-named-chain-{number:02d}", "independent-arbitrary-stages", routes)
    return rows


def native_schema(case, rng):
    stages = []
    for index, alternatives in enumerate(case["routes"]):
        named = []
        for number, literals in enumerate(alternatives):
            route = {"name": f"{case['name']}-stage-{index}-route-{number}",
                     "links": [list(item) for item in literals] or [None]}
            if literals and rng.randrange(3) == 0:
                route["links"].insert(rng.randrange(len(route["links"]) + 1), None)
            named.append(route)
        stages.append(named)
    names = [f"{case['name']}-step-{index}" for index in range(len(stages) + 1)]
    budget = min(len(case["baseline"]), rng.randrange(4))
    if case["name"] == "three-native-changes":
        budget = 2
    return {"junctions": names, "stages": stages, "baseline": case["baseline"], "budget": budget}


def emit(seed, independent, worker):
    import json
    from pathlib import Path

    rng = Random(seed ^ 361908)
    rows = []
    for case in abstract_cases(seed):
        raw = native_schema(case, rng)
        rows.append({"id": case["name"], "group": case["group"], "instance": raw,
                     "formula": case["formula"]})
    Path(independent).write_text(json.dumps(rows, sort_keys=True, indent=2) + "\n")
    Path(worker).write_text(json.dumps(rows, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    import sys

    emit(int(sys.argv[1]), *sys.argv[2:])
