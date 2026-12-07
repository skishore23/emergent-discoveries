"""Independent exact cut-open two-origin flow control."""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "support"))
import z3

from model import encode, peel, subtract, validate


def parity_separation(tables):
    """Ordinary cycle inequality separation using a two-parity DP."""
    best = [0, None]
    for t in tables:
        stay, flip = t[0][0] + t[1][1], t[0][1] + t[1][0]
        candidates = [[], []]
        for old_parity, cost in enumerate(best):
            if cost is not None:
                candidates[old_parity].append(cost + flip)
                candidates[old_parity ^ 1].append(cost + stay)
        best = [min(costs) for costs in candidates]
    return min(sum(map(sum, tables[0])), best[1])


def solve(tables, timeout_ms=5000):
    total = validate(tables)
    k = len(tables)
    solver = z3.Optimize()
    solver.set(timeout=timeout_ms)
    variables = {}
    for i, table in enumerate(tables):
        for s, row in enumerate(table):
            for t, capacity in enumerate(row):
                if not capacity:
                    continue
                capacity_variables = []
                for origin in (0, 1):
                    if (i == 0 and origin != s) or (i == k - 1 and origin != t):
                        continue
                    key = (origin, i, s, t)
                    variables[key] = z3.Int("f_%d_%d_%d_%d" % key)
                    solver.add(variables[key] >= 0)
                    capacity_variables.append(variables[key])
                if capacity_variables:
                    solver.add(z3.Sum(capacity_variables) <= capacity)
    zero = z3.IntVal(0)

    def flow(origin, layer, source, target):
        return variables.get((origin, layer, source, target), zero)

    for origin in (0, 1):
        for i in range(1, k):
            for state in (0, 1):
                solver.add(z3.Sum([flow(origin, i - 1, s, state) for s in (0, 1)])
                           == z3.Sum([flow(origin, i, state, t) for t in (0, 1)]))
    objective = solver.maximize(z3.Sum([flow(o, 0, o, t) for o in (0, 1) for t in (0, 1)]))
    if solver.check() != z3.sat or not objective.lower().eq(objective.upper()):
        raise TimeoutError("cut-open flow optimum was not certified")
    score = objective.lower().as_long()
    model = solver.model()
    routes = Counter()
    residual = [[row.copy() for row in table] for table in tables]
    path_batches = 0
    for origin in (0, 1):
        left = [[[model.eval(flow(origin, i, s, t), model_completion=True).as_long()
                  for t in (0, 1)] for s in (0, 1)] for i in range(k)]
        while any(left[0][origin]):
            states = [origin]
            for table in left:
                row = table[states[-1]]
                states.append(0 if row[0] else 1)
            assert states[-1] == origin
            route = tuple(states[:-1])
            copies = min(left[i][s][states[i + 1]] for i, s in enumerate(route))
            assert copies > 0
            subtract(left, route, copies)
            subtract(residual, route, copies)
            routes[route] += copies
            path_batches += 1
    residual_batches = 0
    for route, copies in peel(residual):
        assert len(route) == 2 * k
        routes[route] += copies
        residual_batches += 1
    result = encode(tables, routes, None)
    assert result["fixed"] == score <= total
    return result, {"variables": len(variables), "path_batches": path_batches,
                    "residual_batches": residual_batches}
