"""Whole-input original-domain exact controls."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm

import z3


@lru_cache(maxsize=32)
def floyd(n, edges):
    dist = [[None] * n for _ in range(n)]
    for v in range(n):
        dist[v][v] = Fraction()
    for _, u, v, weight in edges:
        if dist[u][v] is None or weight < dist[u][v]:
            dist[u][v] = dist[v][u] = weight
    for k in range(n):
        for i in range(n):
            if dist[i][k] is None:
                continue
            for j in range(n):
                if dist[k][j] is None:
                    continue
                trial = dist[i][k] + dist[k][j]
                if dist[i][j] is None or trial < dist[i][j]:
                    dist[i][j] = trial
    return dist


def three_terminal(n, edges, defects):
    terminals = [v for v, d in enumerate(defects) if d]
    if len(terminals) != 3:
        return None
    distances = floyd(n, edges)
    return min(sum(row[v] for v in terminals) for row in distances)


def terms(case):
    phase = case["kind"] == "phase"
    names = [str(v) for v in range(case["n"])] if phase else [edge[0] for edge in case["edges"]]
    incident = [[] for _ in range(case["n"])]
    costs = []
    for i, (name, u, v, tariff) in enumerate(case["edges"]):
        variables = (str(u), str(v)) if phase else (name,)
        constant = case["offsets"][i] if phase else 0
        costs.append((variables, constant, Fraction(tariff)))
        if not phase and u != v:
            incident[u].append(name)
            incident[v].append(name)
    if phase:
        constraints = [((str(case["anchor"]),), 0)]
    else:
        constraints = list(zip(map(tuple, incident), case["defects"]))
    return names, costs, constraints


def z3_exact(case, bits=2):
    names, costs, constraints = terms(case)
    variables = {name: z3.BitVec("variable_" + str(i), bits) for i, name in enumerate(names)}
    solver = z3.Optimize()
    solver.set(timeout=8000)

    def expression(group):
        value = z3.BitVecVal(0, bits)
        for name in group:
            value = value ^ variables[name]
        return value

    for group, rhs in constraints:
        solver.add(expression(group) == rhs)
    denominator = lcm(*(weight.denominator for _, _, weight in costs))
    objective = z3.IntVal(0) + z3.Sum([z3.If(expression(group) == constant, 0, int(weight * denominator))
                                      for group, constant, weight in costs])
    handle = solver.minimize(objective)
    if solver.check() != z3.sat:
        raise RuntimeError("Z3 failed: " + solver.reason_unknown())
    lower, upper = handle.lower(), handle.upper()
    if not z3.is_int_value(lower) or not z3.is_int_value(upper) or lower.as_long() != upper.as_long():
        raise RuntimeError("Z3 did not close the exact interval")
    model = solver.model()
    witness = {name: model.eval(var, model_completion=True).as_long() for name, var in variables.items()}
    return Fraction(lower.as_long(), denominator), witness


def brute(case, bits=2):
    names, costs, constraints = terms(case)
    if (2**bits)**len(names) > 65536:
        return None

    def evaluate(values, group):
        result = 0
        for name in group:
            result ^= values[name]
        return result

    best = None
    for vector in product(range(2**bits), repeat=len(names)):
        values = dict(zip(names, vector))
        if any(evaluate(values, group) != constant for group, constant in constraints):
            continue
        bill = sum((weight for group, constant, weight in costs if evaluate(values, group) != constant),
                   Fraction())
        if best is None or bill < best[0]:
            best = bill, values
    return best


@lru_cache(maxsize=32)
def elimination_plan(names, scopes):
    scopes = list(scopes)
    remaining = set(names)
    plan = []
    while remaining:
        scope_for = {v: set().union(*(set(s) for s in scopes if v in s)) - {v} for v in remaining}
        v = min(remaining, key=lambda name: (len(scope_for[name]), name))
        adjacent = tuple(sorted(scope_for[v]))
        if len(adjacent) > 7:
            return None
        scopes = [scope for scope in scopes if v not in scope] + [adjacent]
        plan.append((v, adjacent))
        remaining.remove(v)
    return plan


def eliminate(case, bits=2):
    """Exact local variable elimination in the original variables."""
    names, costs, constraints = terms(case)
    alphabet = range(2**bits)
    scopes = [scope for scope, _, _ in costs] + [scope for scope, _ in constraints]
    plan = elimination_plan(tuple(names), tuple(scopes))
    if plan is None:
        return None

    def parity(values):
        acc = 0
        for value in values:
            acc ^= value
        return acc

    factors = []
    for scope, rhs, weight in costs:
        factors.append((scope, {xs: weight if parity(xs) != rhs else Fraction()
                               for xs in product(alphabet, repeat=len(scope))}))
    for scope, rhs in constraints:
        if len(scope) > 8:
            return None
        factors.append((scope, {xs: Fraction() for xs in product(alphabet, repeat=len(scope))
                               if parity(xs) == rhs}))
    backtrack = []
    for v, adjacent in plan:
        local = [(scope, table) for scope, table in factors if v in scope]
        factors = [(scope, table) for scope, table in factors if v not in scope]
        index = {name: i for i, name in enumerate((*adjacent, v))}
        lookup = [(tuple(index[name] for name in scope), table) for scope, table in local]
        prices, argmins = {}, {}
        for xs in product(alphabet, repeat=len(adjacent)):
            for value in alphabet:
                full = (*xs, value)
                pieces = [table.get(tuple(full[i] for i in ids)) for ids, table in lookup]
                if None not in pieces and (xs not in prices or sum(pieces) < prices[xs]):
                    prices[xs], argmins[xs] = sum(pieces), value
        factors.append((adjacent, prices))
        backtrack.append((v, adjacent, argmins))
    values = {}
    for v, adjacent, argmins in reversed(backtrack):
        values[v] = argmins[tuple(values[name] for name in adjacent)]
    return sum((prices[()] for scope, prices in factors), Fraction()), values
