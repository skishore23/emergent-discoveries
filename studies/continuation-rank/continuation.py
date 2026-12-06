#!/usr/bin/env python3
"""Weighted continuation summaries over F2. Read one JSON instance from stdin."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
import sys
from time import perf_counter_ns


def predicate_value(predicate, index):
    prefix, period = predicate["prefix"], predicate["period"]
    if index < len(prefix):
        return prefix[index]
    return period[(index - len(prefix)) % len(period)]


def coefficient_cap(model, predicate):
    """Return a safe coefficient cutoff, or None for infinite support."""
    prefix, period = predicate["prefix"], predicate["period"]
    length = next(
        d for d in range(1, len(period) + 1)
        if len(period) % d == 0 and period == period[:d] * (len(period) // d)
    )
    if model == "graph" and length & (length - 1) == 0:
        return 2 * (len(prefix) + length + 1)
    if model == "binary" and length == 1:
        return len(prefix)
    return None


def coefficients(model, predicate, n):
    if model == "binary":
        values = [predicate_value(predicate, j) for j in range(n + 1)]
        return [values[0]] + [a ^ b for a, b in zip(values, values[1:])]
    values = sum(predicate_value(predicate, b - 1) << b for b in range(1, n + 1))
    result = [0]
    polynomial = 1
    for b in range(1, n + 1):
        polynomial = (polynomial << 1) ^ (polynomial if b % 2 == 0 else 0)
        result.append((polynomial & values).bit_count() % 2)
    return result


def gaussian(n, d):
    numerator, denominator = 1, 1
    for i in range(d):
        numerator *= (1 << (n - i)) - 1
        denominator *= (1 << (d - i)) - 1
    return numerator // denominator


def predicted_rank(model, n, active):
    if model == "binary":
        return sum(gaussian(n, d) for d in active)
    cap = max(active, default=0)
    counts = [1] + [0] * cap
    for _ in range(n):
        counts = [0] + [counts[j - 1] + j * counts[j] for j in range(1, cap + 1)]
    return sum(counts[j] for j in active)


def partition_states(n, active):
    maximum = max(active, default=0)
    if not maximum:
        return
    pending = [((0,), 1)]
    while pending:
        state, blocks = pending.pop()
        if not any(
            blocks <= count <= n - len(state) + blocks for count in active
        ):
            continue
        if len(state) == n:
            yield state
            continue
        for label in reversed(range(min(blocks + 1, maximum))):
            pending.append((state + (label,), max(blocks, label + 1)))


def subspaces(n, d):
    """Generate dimension-d spans as their unique reduced row bases."""
    for pivots in combinations(range(n), d):
        free = [i for i in range(n) if i not in pivots]
        entries = [(row, bit) for row, pivot in enumerate(pivots) for bit in free if bit > pivot]
        for mask in range(1 << len(entries)):
            rows = [1 << pivot for pivot in pivots]
            for k, (row, bit) in enumerate(entries):
                if mask >> k & 1:
                    rows[row] |= 1 << bit
            yield tuple(rows)


def echelon(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row & -row
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return pivots


def binary_state(_n, rows):
    pivots = echelon(rows)
    bits = sorted(pivots)
    for bit in reversed(bits):
        for lower in bits:
            if lower >= bit:
                break
            if pivots[lower] & bit:
                pivots[lower] ^= pivots[bit]
    return tuple(pivots[bit] for bit in bits)


def graph_state(n, graph):
    if type(graph["internal"]) is not int or graph["internal"] < 0:
        raise ValueError("internal vertex count must be a nonnegative integer")
    parents = list(range(n + graph["internal"]))

    def root(x):
        while parents[x] != x:
            parents[x] = parents[parents[x]]
            x = parents[x]
        return x

    for a, b in graph["edges"]:
        if not (0 <= a < len(parents) and 0 <= b < len(parents)):
            raise ValueError("edge endpoint outside vertex range")
        parents[root(a)] = root(b)
    terminal_roots = {root(i) for i in range(n)}
    if any(root(i) not in terminal_roots for i in range(n, len(parents))):
        raise ValueError("every graph component must contain a terminal")
    labels = {}
    return tuple(labels.setdefault(root(i), len(labels)) for i in range(n))


def partition_join_count(left, right):
    edges = []
    for state in (left, right):
        first = {}
        for vertex, block in enumerate(state):
            edges.append((vertex, first.setdefault(block, vertex)))
    return len(set(graph_state(len(left), {"internal": 0, "edges": edges})))


def raw_graph_join_count(n, left, right):
    def shift(vertex):
        return vertex if vertex < n else vertex + left["internal"]

    graph = {
        "internal": left["internal"] + right["internal"],
        "edges": left["edges"] + [(shift(a), shift(b)) for a, b in right["edges"]],
    }
    return len(set(graph_state(n, graph)))


def partition_refines(state, upper):
    labels = {}
    return all(labels.setdefault(a, b) == b for a, b in zip(state, upper))


def orthogonal(state, dual):
    return all(not ((row & check).bit_count() % 2) for row in state for check in dual)


def basis_add(row, pivots):
    while row:
        bit = row.bit_length()
        if bit not in pivots:
            pivots[bit] = row
            return True
        row ^= pivots[bit]
    return False


def ordinary_features(model, n, accepted):
    """Generic finite-lattice zeta inversion, without any sequence formula."""
    if model == "graph":
        universe = sorted(partition_states(n, set(range(1, n + 1))), key=lambda p: len(set(p)))
        size = lambda p: len(set(p))
        above = partition_refines
    else:
        universe = [basis for d in range(n + 1) for basis in subspaces(n, d)]
        size = len
        above = lambda x, y: len(echelon(x + y)) == len(x)
    active = []
    for state in universe:
        correction = sum(above(state, selected) for selected in active) % 2
        if accepted(size(state)) ^ correction:
            active.append(state)
    return active


def rank_profile(model, n, predicate):
    if model not in ("graph", "binary") or type(n) is not int or n < (model == "graph"):
        raise ValueError("invalid model or boundary size")
    if not predicate["period"] or any(x not in (0, 1) for x in predicate["prefix"] + predicate["period"]):
        raise ValueError("predicate needs a finite binary prefix and a nonempty binary period")
    cap = coefficient_cap(model, predicate)
    active = [i for i, value in enumerate(coefficients(model, predicate, min(n, cap) if cap is not None else n)) if value]
    return {"rank": predicted_rank(model, n, active), "bounded_exponential": cap is not None, "active": active}


def solve(instance, method):
    start = perf_counter_ns()
    model, n, predicate = (instance[key] for key in ("model", "n", "predicate"))
    profile = rank_profile(model, n, predicate)
    candidates, queries = instance["candidates"], instance["queries"]
    if model == "graph":
        project = graph_state
        native_count = lambda a, b: raw_graph_join_count(n, a, b)
        join_count = partition_join_count
    else:
        def project(width, rows):
            if any(not isinstance(x, int) or x < 0 or x >= 1 << width for x in rows):
                raise ValueError("row outside boundary width")
            return binary_state(width, rows)

        native_count = lambda a, b: n - len(echelon(a + b))
        join_count = native_count
    states = [project(n, item["object"]) for item in candidates]
    query_states = [project(n, query) for query in queries]
    if any(type(item["weight"]) not in (int, str) for item in candidates):
        raise ValueError("weights must be integers or exact rational strings")
    weights = [Fraction(item["weight"]) for item in candidates]
    order = sorted(range(len(states)), key=lambda i: (weights[i], i))
    prepared = perf_counter_ns()

    def accepted(count):
        return predicate_value(predicate, count - (model == "graph"))

    active = set(profile["active"])
    pivots, kept = {}, []
    feature_count = 0
    if method in ("ordinary", "factor", "full"):
        if method == "ordinary":
            features = ordinary_features(model, n, accepted)
            incidence = partition_refines if model == "graph" else orthogonal
        elif method == "factor":
            if model == "graph":
                features = list(partition_states(n, active))
                incidence = partition_refines
            else:
                features = [basis for d in sorted(active) for basis in subspaces(n, d)]
                incidence = orthogonal
            if len(features) != profile["rank"]:
                raise AssertionError("feature enumeration disagrees with rank formula")
        else:
            if model == "graph":
                features = list(partition_states(n, set(range(1, n + 1))))
            else:
                features = [basis for d in range(n + 1) for basis in subspaces(n, d)]

            def incidence(state, context):
                return accepted(join_count(state, context))

        feature_count = len(features)
        for i in order:
            row = sum(1 << j for j, feature in enumerate(features) if incidence(states[i], feature))
            if basis_add(row, pivots):
                kept.append(i)
    elif method == "dedup":
        seen = set()
        for i in order:
            if states[i] not in seen:
                seen.add(states[i])
                kept.append(i)
    else:
        kept = order

    built = perf_counter_ns()
    answers = []
    for query, context in zip(queries, query_states):
        i = next(
            (i for i in kept if accepted(native_count(candidates[i]["object"], query)
                                        if method == "native" else join_count(states[i], context))),
            None,
        )
        answers.append(None if i is None else {"index": i, "weight": str(weights[i])})
    finished = perf_counter_ns()
    return {
        "method": method,
        **profile,
        "features": feature_count,
        "kept": kept,
        "answers": answers,
        "ns": {"prepare": prepared - start, "build": built - prepared, "query": finished - built},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--method", choices=("factor", "ordinary", "full", "dedup", "native"), default="factor")
    parser.add_argument("--rank-only", action="store_true")
    args = parser.parse_args()
    instance = json.load(sys.stdin)
    result = rank_profile(instance["model"], instance["n"], instance["predicate"]) if args.rank_only else solve(instance, args.method)
    json.dump(result, sys.stdout)
    print()


if __name__ == "__main__":
    main()
