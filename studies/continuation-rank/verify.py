#!/usr/bin/env python3
"""Independent native oracle and deterministic exposed reference experiment."""

from fractions import Fraction
from itertools import combinations
import json
import platform
import random
from statistics import median
import sys

from continuation import rank_profile, solve


def components(adjacency):
    pending = set(range(len(adjacency)))
    blocks = set()
    while pending:
        block = {pending.pop()}
        stack = list(block)
        while stack:
            for vertex in adjacency[stack.pop()] & pending:
                stack.append(vertex)
                block.add(vertex)
                pending.remove(vertex)
        blocks.add(frozenset(block))
    return frozenset(blocks)


def native_count(model, n, a, b):
    if model == "binary":
        solutions = sum(
            all(not ((v & row).bit_count() & 1) for obj in (a, b) for row in obj)
            for v in range(1 << n)
        )
        return solutions.bit_length() - 1
    adjacency = [set() for _ in range(n + a["internal"] + b["internal"])]
    offset = 0
    for graph in (a, b):
        for u, v in graph["edges"]:
            u += offset if u >= n else 0
            v += offset if v >= n else 0
            adjacency[u].add(v)
            adjacency[v].add(u)
        offset += graph["internal"]
    return len(components(adjacency))


def accepts(instance, left, right):
    model = instance["model"]
    count = native_count(model, instance["n"], left, right) - (model == "graph")
    prefix = instance["predicate"]["prefix"]
    period = instance["predicate"]["period"]
    return prefix[count] if count < len(prefix) else period[(count - len(prefix)) % len(period)]


def optimum(instance, query, indices):
    candidates = instance["candidates"]
    feasible = [
        (Fraction(candidates[i]["weight"]), i)
        for i in indices
        if accepts(instance, candidates[i]["object"], query)
    ]
    if feasible:
        weight, index = min(feasible)
        return {"index": index, "weight": str(weight)}
    return None


def verify(instance, result):
    kept = result["kept"]
    assert len(set(kept)) == len(kept)
    assert all(type(i) is int and 0 <= i < len(instance["candidates"]) for i in kept)
    assert len(instance["queries"]) == len(result["answers"])
    for query, answer in zip(instance["queries"], result["answers"]):
        assert answer == optimum(instance, query, range(len(instance["candidates"])))
        assert answer == optimum(instance, query, kept)


def graph(internal=0, edges=()):
    return {"internal": internal, "edges": list(edges)}


def universe(model, n):
    if model == "graph":
        edges = list(combinations(range(n), 2))
        unique = {}
        for mask in range(1 << len(edges)):
            selected = [edge for i, edge in enumerate(edges) if mask >> i & 1]
            adjacency = [set() for _ in range(n)]
            for a, b in selected:
                adjacency[a].add(b)
                adjacency[b].add(a)
            unique.setdefault(components(adjacency), graph(edges=selected))
        return list(unique.values())
    bases = {frozenset({0}): []}
    for row in range(1, 1 << n):
        for span, basis in list(bases.items()):
            if row not in span:
                bases.setdefault(span | {v ^ row for v in span}, basis + [row])
    return list(bases.values())


def oracle_rank(matrix):
    """Eliminate column by column using explicit binary row lists."""
    matrix = [row.copy() for row in matrix]
    pivot = 0
    for col in range(len(matrix[0])):
        leading = next((r for r in range(pivot, len(matrix)) if matrix[r][col]), None)
        if leading is None:
            continue
        matrix[pivot], matrix[leading] = matrix[leading], matrix[pivot]
        for r in range(pivot + 1, len(matrix)):
            if matrix[r][col]:
                matrix[r] = [a ^ b for a, b in zip(matrix[r], matrix[pivot])]
        pivot += 1
    return pivot


def exhaust_ranks():
    checked = 0
    for model, low in (("graph", 1), ("binary", 0)):
        for n in range(low, 5):
            objects = universe(model, n)
            counts = [[native_count(model, n, a, b) - low for b in objects] for a in objects]
            for mask in range(1 << (n + 1 - low)):
                prefix = [(mask >> i) & 1 for i in range(n + 1 - low)]
                predicate = {"prefix": prefix, "period": [0]}
                matrix = [[prefix[count] for count in row] for row in counts]
                assert rank_profile(model, n, predicate)["rank"] == oracle_rank(matrix)
                checked += 1
    return checked


def fixtures():
    for model, start in (("graph", 1), ("binary", 0)):
        names = [
            ("constant-one", [], [1], True),
            ("constant-zero", [], [0], True),
            ("exact-one", [0] * (1 - start) + [1], [0], True),
            ("exact-two", [0] * (2 - start) + [1], [0], True),
            ("odd", [], [start, 1 - start], model == "graph"),
            ("period-four", [1], [0, 0, 0, 1], model == "graph"),
            ("redundant-period", [1, 0, 0, 0, 0, 1], [1, 0] * 3, model == "graph"),
            ("period-three", [0, 1], [0, 1, 1], False),
        ]
        for n in sorted({start, 3, 4}):
            objects = universe(model, n)
            if model == "graph":
                objects += [graph(1, [(0, n)]), graph(1, [(0, n), (n, min(1, n - 1))])]
            else:
                objects += [[0, 0], [1, 1] if n else [0]]
            for name, prefix, period, bounded in names:
                candidates = [
                    {"weight": ["-1/2", "-1/2", 0, 2, 2][i % 5], "object": obj}
                    for i, obj in enumerate(objects + objects[:2])
                ]
                yield f"{model}-{n}-{name}", bounded, {
                    "model": model, "n": n, "predicate": {"prefix": prefix, "period": period},
                    "candidates": candidates, "queries": objects,
                }
        yield f"{model}-empty-family", True, {
            "model": model, "n": start, "predicate": {"prefix": [], "period": [1]},
            "candidates": [], "queries": universe(model, start),
        }


def benchmark_fixtures():
    rng = random.Random(338)
    for model, n in (("graph", 6), ("graph", 7), ("binary", 5)):
        def sample():
            if model == "binary":
                return [rng.randrange(1 << n) for _ in range(rng.randrange(n + 1))]
            return graph(edges=[(a, b) for a, b in combinations(range(n), 2) if rng.randrange(5) == 0])

        yield f"{model}-{n}-benchmark", True, {
            "model": model, "n": n, "predicate": {"prefix": [0] * (model == "binary") + [1], "period": [0]},
            "candidates": [{"weight": i % 7, "object": sample()} for i in range(60)],
            "queries": [sample() for _ in range(40)],
        }


def main():
    if len(sys.argv) == 3:
        with open(sys.argv[1]) as f:
            instance = json.load(f)
        with open(sys.argv[2]) as f:
            result = json.load(f)
        verify(instance, result)
        print("native optima and summary verified")
        return
    assert len(sys.argv) == 1
    records = []
    cover = {"queries": 0, "infeasible": 0}
    for name, bounded, instance in [*fixtures(), *benchmark_fixtures()]:
        methods = ["factor", "ordinary", "full", "dedup", "native"]
        trials = {method: [] for method in methods}
        for trial in range(3 if name.endswith("benchmark") else 1):
            for method in methods[trial:] + methods[:trial]:
                result = solve(instance, method)
                verify(instance, result)
                assert result["bounded_exponential"] == bounded
                trials[method].append(result)
        basic = trials["factor"][0]
        assert basic["kept"] == trials["full"][0]["kept"] == trials["ordinary"][0]["kept"]
        assert basic["features"] == trials["ordinary"][0]["features"]
        assert len(basic["kept"]) <= basic["rank"]
        cover["queries"] += len(basic["answers"])
        cover["infeasible"] += basic["answers"].count(None)
        if name.endswith("benchmark"):
            records.append({
                "case": name, "rank": basic["rank"],
                "methods": {
                    method: {
                        "features": results[0]["features"], "kept": len(results[0]["kept"]),
                        "ns": {p: median(row["ns"][p] for row in results) for p in basic["ns"]},
                    } for method, results in trials.items()
                },
            })
    print(json.dumps({
        "python": platform.python_version(), "platform": platform.platform(),
        "exhaustive_matrix_ranks": exhaust_ranks(),
        "weighted_cases": len(list(fixtures())) + len(list(benchmark_fixtures())),
        **cover, "benchmarks": records,
    }, indent=2))


if __name__ == "__main__":
    main()
