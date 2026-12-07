"""Deterministic development and prospective replay entry point."""

import argparse
from itertools import product
import json
from pathlib import Path
from random import Random
from time import process_time_ns

from control_flow import parity_separation, solve as solve_flow
from grouped import normalize, solve
from model import encode
from native import expanded_successors, tiny_optimum, verify


def from_routes(k, routes):
    tables = [[[0, 0], [0, 0]] for _ in range(k)]
    for route, copies in routes:
        for j, state in enumerate(route):
            tables[j % k][state][route[(j + 1) % len(route)]] += copies
    return tables


def odd_route(word):
    route = []
    state = 0
    for bit in word * 2:
        route.append(state)
        state ^= bit
    return route


def explicit_replay(tables, result):
    k = len(tables)
    wire = expanded_successors(tables, result)
    expected_ids = {(i, s, j) for i, tab in enumerate(tables) for s in (0, 1)
                    for j in range(sum(tab[s]))}
    assert set(wire) == set(wire.values()) == expected_ids
    observed = [[[0, 0], [0, 0]] for _ in tables]
    for (i, s, _), (j, t, _) in wire.items():
        assert j == (i + 1) % k
        observed[i][s][t] += 1
    assert observed == tables
    count = 0
    for slot in wire:
        if slot[0] == 0:
            successor = slot
            for _ in range(k):
                successor = wire[successor]
            count += successor == slot
    assert count == result["fixed"]
    return len(wire)


def audit(case, flow_required=False):
    tables = case["tables"]
    total = sum(map(sum, tables[0]))
    k = len(tables)
    start = process_time_ns()
    result, grouped_stats = solve(tables)
    grouped_ns = process_time_ns() - start
    start = process_time_ns()
    fixed = verify(tables, result)
    verify_ns = process_time_ns() - start
    start = process_time_ns()
    assert parity_separation(tables) == fixed
    parity_ns = process_time_ns() - start
    row = {"id": case["id"], "layers": k, "total": total, "fixed": fixed,
           "grouped_blocks": len(result["blocks"]), "grouped_cpu_ns": grouped_ns,
           "verify_cpu_ns": verify_ns, "parity_cpu_ns": parity_ns, **grouped_stats}
    if "expected_fixed" in case:
        assert fixed == case["expected_fixed"]
    if k <= 8 and total <= 8:
        start = process_time_ns()
        row["expanded_slots"] = explicit_replay(tables, result)
        row["expanded_cpu_ns"] = process_time_ns() - start
    if k <= 8 and total <= 5:
        start = process_time_ns()
        expected, distinct = tiny_optimum(tables)
        assert fixed == expected
        row["tiny_returns"] = distinct
        row["tiny_cpu_ns"] = process_time_ns() - start
    if flow_required:
        start = process_time_ns()
        try:
            ordinary, stats = solve_flow(tables)
        except TimeoutError:
            row["flow_status"] = "timeout_or_unproved"
        else:
            assert verify(tables, ordinary, require_upper=False) == fixed
            if fixed < total:
                assert route_multiset(result, k) == route_multiset(ordinary, k)
                row["forced_aggregate_agrees"] = True
            row.update(flow_status="verified", flow_blocks=len(ordinary["blocks"]), **stats)
        row["flow_cpu_ns"] = process_time_ns() - start
    return row, result


def route_multiset(result, k):
    counts = {}
    for block in result["blocks"]:
        states = tuple(state for state, _ in block["visits"])
        if len(states) == 2 * k:
            states = min(states, states[k:] + states[:k])
        counts[states] = counts.get(states, 0) + block["copies"]
    return counts


def development():
    yield {"id": "six", "tables": [[[3, 0], [0, 3]]] * 2 + [[[1, 2], [2, 1]]],
           "expected_fixed": 2}
    yield {"id": "distinct-odd", "tables": from_routes(3, [
        (odd_route([1, 0, 0]), 1), (odd_route([0, 1, 0]), 1)]), "expected_fixed": 4}
    yield {"id": "mixed", "tables": from_routes(3, [
        (odd_route([1, 0, 0]), 1), ([0, 0, 1], 1)]), "expected_fixed": 3}
    yield {"id": "repeated-mixed-odd-scale", "tables": from_routes(5, [
        (odd_route([1, 0, 0, 0, 0]), 3), ([0, 0, 1, 0, 1], 1)]),
           "expected_fixed": 5}
    yield {"id": "large-count", "tables": from_routes(3, [
        (odd_route([1, 0, 0]), 1 << 180), ([0, 0, 0], 1)]), "expected_fixed": 1}
    yield {"id": "empty", "tables": from_routes(3, []), "expected_fixed": 0}
    asym = [[[2, 1], [0, 0]], [[2, 0], [1, 0]], [[3, 0], [0, 0]]]
    yield {"id": "vacant-state", "tables": asym, "expected_fixed": 3}
    six = [[[3, 0], [0, 3]], [[3, 0], [0, 3]], [[1, 2], [2, 1]]]
    flips = [0, 1, 0]
    renamed = [[[t[s ^ flips[i]][u ^ flips[(i + 1) % 3]] for u in (0, 1)]
                for s in (0, 1)] for i, t in enumerate(six)]
    yield {"id": "rotated-renamed", "tables": renamed[1:] + renamed[:1], "expected_fixed": 2}
    yield {"id": "long-large-lift", "tables": from_routes(256, [
        (odd_route([1] + [0] * 255), 1 << 240), ([0] * 256, 1)]), "expected_fixed": 1}
    rng = Random(2101)
    for index in range(60):
        k = rng.randint(3, 12)
        routes = []
        for _ in range(rng.randint(1, 8)):
            length = k * rng.randint(1, 2)
            routes.append(([rng.randrange(2) for _ in range(length)], rng.randint(1, 3)))
        yield {"id": f"generated-{index:02d}", "tables": from_routes(k, routes)}


def tiny_tables():
    for total in range(4):
        tables = []
        for a, b, c in product(range(total + 1), repeat=3):
            if a + b + c <= total:
                tables.append((a + b, a + c, [[a, b], [c, total - a - b - c]]))
        for first, second, third in product(tables, repeat=3):
            if first[1] == second[0] and second[1] == third[0] and third[1] == first[0]:
                yield [first[2], second[2], third[2]]


def development_rewires():
    examples = [
        (3, [(odd_route([1, 0, 0]), 1), (odd_route([0, 1, 0]), 1)], 4,
         "odd_pair_batches", 1),
        (3, [(odd_route([1, 0, 0]), 1), ([0, 0, 1], 1)], 3, "mixed_batches", 1),
        (5, [(odd_route([1, 0, 0, 0, 0]), 3), ([0, 0, 1, 0, 1], 1)], 5,
         "mixed_batches", 2),
        (3, [(odd_route([1, 0, 0]), 1), ([0, 0, 1], 2)], 4, "mixed_batches", 1),
    ]
    rows = []
    for k, source, fixed, counter, expected_batches in examples:
        tables = from_routes(k, source)
        routes, stats = normalize(k, ((tuple(route), count) for route, count in source))
        result = encode(tables, routes, None)
        assert verify(tables, result, require_upper=False) == fixed == parity_separation(tables)
        assert explicit_replay(tables, result) == k * sum(map(sum, tables[0]))
        assert stats[counter] == expected_batches
        rows.append({"fixed": fixed, **stats})
    return rows


def development_mutations():
    tables = [[[3, 0], [0, 3]]] * 2 + [[[1, 2], [2, 1]]]
    result, _ = solve(tables)
    changes = [
        lambda r: r.update(fixed=3),
        lambda r: r.update(upper_word=[0, 0, 0]),
        lambda r: r.update(upper_word=None),
        lambda r: r["blocks"][0]["visits"][0].__setitem__(1, 1),
        lambda r: r["blocks"].pop(),
    ]
    for change in changes:
        altered = json.loads(json.dumps(result))
        change(altered)
        try:
            verify(tables, altered)
        except ValueError:
            continue
        raise AssertionError("native verifier accepted a faulty witness")
    return len(changes)


def run_cases(cases, output):
    if not isinstance(cases, list) or len(cases) > 512:
        raise ValueError("invalid corpus size")
    if sum(len(case["tables"]) ** 2 for case in cases) > 131072:
        raise ValueError("corpus interval-work budget exceeded")
    rows = []
    witnesses = []
    witness_bytes = 0
    for case in cases:
        row, witness = audit(case, flow_required=True)
        rows.append(row)
        record = json.dumps({"id": case["id"], "witness": witness}, separators=(",", ":"))
        witness_bytes += len(record) + 1
        if witness_bytes > 128 * 1024 * 1024 - 3:
            raise ValueError("corpus witness output budget exceeded")
        witnesses.append(record)
    output.mkdir(parents=True, exist_ok=True)
    (output / "checks.json").write_text(json.dumps(rows, indent=2) + "\n")
    (output / "witnesses.json").write_text("[" + ",".join(witnesses) + "]\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["development", "corpus"])
    parser.add_argument("output", type=Path)
    parser.add_argument("input", type=Path, nargs="?")
    args = parser.parse_args()
    if args.mode == "development":
        run_cases(list(development()), args.output)
        examined = 0
        for i, tables in enumerate(tiny_tables()):
            audit({"id": str(i), "tables": tables})
            examined += 1
        summary = {"exhaustive_balanced_tables": examined, "targeted_exchange_replays":
                   development_rewires(), "rejected_mutations": development_mutations()}
        (args.output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
        print(json.dumps(summary))
    else:
        if args.input is None or args.input.stat().st_size > 16 * 1024 * 1024:
            parser.error("provide a corpus of at most 16 MiB")
        payload = json.loads(args.input.read_text())
        run_cases(payload["cases"] if isinstance(payload, dict) else payload, args.output)


if __name__ == "__main__":
    main()
