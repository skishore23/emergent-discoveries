"""Verify original native wiring intervals and compare normalizations independently."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from copy import deepcopy
from hashlib import sha256
from importlib import import_module
import json
from pathlib import Path
import sys

from development import direct_odd_obstructions, exact_named
from periodic_reference import capacity_summary, cycle_inequality, flow_optimum


def check_certificate(tables, result, expand):
    total = capacity_summary(tables)
    k = len(tables)
    assigned = defaultdict(list)
    observed = [[[0, 0], [0, 0]] for _ in tables]
    wiring = {}
    fixed = 0
    two = 0
    common = set()
    if expand and total > 6:
        raise ValueError("original named expansion limit")
    for block in result["blocks"]:
        copies, visits = block["copies"], block["visits"]
        assert type(copies) is int and copies > 0
        assert len(visits) in (k, 2 * k)
        assert len({(position % k, state) for position, (state, _) in enumerate(visits)}) == len(visits)
        if len(visits) == k:
            fixed += copies
        else:
            two += copies
            parity_word = tuple(visits[i][0] ^ visits[i + 1][0] for i in range(k))
            assert sum(parity_word) % 2
            assert all(visits[i][0] == (1 ^ visits[k + i][0]) for i in range(k))
            common.add(parity_word)
        for position, (state, start) in enumerate(visits):
            target, target_start = visits[(position + 1) % len(visits)]
            layer = position % k
            assert type(state) is int and state in (0, 1)
            assert type(start) is int and start >= 0
            assigned[layer, state].append((start, start + copies))
            observed[layer][state][target] += copies
            if expand:
                for offset in range(copies):
                    original = (layer, state, start + offset)
                    assert original not in wiring
                    wiring[original] = ((layer + 1) % k, target, target_start + offset)
    assert observed == tables
    assert fixed == result["fixed"] and fixed + 2 * two == total and len(common) <= 1
    for layer, matrix in enumerate(tables):
        for state, row in enumerate(matrix):
            position = 0
            for start, end in sorted(assigned[layer, state]):
                assert start == position
                position = end
            assert position == sum(row)
    if fixed < total:
        word = result["upper_word"]
        assert isinstance(word, list) and len(word) == k and all(type(bit) is int and bit in (0, 1) for bit in word)
        assert sum(word) % 2 == 1 and common == {tuple(word)}
        assert sum(tables[index][state][state ^ bit ^ 1]
                   for index, bit in enumerate(word) for state in (0, 1)) == fixed
    else:
        assert result["upper_word"] is None and two == 0
    if expand:
        assert len(wiring) == total * k and set(wiring) == set(wiring.values())
        image = Counter()
        for start in wiring:
            if start[0] == 0:
                position = start
                for _ in range(k):
                    position = wiring[position]
                returned = position == start
                image[returned] += 1
                for _ in range(k):
                    position = wiring[position]
                assert position == start
        assert image[True] == result["fixed"]
    return {"native_one_period_slots": fixed, "native_two_period_orbits": two,
            "named_links_expanded": len(wiring), "integer_interval_blocks": len(result["blocks"])}


def check_forced_aggregate(tables, result, word, bound, total):
    if bound > total:
        return False
    size = len(tables)
    expected = Counter()
    for layer, bit in enumerate(word):
        preferred_prefix = sum(word[:layer]) % 2
        for source in (0, 1):
            units = tables[layer][source][source ^ bit ^ 1]
            if not units:
                continue
            state = source ^ preferred_prefix
            route = []
            for original_layer, switch in enumerate(word):
                route.append(state)
                state ^= switch ^ (original_layer == layer)
            expected[tuple(route)] += units
    if total > bound:
        route = []
        state = 0
        for bit in word + word:
            route.append(state)
            state ^= bit
        assert (total - bound) % 2 == 0
        expected[tuple(route)] += (total - bound) // 2
    observed = Counter()
    for block in result["blocks"]:
        route = tuple(state for state, start in block["visits"])
        if len(route) == 2 * size and route[0] == 1:
            route = route[size:] + route[:size]
        observed[route] += block["copies"]
    assert observed == expected
    return True


def check_tampering(tables, result):
    mutations = []
    changed_count = deepcopy(result)
    changed_count["blocks"][0]["copies"] += 1
    mutations.append(changed_count)
    wrong_offset = deepcopy(result)
    wrong_offset["blocks"][0]["visits"][0][1] += 1
    mutations.append(wrong_offset)
    wrong_certificate = deepcopy(result)
    wrong_certificate["fixed"] += 1
    mutations.append(wrong_certificate)
    if result["upper_word"] is not None:
        wrong_word = deepcopy(result)
        wrong_word["upper_word"][0] ^= 1
        mutations.append(wrong_word)
    rejected = 0
    for modified in mutations:
        try:
            check_certificate(tables, modified, False)
        except AssertionError:
            rejected += 1
        else:
            raise AssertionError("invalid native interval certificate was accepted")
    return rejected


def compare(case, solve):
    tables = case["tables"]
    total = capacity_summary(tables)
    assert 3 <= len(tables) <= 63 and total.bit_length() <= 240
    result, mechanism = solve(deepcopy(tables))
    checks = check_certificate(tables, result, case["enumerate_slots"])
    ordinary, bound, word = cycle_inequality(tables)
    assert checks["native_one_period_slots"] == ordinary
    forced_aggregate = check_forced_aggregate(tables, result, word, bound, total)
    exact_word_enumeration = len(tables) <= 12
    if exact_word_enumeration:
        enumerate_bound, _ = direct_odd_obstructions(tables)
        assert enumerate_bound == bound
    native = None
    if case["native_control"] == "integer":
        value, flow = flow_optimum(tables)
        assert value == checks["native_one_period_slots"], case["name"]
        native = {"value": value, "origin_flows": flow}
    rational = None
    if case["rational_control"]:
        value, _ = flow_optimum(tables, False)
        assert value == ordinary
        rational = str(value)
    exhaustive = None
    if case["enumerate_slots"]:
        assert total <= 6
        exhaustive = exact_named(tables)
        assert exhaustive["optimal_fixed"] == ordinary, case["name"]
    mutations = check_tampering(tables, result) if total else 0
    return {"name": case["name"], "group": case["group"], "total": total,
            "periods": len(tables), "result": result, "checks": checks, "mechanism": mechanism,
            "native_integer_control": native, "native_rational_value": rational,
            "native_exhaustive_control": exhaustive, "ordinary_parity": {"value": ordinary, "word": word},
            "enumerated_odd_words": (1 << (len(tables) - 1)) if exact_word_enumeration else 0,
            "forced_aggregate_checked": forced_aggregate, "mutations_rejected": mutations}


def main():
    parser = ArgumentParser()
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    source = args.candidate.resolve()
    sys.path.insert(0, str(source.parent))
    candidate = import_module(source.stem)
    payload = args.packet.read_bytes()
    packet = json.loads(payload)
    assert len(packet) <= 40
    rows = [compare(case, candidate.solve) for case in packet]
    group = {row["name"]: row for row in rows}
    assert len({group[name]["result"]["fixed"] for name in (
        "repeat-mixed-lift", "rotated-mixed-lift", "relabeled-mixed-lift")}) == 1
    summary = {"configurations": len(rows), "groups": sorted({row["group"] for row in rows}),
               "integer_flow_checks": sum(row["native_integer_control"] is not None for row in rows),
               "rational_flow_checks": sum(row["native_rational_value"] is not None for row in rows),
               "native_full_enumerations": sum(row["native_exhaustive_control"] is not None for row in rows),
               "original_named_links": sum(row["checks"]["named_links_expanded"] for row in rows),
               "native_interval_blocks": sum(row["checks"]["integer_interval_blocks"] for row in rows),
               "odd_words_exhaustively_checked": sum(row["enumerated_odd_words"] for row in rows),
               "forced_aggregate_checks": sum(row["forced_aggregate_checked"] for row in rows),
               "nonzero_deficits": sum(row["checks"]["native_two_period_orbits"] != 0 for row in rows),
               "mutations_rejected": sum(row["mutations_rejected"] for row in rows),
               "max_original_slots": max(row["total"] for row in rows)}
    print(json.dumps({"summary": summary, "packet_sha256": sha256(payload).hexdigest(), "cases": rows},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
