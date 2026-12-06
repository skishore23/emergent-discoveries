"""Independent algebraic and original-station checks for a frozen cycle embedding."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
import sys
from time import process_time_ns

import z3

from quota_reference import (
    check_anchored_lift, grouped_orbits, marginal_counts, model_feasible, paired_profile, placements,
)


def layout_constraints(layout):
    sigma, lengths, rounds = layout
    assert set(sigma) == set(range(len(sigma)))
    columns = [grouped_orbits(sigma)]
    rhs = [[lengths[group[0]] for group in columns[0]]]
    for matching, targets in rounds:
        edited = paired_profile(sigma, matching)
        columns.append(edited)
        rhs.append([targets[group[0]] for group in edited])
    assert len(columns) == len(rhs) == 3
    return columns, rhs


def check_multisets(case, layout, groups, lengths):
    edges, quota = case["triples"], case["quota"]
    m = len(edges)
    assert len(layout[0]) == 4 * m
    for axis, (orbits, right) in enumerate(zip(groups, lengths, strict=True)):
        found = Counter(
            (tuple(sorted(i for i in group if i < m)), total - len(group))
            for group, total in zip(orbits, right, strict=True)
        )
        expected = Counter(
            (tuple(i for i, edge in enumerate(edges) if edge[axis] == vertex), value)
            for vertex, value in enumerate(quota[axis])
        )
        assert all(found[key] == value for key, value in expected.items())
        assert all(not variables and gap == 0 for variables, gap in found - expected)
    assert all(
        len(group) == total
        for group, total in zip(groups[0], lengths[0], strict=True)
        if any(dart >= m for dart in group)
    )
    assert sum(len(group) for group in groups[0]) == 4 * m


def check_rational(groups, lengths, extras):
    assert all(value >= 0 for value in extras)
    for layer, margins in zip(groups, lengths, strict=True):
        for group, margin in zip(layer, margins, strict=True):
            assert sum(extras[dart] + 1 for dart in group) == margin


def native_count(layout, groups, margins, cap):
    sigma, _, rounds = layout
    original_cycles, lengths = groups[0], margins[0]
    if any(length < len(group) for group, length in zip(original_cycles, lengths, strict=True)):
        return None
    count = prod(comb(length - 1, len(group) - 1)
                 for group, length in zip(original_cycles, lengths, strict=True))
    if count > cap:
        return None
    lists = [[] for _ in original_cycles]
    for index, (cycle, length) in enumerate(zip(original_cycles, lengths, strict=True)):
        for placed in combinations(range(1, length), len(cycle) - 1):
            cuts = (0, *placed, length)
            lists[index].append({dart: cuts[i+1] - cuts[i] for i, dart in enumerate(cycle)})
    accepted = 0
    for choice in product(*lists):
        gaps = {key: value for row in choice for key, value in row.items()}
        try:
            check_anchored_lift(sigma, [row[0] for row in rounds], lengths,
                                margins[1:], [gaps[i] for i in range(len(sigma))])
        except AssertionError:
            pass
        else:
            accepted += 1
    return {"visited": count, "feasible_count": accepted}


def check_case(module, case):
    edges, quota = case["triples"], case["quota"]
    started = process_time_ns()
    source_integer = model_feasible(quota, edges, integer=True, solver_module=z3)
    source_rational = model_feasible(quota, edges, integer=False, solver_module=z3)
    original_solved = process_time_ns()
    layout = module.embed(edges, quota)
    groups, lengths = layout_constraints(layout)
    check_multisets(case, layout, groups, lengths)
    embedded = process_time_ns()
    integer = module.joint(layout, True)
    rational = module.joint(layout, False)
    jointly = process_time_ns()
    assert (integer is None) == (source_integer is None)
    assert (rational is None) == (source_rational is None)
    m = len(edges)
    if rational is not None:
        rational = [Fraction(value) for value in rational]
        assert all(value == 0 for value in rational[m:])
        assert marginal_counts(quota, edges, rational[:m]) == quota
        check_rational(groups, lengths, rational)
        check_rational(groups, lengths, [*source_rational, *([0] * (3*m))])
    if integer is not None:
        assert all(value == 0 for value in integer[m:])
        assert marginal_counts(quota, edges, integer[:m]) == quota
        sigma, _, rounds = layout
        check_anchored_lift(sigma, [round_[0] for round_ in rounds], lengths[0], lengths[1:],
                            [value + 1 for value in integer])
        check_anchored_lift(sigma, [round_[0] for round_ in rounds], lengths[0], lengths[1:],
                            [*[value.numerator + 1 for value in source_integer], *([1] * (3*m))])
        assert module.replay(layout, integer) is not None
    native = native_count(layout, groups, lengths, 4_000)
    if native is not None:
        direct_count = sum(1 for _ in placements(quota, edges))
        assert direct_count == native["feasible_count"]
        assert bool(direct_count) == (integer is not None)
    flowed = [module.flow(layout, j) for j in (0, 1)]
    for j, observed in enumerate(flowed):
        alternatives_only = module.joint(layout, True, (j,))
        assert (alternatives_only is not None) == observed
    finished = process_time_ns()
    assert finished - started < 15 * 10**9
    return {
        "id": case["id"], "integer": integer, "rational": rational,
        "native_counts": native, "flow": flowed, "original_station_count": sum(lengths[0]),
        "darts": len(layout[0]),
        "cpu_ns": {"source_joint": original_solved - started, "embed_and_incidence_check": embedded - original_solved,
                   "native_joint": jointly - embedded, "original_verification_and_flows": finished - jointly},
    }


def main():
    import importlib.util

    candidate, packet, output = map(Path, sys.argv[1:])
    spec = importlib.util.spec_from_file_location("candidate", candidate)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    with output.open("x") as stream:
        for case in json.loads(packet.read_bytes())["cases"]:
            result = check_case(module, case)
            print(json.dumps(result, default=str), file=stream, flush=True)
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    assert rss <= (512 * 2**20 if sys.platform == "darwin" else 512 * 1024)


if __name__ == "__main__":
    main()
