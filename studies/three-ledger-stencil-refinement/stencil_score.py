"""Independent exact source, scale, projection, and native layer verification."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from importlib import import_module
import json
from math import lcm
from pathlib import Path
import sys

import z3

from development import bounded_native, check_original


AXES = ("rows", "columns", "bins")


def reshape(src):
    return {"cells": [(name, *src["cells"][name]) for name in sorted(src["cells"])],
            "quotas": [src[axis] for axis in AXES]}


def finite_satisfiability(solver):
    decision = solver.check()
    if decision not in (z3.sat, z3.unsat):
        raise AssertionError(f"native exact relation check was {decision}: {solver.reason_unknown()}")
    return decision == z3.sat


def equations(matrix, rhs, coordinates, scale):
    return [z3.Sum([factor * value for factor, value in zip(row, coordinates)]) == target * scale
            for row, target in zip(matrix, rhs)]


def reduced_exists(matrix, rhs, scale=None):
    kind = z3.Real if scale is None else z3.Int
    grid = 1 if scale is None else scale
    coordinates = [kind(f"reduced_{index}") for index in range(len(matrix[0]))]
    solver = z3.Solver()
    solver.set(timeout=3500)
    solver.add(*(z3.And(0 <= x, x <= grid) for x in coordinates))
    solver.add(*equations(matrix, rhs, coordinates, grid))
    return finite_satisfiability(solver)


def continuous_bijection(stencil, matrix, rhs, anchors, slots):
    """Check both directions and all cell values, including nonunique fibers."""
    native = {row[0]: z3.Real(f"cell-{index}") for index, row in enumerate(stencil["cells"])}
    coords = [native[name] for name in anchors]
    solver = z3.Solver()
    solver.set(timeout=3500)
    solver.add(*(z3.And(0 <= value, value <= 1) for value in native.values()))
    source_rows = []
    for dimension, groups in enumerate(stencil["quotas"], 1):
        for group, quota in groups.items():
            source_rows.append(z3.Sum([native[cell[0]] for cell in stencil["cells"] if cell[dimension] == group]) == quota)
    solver.add(*source_rows)
    reduced = equations(matrix, rhs, coords, 1)
    identities = [native[name] == (1 - coords[index] if (copy == "mirror") != (polarity == "neg")
                                   else coords[index]) for name, (index, copy, polarity) in slots.items()]
    solver.push()
    solver.add(z3.Not(z3.And(*reduced, *identities)))
    assert not finite_satisfiability(solver)
    solver.pop()
    reverse = z3.Solver()
    reverse.set(timeout=3500)
    reverse.add(*(z3.And(0 <= value, value <= 1) for value in coords))
    reverse.add(*reduced, *identities, z3.Not(z3.And(*source_rows)))
    assert not finite_satisfiability(reverse)


def structure(source, case):
    row_degree = Counter(row[0] for row in source["cells"].values())
    col_degree = Counter(row[1] for row in source["cells"].values())
    bin_degree = Counter(row[2] for row in source["cells"].values())
    assert set(row_degree.values()) == set(col_degree.values()) == {2}
    assert set(source["rows"].values()) == set(source["columns"].values()) == {1}
    assert len(source["cells"]) <= 1024
    if case["group"] == "dyadic-refinement":
        assert len(source["cells"]) == 8 * len(case["matrix"][0])
        assert max(bin_degree.values()) <= 3
    if case["group"] == "arbitrary-ordered-divisors":
        assert max(bin_degree.values()) <= 4
    return {"cells": len(source["cells"]), "max_bin_degree": max(bin_degree.values())}


def renamed_source(source):
    renamed_labels = [{key: f"renamed-{axis}-{index}" for index, key in enumerate(reversed(list(source[axis])))}
                      for axis in AXES]
    remap = {key: f"renamed-cell-{index}" for index, key in enumerate(reversed(list(source["cells"])))}
    result = {axis: {mapping[key]: value for key, value in source[axis].items()}
              for axis, mapping in zip(AXES, renamed_labels)}
    result["cells"] = {remap[cell]: [labels[label] for labels, label in zip(renamed_labels, source["cells"][cell])]
                       for cell in reversed(list(source["cells"]))}
    return result, remap


def case_score(case, compiler, native_check, reducer):
    matrix, rhs = case["matrix"], case["rhs"]
    try:
        source, slots, anchors = compiler.compile_system(len(matrix[0]), list(zip(matrix, rhs)))
    except compiler.ImpossibleEquation as error:
        assert case["compile_refusal"] and not reduced_exists(matrix, rhs)
        return {"id": case["id"], "group": case["group"], "refusal": str(error)}
    assert not case["compile_refusal"]
    counts = structure(source, case)
    stencil = reshape(source)
    continuous_bijection(stencil, matrix, rhs, anchors, slots)
    real = bounded_native(stencil, 1, integer=False)
    assert bool(real is not None) == case["real_feasible"] == reduced_exists(matrix, rhs)
    pairs = []
    if real is not None:
        assert real["unique"] == case["unique"]
        for a, b in ((0, 1), (0, 2), (1, 2)):
            witness = bounded_native(stencil, 1, (a, b))
            check_original(stencil, 1, witness, (a, b))
            pairs.append({"axes": [AXES[a], AXES[b]], "native_counts": witness})
    factor = None
    if case["unique"]:
        factor = lcm(*(value.denominator for value in real["values"].values()))
        assert factor == case["factor"]
    renamed, original_to_translated = renamed_source(source)
    optimized = reducer.ReducedStencil(renamed)
    if case["unique"]:
        assert optimized.factor == factor
    checked = []
    mutations = 0
    for q in case["scales"]:
        assert 0 < q and q.bit_length() <= 128
        answer = bounded_native(stencil, q)
        assert (answer is not None) == reduced_exists(matrix, rhs, q)
        if factor is not None:
            assert (answer is not None) == (q % factor == 0)
        proposed = optimized.query(q)
        assert (proposed is not None) == (answer is not None)
        record = {"q": q, "joint_feasible": answer is not None}
        if proposed is not None:
            translated_back = {key: proposed[value] for key, value in original_to_translated.items()}
            check_original(stencil, q, translated_back)
            if case["unique"]:
                assert translated_back == answer
        if answer is not None:
            check_original(stencil, q, answer)
            decoded = compiler.decode_counts(anchors, answer, q)
            assert all(sum(factor * value for factor, value in zip(row, decoded)) == target
                       for row, target in zip(matrix, rhs))
            lifted = compiler.encode_counts(slots, decoded, q)
            assert lifted == answer
            check_original(stencil, q, lifted)
            intervals = compiler.layer_intervals(lifted)
            assert set(intervals) == set(lifted)
            assert all(intervals[name] == [0, count] for name, count in lifted.items())
            for index in (0, q - 1):
                binary_layer = {name: int(low <= index < high) for name, (low, high) in intervals.items()}
                assert all(value in (0, 1) for value in binary_layer.values())
            valid = native_check.replay(source, q, lifted, intervals=intervals)
            assert valid is not False
            record.update(named_counts=lifted, original_intervals=intervals)
            modified = lifted.copy()
            first = next(iter(modified))
            modified[first] += 1
            try:
                check_original(stencil, q, modified)
            except AssertionError:
                mutations += 1
            else:
                raise AssertionError("original ledger accepted a damaged named count")
        checked.append(record)
    return {"id": case["id"], "group": case["group"], **counts, "factor": factor, "paired_native": pairs,
            "scale_results": checked, "mutations_rejected": mutations, "continuous_bijection": True}


def main():
    parser = ArgumentParser()
    parser.add_argument("--candidate-dir", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.candidate_dir.resolve()))
    compiler = import_module("stencil")
    native_check = import_module("native_verify")
    reducer = import_module("cycle_reduce")
    bytes_ = args.packet.read_bytes()
    packet = json.loads(bytes_)
    assert len(packet) <= 25
    cases = [case_score(case, compiler, native_check, reducer) for case in packet]
    valid = [case for case in cases if "continuous_bijection" in case]
    summary = {"configurations": len(cases), "compiled": len(valid), "compile_refusals": len(cases) - len(valid),
               "exact_pair_original_witnesses": sum(len(case["paired_native"]) for case in valid),
               "bilateral_real_bijections": len(valid),
               "exact_native_scale_decisions": sum(len(case["scale_results"]) for case in valid),
               "joint_feasible_named_witnesses": sum(row["joint_feasible"] for case in valid for row in case["scale_results"]),
               "mutations_rejected": sum(case["mutations_rejected"] for case in valid),
               "maximum_scale_probe": max(row["q"] for case in valid for row in case["scale_results"]),
               "greatest_least_refinement": max(case["factor"] or 0 for case in valid)}
    print(json.dumps({"packet_sha256": sha256(bytes_).hexdigest(), "summary": summary, "cases": cases},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
