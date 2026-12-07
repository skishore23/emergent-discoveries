"""Independent original scale and zero-tariff verification."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from importlib import import_module
import json
from pathlib import Path
import sys

import z3

from development import feasible_native, verify_native


def reduced(generators, scale):
    ordered = sorted(set(generators))
    variables = [z3.Int(f"multiplicity_{index}") for index in range(len(ordered))]
    solver = z3.Solver()
    solver.set(timeout=3000)
    solver.add(*(0 <= value for value in variables))
    solver.add(z3.Sum([d * value for d, value in zip(ordered, variables)]) == scale)
    decision = solver.check()
    if decision == z3.unsat:
        return None
    assert decision == z3.sat, solver.reason_unknown()
    model = solver.model()
    return {d: model.eval(value, model_completion=True).as_long() for d, value in zip(ordered, variables)}


def canonical(generators):
    accepted = []
    for d in sorted(set(generators)):
        if not accepted or reduced(accepted, d) is None:
            accepted.append(d)
    return tuple(accepted)


def native_family(raw):
    return {**dict(zip(("rows", "columns", "bins"), raw["quotas"])), "cells": raw["cells"]}


def validate_shape(raw, available, optimal):
    cells, quotas, tariff = raw["cells"], raw["quotas"], raw["tariff"]
    assert len(cells) <= 2000
    for axis in (0, 1):
        assert set(Counter(group[axis] for group in cells.values()).values()) == {2}
        assert set(quotas[axis].values()) == {1}
    assert max(Counter(group[2] for group in cells.values()).values()) <= 4
    assert len(cells) <= 64 * sum(d.bit_length() for d in set(available) | set(optimal))
    assert len(set(tariff)) == len(tariff) == len(set(available) - set(optimal))
    assert set(tariff) <= set(cells)


def case_score(case, candidate, verifier):
    available, optimal = case["available"], case["optimal"]
    assert all(reduced(available, generator) is not None for generator in optimal)
    source, expressions = candidate.compile_stencil(available, optimal)
    validate_shape(source, available, optimal)
    stencil = native_family(source)
    pairs = {}
    for pair in (("rows", "columns"), ("rows", "bins"), ("columns", "bins")):
        model = feasible_native(stencil, 1, axes=pair)
        assert model is not None
        pairs[",".join(pair)] = model

    checked = []
    for q in case["scales"]:
        assert 1 <= q <= 2_000_000
        row = {"q": q}
        for label, gens, zero in (("feasible", available, False), ("optimal", optimal, True)):
            membership = reduced(gens, q)
            priced = source["tariff"] if zero else ()
            original = feasible_native(stencil, q, zero=priced)
            assert (membership is not None) == (original is not None), (case["id"], q, label)
            row[label] = original is not None
            if membership is not None:
                witness = candidate.lift(source, expressions, q, membership)
                assert all(start == 0 and type(end) is int for start, end in witness.values())
                amounts = {name: end for name, (start, end) in witness.items()}
                verify_native(stencil, q, amounts, zero=priced)
                total_tariff = verifier.verify(source, q, witness, zero=zero)
                assert total_tariff == sum(amounts[name] for name in source["tariff"])
                row[f"{label}_native_witness"] = witness
        checked.append(row)
    assert any(row["optimal"] for row in checked)
    return {"id": case["id"], "group": case["group"], "canonical_A": canonical(available),
            "canonical_B": canonical(optimal), "named_cells": len(source["cells"]),
            "native_pair_witnesses": pairs, "native_scale_checks": checked}


def main():
    parser = ArgumentParser()
    parser.add_argument("--candidate-dir", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.candidate_dir.resolve()))
    candidate = import_module("candidate")
    verifier = import_module("verify")
    payload = args.packet.read_bytes()
    cases = json.loads(payload)
    assert len(cases) <= 10 and all(len(case["scales"]) <= 12 for case in cases)
    rows = [case_score(case, candidate, verifier) for case in cases]
    assert len({(row["canonical_A"], row["canonical_B"]) for row in rows}) == len(rows)
    assert ((3, 5, 7), (5, 7)) not in {(row["canonical_A"], row["canonical_B"]) for row in rows}
    summary = {"distinct_nested_pairs": len(rows), "original_pair_witnesses": sum(len(row["native_pair_witnesses"]) for row in rows),
               "native_scale_queries": sum(len(row["native_scale_checks"]) for row in rows),
               "native_feasibility_decisions": 2 * sum(len(row["native_scale_checks"]) for row in rows),
               "named_feasible_witnesses": sum(check["feasible"] for row in rows for check in row["native_scale_checks"]),
               "named_optimal_witnesses": sum(check["optimal"] for row in rows for check in row["native_scale_checks"]),
               "largest_scale_checked": max(check["q"] for row in rows for check in row["native_scale_checks"])}
    print(json.dumps({"packet_sha256": sha256(payload).hexdigest(), "summary": summary, "cases": rows},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
