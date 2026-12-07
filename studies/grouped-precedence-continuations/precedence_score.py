"""Frozen independent replay of original precedence, cycles and frontier uses."""

from argparse import ArgumentParser
from copy import deepcopy
from hashlib import sha256
from importlib import import_module
from itertools import product
import json
from pathlib import Path
import sys

from development import matrix_rank, topological_order
from precedence_reference import independent_native, oriented, original_settings, verify_native_cycle, verify_native_order


def native_expansion(raw):
    """Read the declared identities directly rather than using the candidate compiler."""
    labels = list(raw["junctions"])
    vertices = set(labels)
    records = [{"id": "system/return", "u": labels[-1], "v": labels[0],
                "control": None, "value": None}]
    for stage_index, stage in enumerate(raw["stages"]):
        for route in stage:
            positions = list(enumerate(route["links"]))
            internal = [f"{route['name']}/{index}/next" for index, _ in positions[:-1]]
            points = [labels[stage_index], *internal, labels[stage_index + 1]]
            vertices.update(internal)
            for (index, literal), incoming, outgoing in zip(positions, points, points[1:]):
                prefix = f"{route['name']}/{index}"
                if literal is None:
                    edges = [(f"{prefix}/fixed", incoming, outgoing, None, None)]
                else:
                    a, b = f"{prefix}/a", f"{prefix}/b"
                    vertices.update({a, b})
                    edges = [(f"{prefix}/in", incoming, a, None, None),
                             (f"{prefix}/compare", a, b, literal[0], literal[1]),
                             (f"{prefix}/out", b, outgoing, None, None)]
                records.extend({"id": name, "u": source, "v": target, "control": bit, "value": value}
                               for name, source, target, bit, value in edges)
    assert len(vertices) <= 2000 and len(records) <= 6000
    return sorted(vertices), records


def native_formula(formula):
    variables = sorted({abs(literal) for clause in formula for literal in clause})
    for choices in product((False, True), repeat=len(variables)):
        values = dict(zip(variables, choices))
        if all(any(values[abs(literal)] == (literal > 0) for literal in clause) for clause in formula):
            return True
    return False


def validate_frontier(raw, width):
    """Choose each actual named route prefix/suffix and evaluate the original graph."""
    rows = []
    for left in range(1 << width):
        row = []
        for right in range(1 << width):
            chosen = deepcopy(raw)
            chosen["stages"] = [[variants[(mask >> index) & 1]]
                                for mask, start_stage in ((left, 0), (right, width))
                                for index, variants in enumerate(raw["stages"][start_stage:start_stage + width])]
            vertices, records = native_expansion(chosen)
            native = original_settings(vertices, records, raw["baseline"])
            succeeds = native["minimum"] is not None
            assert succeeds == (left & right == 0)
            row.append(int(succeeds))
        rows.append(row)
    assert len(set(map(tuple, rows))) == (1 << width)
    assert matrix_rank(rows, 2) == matrix_rank(rows, 3) == (1 << width)
    return {"width": width, "classes": len(rows), "named_continuations": len(rows)**2,
            "rank_f2": len(rows), "rank_f3": len(rows)}


def score(case, model, candidate, verifier):
    raw = case["instance"]
    data = model.expand(deepcopy(raw))
    vertices, records = native_expansion(raw)
    baseline = raw["baseline"]
    result = candidate.solve(data)
    native = independent_native(vertices, records, baseline)
    direct = original_settings(vertices, records, baseline) if len(baseline) <= 11 else None
    assert native["minimum"] == result["minimum"], (case["id"], native, result)
    if direct is not None:
        assert direct["minimum"] == native["minimum"]
    formula = case.get("formula")
    if formula is not None:
        assert native_formula(formula) == (native["minimum"] is not None)
    within = result["minimum"] is not None and result["minimum"] <= raw["budget"]
    assert result["within_budget"] == within
    checked_cycles = 0
    rejected_mutations = 0
    if result["minimum"] is not None:
        setting = result["setting"]
        assert set(setting) == set(baseline) and all(type(bit) is int and bit in (0, 1) for bit in setting.values())
        assert sum(setting[name] != baseline[name] for name in baseline) == result["minimum"]
        verify_native_cycle(records, setting, result["cycle"])
        checked_cycles = 1
        invalid = list(result["cycle"][:-1])
        try:
            verify_native_cycle(records, setting, invalid)
        except AssertionError:
            rejected_mutations += 1
        else:
            raise AssertionError("missing cycle record passed original replay")
    else:
        assert result["setting"] is None and result["cycle"] is None
    safe_checks = []
    if direct is not None:
        for row in direct["native_safe_samples"]:
            witness = verifier.order(data.vertices, verifier.oriented(data.records, row["setting"]))
            # Some verifiers return a named witness pair with cycle and order.
            if isinstance(witness, tuple) and len(witness) == 2:
                witness = witness[0]
            verify_native_order(vertices, records, row["setting"], witness)
            safe_checks.append({"setting": row["setting"], "order": list(witness)})
    frontier = None
    if case["id"] in ("separated-frontier-2", "separated-frontier-4"):
        frontier = validate_frontier(raw, len(baseline))
    width_observed = data.width
    if case["id"].startswith("separated-frontier-"):
        assert width_observed == len(baseline)
    if case["id"].startswith("interleaved-frontier-"):
        assert width_observed == 1
    return {"id": case["id"], "group": case["group"], "original_vertices": len(vertices),
            "original_records": len(records), "candidate": result, "native": native, "exhaustive": direct,
            "frontier": frontier, "registered_width": width_observed, "checked_cycles": checked_cycles,
            "named_safe_orders": safe_checks, "mutations_rejected": rejected_mutations,
            "direct_formula_truth_checked": formula is not None}


def main():
    parser = ArgumentParser()
    parser.add_argument("--candidate-dir", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.candidate_dir.resolve()))
    model, candidate, verifier = (import_module(name) for name in ("model", "candidate", "verifier"))
    packet = args.packet.read_bytes()
    payload = json.loads(packet)
    assert len(payload) <= 45
    checks = [score(case, model, candidate, verifier) for case in payload]
    summary = {"configurations": len(checks),
               "native_exhaustive_configurations": sum(row["exhaustive"] is not None for row in checks),
               "native_exhaustive_settings": sum(row["exhaustive"]["settings_examined"]
                                                  for row in checks if row["exhaustive"] is not None),
               "named_cycles": sum(row["checked_cycles"] for row in checks),
               "named_safe_orders": sum(len(row["named_safe_orders"]) for row in checks),
               "mutations_rejected": sum(row["mutations_rejected"] for row in checks),
               "formula_transfers": sum(row["direct_formula_truth_checked"] for row in checks),
               "original_prefix_suffix_continuations": sum(row["frontier"]["named_continuations"]
                                                           for row in checks if row["frontier"]),
               "largest_frontier_width": max(row["registered_width"] for row in checks),
               "exact_native_solver_calls": sum(row["native"]["exact_calls"] for row in checks)}
    print(json.dumps({"packet_sha256": sha256(packet).hexdigest(), "summary": summary, "cases": checks},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
