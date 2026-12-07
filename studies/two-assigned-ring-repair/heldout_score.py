"""Check every claimed endpoint and all original protected writes."""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path

from repair_reference import cycles_of, replay


def candidate_input(case):
    return {"successor": case["initial"], "ring": case["rings"], "editable": case["editable"]}


def verify_blockage(case, result):
    lock = result["station"]
    assert type(lock) is int and 0 <= lock < len(case["initial"])
    rings, initial, editable = case["rings"], case["initial"], case["editable"]
    assert not editable[lock]
    if result["obstruction"] == "protected_boundary":
        assert rings[lock] != rings[initial[lock]]
    else:
        assert result["obstruction"] == "protected_monochromatic_cycle"
        cycles = cycles_of(initial)
        blocked = next(cycle for cycle in cycles if lock in cycle)
        assert not any(editable[i] for i in blocked)
        assert len({rings[i] for i in blocked}) == 1
        assert any(rings[lock] in {rings[i] for i in other}
                   for other in cycles if other != blocked)


def verify_schedule(case, result):
    endpoint, changed, touched = replay(case["initial"], case["rings"], case["editable"], result["swaps"])
    assert endpoint == result["successor"] and sorted(changed) == result["changed"]
    assert changed == touched
    assert len(result["swaps"]) == result["swap_count"] == case["expected_swaps"]
    assert len(changed) == result["changed_count"] == case["expected_changed"]


def score(case, module):
    prediction = module.solve(candidate_input(case))
    row = {
        "id": case["id"], "family": case["family"], "prediction": prediction,
        "expected_swaps": case["expected_swaps"], "expected_changed": case["expected_changed"],
    }
    if case["expected_swaps"] is None:
        assert prediction["status"] == "infeasible", (case["id"], prediction)
        verify_blockage(case, prediction)
    else:
        assert prediction["status"] == "optimal", (case["id"], prediction)
        verify_schedule(case, prediction)
    return row


def run(module, packet):
    cases = packet["configurations"]
    rows = [score(case, module) for case in cases]
    outcome_counts = dict(Counter(row["prediction"]["status"] for row in rows))
    assert all(key in outcome_counts for key in ("optimal", "infeasible"))
    productive = next(row for row in rows if row["prediction"].get("swap_count", 0) > 0)
    obstructed = next(row for row in rows if row["prediction"]["status"] == "infeasible")
    by_id = {case["id"]: case for case in cases}
    tamper_rejected = 0
    result = productive["prediction"]
    left, right = result["swaps"][0]
    for corrupt in (
        result | {"swaps": [[left,left]] + result["swaps"][1:]},
        result | {"changed_count": result["changed_count"]+1},
        result | {"successor": result["successor"][::-1]},
    ):
        try:
            verify_schedule(by_id[productive["id"]], corrupt)
        except AssertionError:
            tamper_rejected += 1
    try:
        verify_blockage(by_id[obstructed["id"]], obstructed["prediction"] | {"station": -1})
    except AssertionError:
        tamper_rejected += 1
    assert tamper_rejected == 4

    fixture = candidate_input(by_id[productive["id"]])
    count = len(fixture["successor"])
    invalid = [
        fixture | {"successor": [0] * count},
        fixture | {"editable": [1] * count},
        fixture | {"ring": [0] * count},
        fixture | {"successor": [True] + fixture["successor"][1:]},
    ]
    invalid_rejected = 0
    for problem in invalid:
        try:
            module.solve(problem)
        except ValueError:
            invalid_rejected += 1
    assert invalid_rejected == 4
    return {
        "seed": packet["seed"], "configurations": len(rows), "rows": rows,
        "outcomes": outcome_counts,
        "ordinary_compatible_endpoints": sum(case["ordinary_compatible_endpoints"] for case in cases),
        "native_bfs_configurations": sum("native_bfs_visited" in case for case in cases),
        "native_bfs_discovered": sum(case.get("native_bfs_visited", 0) for case in cases),
        "protected_decisions": sum(not all(case["editable"]) for case in cases),
        "tamper_rejections": tamper_rejected, "guard_rejections": invalid_rejected,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--candidate", required=True, type=Path)
    cli.add_argument("--packet", required=True, type=Path)
    args = cli.parse_args()
    spec = importlib.util.spec_from_file_location("two_ring", args.candidate)
    candidate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(candidate)
    print(json.dumps(run(candidate, json.loads(args.packet.read_text())), indent=2, sort_keys=True))
