"""Original exact first-lap replay for the frozen grouped cases."""

from argparse import ArgumentParser
from copy import deepcopy
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path

from development import exact_named
from handoff_reference import inspect_native, strongest_native_short


def maxima(case):
    totals = []
    controls = []
    expected = []
    for circuit in case["circuits"]:
        period = len(circuit["names"])
        capacity = circuit["capacity"]
        locks = circuit["locks"]
        native = circuit["ordinary"] == "native"
        if case["kind"] == "boundary":
            maximum = case["expected_short"]
            census = None
        else:
            excess = max(0, len(locks) - capacity * (period // 2)) if period % 2 else 0
            maximum = capacity - 2 * excess
            census = {length: amount for length, amount in ((1, maximum), (2, excess)) if amount}
        if native:
            assert capacity <= 5
            direct = exact_named(period, capacity, locks)
            assert direct["fixed"] == maximum
            packed, trajectories = strongest_native_short(period, capacity, locks, maximum)
            assert packed == direct["fixed"] == len(trajectories)
            controls.append({"kind": "named permutation and original trajectories",
                             "direct": direct, "selected_trajectories": trajectories})
        else:
            controls.append({"kind": "verified original orbit capacity", "direct": None})
        totals.append(maximum * circuit["state_period"])
        expected.append(census)
    return sum(totals), expected, controls


def check_candidate(case, implementation, value, expected):
    fixture = case["fixture"]
    if case["kind"] == "boundary":
        try:
            implementation.solve(deepcopy(fixture))
        except implementation.OutsideGuard as error:
            return {"status": "outside-guard", "reason": str(error)}
        raise AssertionError("theorem solver accepted overlapping locked endpoints")

    result = implementation.solve(deepcopy(fixture))
    verification = implementation.check(deepcopy(fixture), result)
    score, census = inspect_native(case["circuits"], fixture["locks"], result["successors"])
    assert census == expected, (fixture["name"], census, expected)
    assert verification["score"] == result["score"] == score == value
    mutations = 0
    if fixture["locks"]:
        bad = deepcopy(result)
        source, _ = fixture["locks"][0]
        bad["successors"][source] = source
        try:
            inspect_native(case["circuits"], fixture["locks"], bad["successors"])
        except AssertionError:
            mutations += 1
        else:
            raise AssertionError("wrong original lock was accepted")
    for key in ("cpu_ns",):
        result.pop(key, None)
    return {"status": "verified", "named_links": len(result["successors"]),
            "mutations_rejected": mutations, "original_orbits": census, "result": result}


def main():
    parser = ArgumentParser()
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    spec = spec_from_file_location("locked_handoff_candidate", args.candidate)
    implementation = module_from_spec(spec)
    spec.loader.exec_module(implementation)
    packet = args.packet.read_bytes()
    workload = json.loads(packet)
    assert len(workload) <= 40
    checked = []
    for case in workload:
        fixture = case["fixture"]
        assert len(fixture["positions"]) <= 24 and sum(len(pos["names"]) for pos in fixture["positions"]) <= 200
        optimum, expected, reference = maxima(case)
        verify = check_candidate(case, implementation, optimum, expected)
        checked.append({"name": fixture["name"], "group": fixture["group"], "native_optimum": optimum,
                        "verification": verify, "controls": reference})
    displayed = {row["name"]: row for row in checked}
    assert displayed["partly-short-pentagon"]["native_optimum"] == displayed["relabeled-partly-short"]["native_optimum"]
    summary = {"configurations": len(checked), "guarded_configurations": sum(row["verification"]["status"] == "verified" for row in checked),
               "outside_guard_refusals": sum(row["verification"]["status"] == "outside-guard" for row in checked),
               "independent_original_controls": sum(control["direct"] is not None for row in checked for control in row["controls"]),
               "native_links": sum(row["verification"].get("named_links", 0) for row in checked),
               "tampered_wires_rejected": sum(row["verification"].get("mutations_rejected", 0) for row in checked),
               "fixed_name_score_total": sum(row["native_optimum"] for row in checked if row["verification"]["status"] == "verified")}
    print(json.dumps({"packet_sha256": sha256(packet).hexdigest(), "summary": summary, "cases": checked},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
