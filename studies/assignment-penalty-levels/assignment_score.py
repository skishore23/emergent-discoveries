"""Score exact original assignment and network witnesses against separate controls."""

from argparse import ArgumentParser
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

import assignment_reference as native


def load_candidate(path):
    spec = importlib.util.spec_from_file_location("assignment_candidate", path)
    candidate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(candidate)
    return candidate


def check_potential(size, records, result, optimum):
    witness = result["anchor"]
    potential = result["potential"]
    assert len(potential) == 2 * size and all(type(value) is int for value in potential)
    assert result["opt"] == optimum
    native.verify_native(size, records, witness, optimum)
    chosen = set(witness)
    for name, left, right, cost in records:
        u, v = left, size + right
        if name in chosen:
            u, v, cost = v, u, -cost
        assert cost + potential[u] - potential[v] >= 0


def check_case(case, candidate_path, work):
    name, size, records, budget = (case[key] for key in ("name", "size", "records", "budget"))
    levels = list(range(budget + 1))
    optimum, enumeration = native.enumerate_native(size, records, 200_000)
    expected = native.exact_native_levels(size, records, optimum, levels)
    for level, witness in expected.items():
        assert (witness is not None) == (optimum is not None and optimum + level in enumeration)
        if witness is not None:
            native.verify_native(size, records, witness, optimum + level)
    case_path = work / "native-case.json"
    case_path.write_text(json.dumps({"kind": "assignment", "n": size, "records": records, "levels": levels}))
    report = {}
    case_present = 0
    for method in ("profile", "cached-flow"):
        command = [sys.executable, "-B", str(candidate_path), method, str(case_path)]
        invocation = run(command, capture_output=True, timeout=15, check=True)
        result = json.loads(invocation.stdout)
        if optimum is None:
            assert result == {"status": "infeasible"}, (name, method, result)
            report[method] = result
            continue
        assert result["status"] == "ok", (name, method, result)
        check_potential(size, records, result, optimum)
        assert set(result["levels"]) == {str(level) for level in expected}
        for level, native_witness in expected.items():
            scored = result["levels"][str(level)]
            claimed = scored["witness"]
            status = "present" if native_witness is not None else "empty"
            assert scored["status"] == status and (claimed is not None) == (status == "present"), (
                name, method, level, status, scored)
            if claimed is not None:
                native.verify_native(size, records, claimed, optimum + level)
                case_present += 1
        report[method] = result
    return {"name": name, "group": case["group"], "native_optimum": optimum,
            "distinct_native_costs": sorted(enumeration), "levels": len(levels),
            "original_witnesses": case_present, "ordinary_exact_witnesses": expected,
            "arms": report}


def check_network(case, candidate):
    name, size, arcs, terminals, budget = (
        case[key] for key in ("name", "size", "arcs", "terminals", "budget"))
    exact = native.exact_profile(size, arcs, terminals, budget)
    profile = candidate.profile(size, arcs, terminals, budget)
    assert profile == [exact[mask] for mask in range(1 << len(terminals))], name
    responses = []
    for demand in native.bounded_demands(terminals, budget):
        ordinary = native.exact_routes(size, arcs, terminals, demand)
        prediction = candidate.violates(profile, demand) is None
        assert prediction == native.admitted_by_profile(exact, demand) == (ordinary is not None), (name, demand)
        proposed = candidate.route(size, arcs, terminals, demand)
        assert (proposed is not None) == prediction
        if proposed is not None:
            native.verify_routes(size, arcs, terminals, demand, proposed)
        responses.append({"demand": list(demand), "proposed": proposed, "ordinary": ordinary})
    return {"name": name, "cut_values": profile, "demand_checks": len(responses),
            "native_lifts": sum(row["proposed"] is not None for row in responses),
            "responses": responses}


def cross_check(networks):
    by_name = {row["name"]: row for row in networks}
    tight, ample = (by_name[f"joint-cut-{label}"] for label in ("tight", "ample"))
    target = [1, 1, -1, -1]
    assert next(row for row in tight["responses"] if row["demand"] == target)["ordinary"] is None
    assert next(row for row in ample["responses"] if row["demand"] == target)["ordinary"] is not None
    single_pair = lambda demand: sorted(value for value in demand if value) == [-1, 1]
    pair_decisions = lambda table: [(row["demand"], row["ordinary"] is not None)
                                    for row in table["responses"] if single_pair(row["demand"])]
    assert pair_decisions(tight) == pair_decisions(ample)
    assert all(ok for _, ok in pair_decisions(ample)) and len(pair_decisions(ample)) == 12
    assert ample["cut_values"] == by_name["joint-cut-subdivided"]["cut_values"]
    assert ample["cut_values"] == by_name["joint-cut-parallel"]["cut_values"]
    assert by_name["saturated-asymmetric"]["cut_values"] == by_name["capped-asymmetric"]["cut_values"]


def check_guards(cases, candidate_path, work):
    path = work / "invalid-case.json"
    checked = {}
    for test in cases:
        path.write_text(json.dumps({key: value for key, value in test.items() if key != "name"}))
        result = run([sys.executable, "-B", str(candidate_path), "profile", str(path)],
                     capture_output=True, timeout=15, check=True)
        record = json.loads(result.stdout)
        assert record["status"] == "bound", (test["name"], record)
        checked[test["name"]] = record["reason"]
    return checked


def main():
    parser = ArgumentParser()
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    payload = args.packet.read_bytes()
    packet = json.loads(payload)
    module = load_candidate(args.candidate.resolve())
    networks = [check_network(case, module) for case in packet["networks"]]
    cross_check(networks)
    with TemporaryDirectory() as directory:
        assignments = [check_case(case, args.candidate.resolve(), Path(directory))
                       for case in packet["assignments"]]
        guards = check_guards(packet["guards"], args.candidate.resolve(), Path(directory))
    print(json.dumps({"packet_sha256": sha256(payload).hexdigest(), "networks": networks,
                      "assignments": assignments, "guard_refusals": guards,
                      "summary": {"networks": len(networks), "assignments": len(assignments),
                                  "guard_refusals": len(guards),
                                  "infeasible_assignments": sum(row["native_optimum"] is None for row in assignments),
                                  "exact_level_checks": sum(row["levels"] for row in assignments),
                                  "original_matching_witnesses": sum(row["original_witnesses"] for row in assignments),
                                  "bounded_demand_checks": sum(row["demand_checks"] for row in networks),
                                  "original_network_lifts": sum(row["native_lifts"] for row in networks),
                                  "literal_directed_terminal_cuts": sum(len(row["cut_values"]) for row in networks),
                                  "pairwise_connectivity_blind_to_joint_gap": True,
                                  "z3_version": native.z3.get_version_string()}}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
