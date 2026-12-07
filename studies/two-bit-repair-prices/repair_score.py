"""Independent exact original verification and conditional price fiber checks."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from importlib import import_module
import json
from pathlib import Path
import sys

from development import char, direct_phase, direct_repair
from repair_reference import exact_current, exact_phase, ordinary_steiner_three, verify_current, verify_phase


def interval(binary, joint):
    assert len(binary) == 3
    low = sum(binary) / 2
    high = sum(sorted(binary)[:2])
    assert low <= joint <= high
    if low:
        assert high / low <= Fraction(4, 3)
    return str(low), str(high)


def candidate_edges(records):
    return tuple((f"native-edge-{index}", u, v, Fraction(cost))
                 for index, (u, v, cost, *rest) in enumerate(records))


def repair_case(case, candidate):
    n = len(case["defects"])
    edges = case["edges"]
    charges = case["defects"]
    named = candidate_edges(edges)
    proposed = candidate.repair(n, named, charges)
    expected, original = exact_current(edges, charges)
    verify_current(edges, charges, original, expected)
    verify_current(edges, charges, proposed, expected)
    if case["native_enumeration"]:
        direct, complete = direct_repair(edges_to_fraction(edges), charges)
        assert direct == expected
        verify_current(edges, charges, complete, expected)
    if case["expected_joint"] is not None:
        assert expected == Fraction(case["expected_joint"])
    if sum(bool(charge) for charge in charges) == 3:
        assert ordinary_steiner_three(edges, charges) == expected
    character_prices = []
    for character, (price, witness) in enumerate(candidate.binary_repairs(n, named, charges), 1):
        projected = [char(value, character) for value in charges]
        ordinary, _ = exact_current(edges, projected, 1)
        assert ordinary == price
        verify_current(edges, projected, witness, price)
        character_prices.append(ordinary)
    if case.get("price_triple_sorted") is not None:
        assert sorted(character_prices) == list(map(Fraction, case["price_triple_sorted"]))
    tampered = list(proposed)
    tampered[0] ^= 1
    try:
        verify_current(edges, charges, tampered, expected)
    except AssertionError:
        changed = 1
    else:
        raise AssertionError("corrupted original repair passed")
    return {"native_price": str(expected), "native_currents": list(proposed),
            "original_exact_witness": original, "binary": list(map(str, character_prices)),
            "interval": interval(character_prices, expected), "native_enumeration": case["native_enumeration"],
            "tamper_rejections": changed, "kind": "repair"}


def edges_to_fraction(edges):
    return [(u, v, Fraction(weight)) for u, v, weight in edges]


def phase_case(case, candidate):
    n, edges = case["size"], case["edges"]
    offsets = [preferred for _, _, _, preferred in edges]
    cost, ordinary = exact_phase(edges, n, case["anchor"], case["anchor_value"])
    verify_phase(edges, n, case["anchor"], case["anchor_value"], ordinary, cost)
    direct, _ = direct_phase([(u, v, Fraction(weight), expected) for u, v, weight, expected in edges],
                             n, case["anchor"], case["anchor_value"])
    assert direct == cost
    named = candidate_edges(edges)
    if case["should_refuse"]:
        try:
            candidate.dual(n, named, case["rotation"], offsets)
        except ValueError as problem:
            assert str(problem) in ("off_sphere", "malformed_rotation")
            return {"out_of_guard": str(problem), "native_price": str(cost), "native_enumeration": True,
                    "original_exact_witness": ordinary, "kind": "refusal"}
        raise AssertionError("nonspherical or malformed rotation was accepted")
    dual_n, dual_edges, charges = candidate.dual(n, named, case["rotation"], offsets)
    curr = candidate.repair(dual_n, dual_edges, charges)
    verify_current([(u, v, price) for _, u, v, price in dual_edges], list(charges), curr, cost)
    phases = candidate.integrate(n, named, offsets, curr, case["anchor"])
    verify_phase(edges, n, case["anchor"], case["anchor_value"], phases, cost)
    character_prices = []
    for character, (price, _) in enumerate(candidate.binary_repairs(dual_n, dual_edges, charges), 1):
        projected = [(u, v, cost, char(preferred, character)) for u, v, cost, preferred in edges]
        exact, _ = exact_phase(projected, n, case["anchor"], char(case["anchor_value"], character), 1)
        assert exact == price
        character_prices.append(exact)
    altered = list(phases)
    altered[case["anchor"]] ^= 1
    try:
        verify_phase(edges, n, case["anchor"], case["anchor_value"], altered, cost)
    except AssertionError:
        changed = 1
    else:
        raise AssertionError("wrong anchored phase accepted")
    return {"native_price": str(cost), "native_phases": phases, "dual_current": curr,
            "original_exact_witness": ordinary, "binary": list(map(str, character_prices)),
            "interval": interval(character_prices, cost), "native_enumeration": True,
            "tamper_rejections": changed, "kind": "phase"}


def main():
    parser = ArgumentParser()
    parser.add_argument("--candidate-dir", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.candidate_dir.resolve()))
    candidate = import_module("candidate")
    packet = args.packet.read_bytes()
    items = json.loads(packet)
    assert len(items) <= 40
    reports = []
    for case in items:
        assert len(case["edges"]) <= 18 and len(case.get("defects", [])) <= 12 and case.get("size", 0) <= 9
        result = repair_case(case, candidate) if case["kind"] == "repair" else phase_case(case, candidate)
        reports.append({"id": case["id"], "group": case["group"], **result})
    reference = {row["id"]: row for row in reports}
    assert reference["separated-pairs"]["native_price"] == reference["fixed-input-repeat-left"]["native_price"]
    summary = {"configurations": len(reports),
               "current_cases": sum(row["kind"] == "repair" for row in reports),
               "sphere_phase_cases": sum(row["kind"] == "phase" for row in reports),
               "rotation_refusals": sum(row["kind"] == "refusal" for row in reports),
               "direct_native_enumerations": sum(row["native_enumeration"] for row in reports),
               "binary_optimum_checks": sum(len(row.get("binary", [])) for row in reports),
               "corrupted_witnesses_rejected": sum(row.get("tamper_rejections", 0) for row in reports),
               "strict_price_fiber_instances": sum(row["group"] == "strict-rational-price-fibers" for row in reports)}
    print(json.dumps({"packet_sha256": sha256(packet).hexdigest(), "summary": summary, "cases": reports},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
