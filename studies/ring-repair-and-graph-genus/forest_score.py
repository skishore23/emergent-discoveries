"""Independently verify original repairs, projected endpoints, and ribbon counts."""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path

from original_control import active_set, cycles
from ribbon_control import inverse, paired_darts, split_ribbon


def input_for(case, preference=None):
    data = {"successor":case["initial"],"ring":case["labels"],"editable":case["editable"]}
    if preference is not None:
        data["anchors"] = list(preference)
    return data


def verify_endpoint(case, target):
    initial, labels, editable = [case[k] for k in ("initial","labels","editable")]
    assert sorted(target) == list(range(len(initial)))
    assert all(labels[i]==labels[j] for i,j in enumerate(target))
    assert len(cycles(target)) == len(set(labels))
    changed = {i for i, (a,b) in enumerate(zip(initial,target)) if a!=b}
    assert all(editable[i] for i in changed)
    old_inverse = inverse(initial)
    exact_cost = len(initial)-len(cycles([old_inverse[j] for j in target]))
    return changed, exact_cost


def verify_result(case,prediction):
    initial = case["initial"]
    current = initial.copy()
    touched = set()
    for a,b in prediction["swaps"]:
        assert type(a) is int and type(b) is int and a!=b
        assert all(0<=i<len(initial) and case["editable"][i] for i in (a,b))
        current[a],current[b] = current[b],current[a]
        touched.update((a,b))
    assert current == prediction["successor"]
    changed, cost = verify_endpoint(case,current)
    assert changed == touched == set(prediction["changed_slots"])
    assert cost == prediction["swap_count"] == len(prediction["swaps"])
    assert len(changed) == prediction["changed_count"]
    return changed,cost


def verify_obstruction(case,prediction):
    initial, labels, editable = [case[k] for k in ("initial","labels","editable")]
    assert prediction["status"] == "infeasible"
    if prediction["obstruction"] == "protected_boundary":
        i = prediction["slot"]
        assert type(i) is int and 0<=i<len(initial) and not editable[i]
        assert labels[i]!=labels[initial[i]]
    else:
        assert prediction["obstruction"] == "protected_proper_cycle"
        witness = prediction["cycle"]
        assert any(set(witness)==set(orbit) for orbit in cycles(initial))
        assert all(not editable[i] and labels[i]==labels[witness[0]] for i in witness)
        assert len(witness)<labels.count(labels[witness[0]])


def verify_forest_certificate(case,prediction):
    initial, labels = case["initial"],case["labels"]
    pair = paired_darts(initial,labels)
    assert pair is not None
    edges = {frozenset((i,j)) for i,j in enumerate(pair) if i!=j}
    provisional = [initial[j] for j in pair]
    expected_orbits = {frozenset(orbit) for orbit in cycles(provisional)}
    cert = prediction["certificate"]
    outlines = {frozenset(orbit) for group in cert["provisional_orbits"] for orbit in group}
    assert expected_orbits == outlines
    assert edges == {frozenset(part) for part in cert["opposite_tails"]}
    assert cert["lower_swaps"] == len(edges)+len(expected_orbits)-len(set(labels))
    assert cert["lower_swaps"] == case["expected_swaps"]


def score_case(module,case):
    expected, changed = case["expected_swaps"], case["expected_changed"]
    primary = module.solve(input_for(case))
    row = {"id":case["id"],"family":case["family"],"prediction":primary,
           "expected_swaps":expected,"expected_changed":changed}
    if expected is None:
        verify_obstruction(case,primary)
        return row
    assert primary["status"] == "optimal"
    actual_changed,cost = verify_result(case,primary)
    assert (cost,len(actual_changed)) == (expected,changed)
    certificate = primary["certificate"]
    if case["forest"]:
        assert certificate["method"] == "forest"
    if certificate["method"] == "forest":
        verify_forest_certificate(case,primary)
    if case["forest"] is False:
        assert certificate["method"] == "projected_endpoint_enumeration"
    initial, labels, editable = [case[k] for k in ("initial","labels","editable")]
    boundary = {i for i,j in enumerate(initial) if labels[i]!=labels[j]}
    chosen = case["anchor_support"]
    anchors = [i for i in chosen if i not in boundary]
    secondary = module.solve(input_for(case,anchors))
    new_changed,cost = verify_result(case,secondary)
    assert secondary["status"] == "optimal" and new_changed == set(chosen) and cost == expected
    projections = []
    for control_target in case["targets"]:
        before_changed,before_cost = verify_endpoint(case,control_target)
        target = module.project(initial,labels,editable,control_target,anchors)
        after_changed,after_cost = verify_endpoint(case,target)
        assert after_changed == set(chosen) and len(after_changed) == changed
        assert after_cost <= before_cost
        projections.append({"before_cost":before_cost,"after_cost":after_cost,
                            "before_changed":len(before_changed),"after_changed":len(after_changed),
                            "after":target, "ribbon":split_ribbon(initial,labels,target),
                            "before_ribbon":split_ribbon(initial,labels,control_target)})
    row["anchor_choice"] = {"anchors":anchors,"answer":secondary}
    row["projections"] = projections
    row["optimum_ribbon"] = split_ribbon(initial,labels,primary["successor"])
    return row


def run(module,packet):
    rows = [score_case(module,case) for case in packet["configurations"]]
    first_cyclic = next(case for case in packet["configurations"]
                        if case["forest"] is False and case["expected_swaps"] is not None)
    guarded = module.solve(input_for(first_cyclic),endpoint_limit=0)
    assert guarded["status"] == "limit"
    verify_result(first_cyclic,guarded)
    tamper_rejections = 0
    errors = [
        input_for(first_cyclic) | {"successor":[0]*len(first_cyclic["initial"])},
        input_for(first_cyclic) | {"anchors":[0,0]},
        input_for(first_cyclic) | {"editable":[0]*len(first_cyclic["initial"])},
    ]
    for error in errors:
        try:
            module.solve(error)
        except ValueError:
            tamper_rejections += 1
    assert tamper_rejections == 3
    optimum = [row for row in rows if row["prediction"]["status"] == "optimal"]
    known_forest = next(row for row in optimum if row["prediction"]["certificate"]["method"] == "forest")
    original = next(case for case in packet["configurations"] if case["id"] == known_forest["id"])
    prediction = known_forest["prediction"]
    cert = prediction["certificate"]
    tamper_certificates = 0
    for broken in (cert | {"lower_swaps":cert["lower_swaps"]+1},
                   cert | {"provisional_orbits":[]}):
        try:
            verify_forest_certificate(original,prediction | {"certificate":broken})
        except AssertionError:
            tamper_certificates += 1
    assert tamper_certificates == 2
    projections = [p for row in optimum for p in row["projections"]]
    ribbons = [r for row in optimum for r in [row["optimum_ribbon"]] if r is not None]
    for projection in projections:
        ribbons.extend(r for r in (projection["before_ribbon"],projection["ribbon"]) if r is not None)
    return {
        "seed":packet["seed"],"configurations":len(rows),"rows":rows,
        "outcomes":dict(Counter(row["prediction"]["status"] for row in rows)),
        "forest_optima":sum(row["prediction"]["certificate"]["method"]=="forest" for row in optimum),
        "projections":len(projections),
        "strict_projection_swap_improvements":sum(p["after_cost"]<p["before_cost"] for p in projections),
        "strict_projection_support_improvements":sum(p["after_changed"]<p["before_changed"] for p in projections),
        "ribbon_checks":len(ribbons),"max_genus":max(r["genus"] for r in ribbons),
        "positive_genus_ribbons":sum(r["genus"]>0 for r in ribbons),
        "ordinary_endpoints":sum(case["ordinary_compatible_endpoints"] for case in packet["configurations"]),
        "literal_bfs_cases":sum("native_bfs_discovered" in case for case in packet["configurations"]),
        "literal_bfs_discovered":sum(case.get("native_bfs_discovered",0) for case in packet["configurations"]),
        "guard_rejections":tamper_rejections,"certificate_tamper_rejections":tamper_certificates,
        "bounded_feasible_limit":guarded,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--candidate",required=True,type=Path)
    cli.add_argument("--packet",required=True,type=Path)
    args = cli.parse_args()
    spec = importlib.util.spec_from_file_location("ring_repair",args.candidate)
    candidate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(candidate)
    print(json.dumps(run(candidate,json.loads(args.packet.read_text())),sort_keys=True,indent=2))
