"""Score frozen original swap witnesses against direct enumeration and graph topology."""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path

from decomposition_control import compute
from original_control import active_set, cycles


def for_candidate(case, anchors=None):
    document = {"successor":case["initial"],"ring":case["labels"],"editable":case["editable"]}
    if anchors is not None:
        document["anchors"] = anchors
    return document


def replay(case, answer):
    initial, names, editable = [case[k] for k in ("initial","labels","editable")]
    cursor = initial.copy()
    touched = set()
    for a,b in answer["swaps"]:
        assert type(a) is int and type(b) is int and a!=b
        assert all(0<=i<len(initial) and editable[i] for i in (a,b))
        cursor[a],cursor[b] = cursor[b],cursor[a]
        touched.update((a,b))
    assert cursor==answer["target"]
    assert len(cycles(cursor))==len(set(names)) and all(names[i]==names[j] for i,j in enumerate(cursor))
    actual = {i for i,(before,after) in enumerate(zip(initial,cursor)) if before!=after}
    assert touched==actual
    assert len(actual)==answer["minimum_changed_support"]==case["expected_changed"]
    assert len(answer["swaps"])==answer["minimum_swaps"]==case["expected_swaps"]
    return sorted(actual)


def check_obstruction(case, answer):
    initial,names,editable = [case[k] for k in ("initial","labels","editable")]
    if "protected_boundary" in answer:
        i = answer["protected_boundary"]
        assert type(i) is int and 0<=i<len(initial) and not editable[i]
        assert names[i]!=names[initial[i]]
    else:
        original = answer["protected_cycle"]
        assert all(type(i) is int and 0<=i<len(initial) and not editable[i] for i in original)
        assert set(original) in [set(cycle) for cycle in cycles(initial)]
        assert len({names[i] for i in original})==1 and len(original)<names.count(names[original[0]])


def check_certificate(case,answer,theory):
    info = answer["certificate"]
    labels = case["labels"]
    assert info["base"]==theory["base"] and info["marked"]==len(theory["marked"])
    assert info["provisional"]==theory["provisional"]
    assert len(info["cycles"])==len(theory["cycles"])
    old_orbit_at = {i:k for k,row in enumerate(cycles(info["provisional"])) for i in row}
    cycle_names = {frozenset(ring): {frozenset((ring[pos-1],v)) for pos,v in enumerate(ring)}
                   for ring in theory["cycles"]}
    marked_cycles = {frozenset(cycle) for cycle in theory["marked"]}
    for row in info["cycles"]:
        pairs = row["pairs"]
        names = frozenset(labels[a] for a,_ in pairs)
        assert len(names)==len(pairs)
        observed = set()
        for a,b in pairs:
            assert labels[a]==labels[b] and a!=b
            for u in (a,b):
                opposite = theory["opposite_tails"][u]
                assert u!=opposite
                observed.add(frozenset((labels[u],labels[opposite])))
        assert observed==cycle_names.pop(names)
        obstruction = row["same_provisional_cycle"]
        marked = names in marked_cycles
        assert marked==(obstruction is None)
        if not marked:
            assert tuple(obstruction) in set(map(tuple,pairs))
            a,b = obstruction
            assert old_orbit_at[a]==old_orbit_at[b]
        if marked:
            assert all(old_orbit_at[a]!=old_orbit_at[b] for a,b in pairs)
    assert not cycle_names
    q=info["correction"]
    assert sorted(q)==list(range(len(labels))) and all(labels[i]==labels[j] for i,j in enumerate(q))
    assert [info["provisional"][j] for j in q]==answer["target"]


def score_case(module, case):
    theory=compute(case)
    decision=module.solve(for_candidate(case))
    row={"id":case["id"],"family":case["family"],"prediction":decision,"topology":theory,
         "expected_swaps":case["expected_swaps"],"expected_changed":case["expected_changed"]}
    assert theory["admitted"]==case["admitted_scope"]
    if not case["admitted_scope"]:
        assert decision["status"]=="outside-scope"
        if case["expected_swaps"] is not None:
            assert theory["predicted"] != case["expected_swaps"]
        return row
    if case["expected_swaps"] is None:
        assert decision["status"]=="infeasible"
        check_obstruction(case,decision)
        return row
    assert decision["status"]=="optimal" and theory["predicted"]==case["expected_swaps"]
    replay(case,decision)
    check_certificate(case,decision,theory)
    anchors=case["alternative_anchors"]
    other=module.solve(for_candidate(case,anchors))
    assert other["status"]=="optimal"
    changed=replay(case,other)
    assert sorted(other["anchors"])==anchors
    assert set(changed)==active_set(case["initial"],case["labels"],case["editable"],max)
    check_certificate(case,other,theory)
    row["alternative_anchor_answer"]=other
    return row


def run(module,packet):
    rows=[score_case(module,case) for case in packet["configurations"]]
    assert module.solve({"successor":[1,2,0],"ring":[0,1,2],"editable":[True]*3})["status"]=="outside-scope"
    assert module.solve({"successor":[1,2,3,0],"ring":[0,1,0,1],"editable":[True]*4})["status"]=="outside-scope"
    assert module.solve({"successor":[0,0],"ring":[0,1],"editable":[True]*2})["status"]=="invalid"
    good=next(row for row in rows if row["prediction"]["status"]=="optimal")
    case=next(case for case in packet["configurations"] if case["id"]==good["id"])
    cert=good["prediction"]["certificate"]
    try:
        check_certificate(case,good["prediction"]|{"certificate":cert|{"base":cert["base"]+1}},good["topology"])
    except AssertionError:
        detected=True
    else:
        detected=False
    assert detected
    return {"seed":packet["seed"],"configurations":len(rows),"rows":rows,
            "outcomes":dict(Counter(row["prediction"]["status"] for row in rows)),
            "ordinary_compatible_endpoints":sum(case["ordinary_compatible_endpoints"] for case in packet["configurations"]),
            "literal_bfs_cases":sum("bfs_discovered" in case for case in packet["configurations"]),
            "certified_swaps":sum(len(row["prediction"].get("swaps",[])) for row in rows),
            "alternate_anchor_optima":sum("alternative_anchor_answer" in row for row in rows),
            "independent_certificate_tamper_rejections":int(detected),
            "additional_structural_refusals":3}


if __name__ == "__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--candidate",required=True,type=Path)
    cli.add_argument("--packet",required=True,type=Path)
    args=cli.parse_args()
    spec=importlib.util.spec_from_file_location("repair",args.candidate)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    print(json.dumps(run(module,json.loads(args.packet.read_text())),indent=2,sort_keys=True))
