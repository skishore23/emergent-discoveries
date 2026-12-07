"""Run ordinary PAGE on the exact paired-edge subclass and lift its rotations."""
import argparse
from importlib.metadata import version
import json
from pathlib import Path

import graph_genus

from forest_score import verify_result
from original_control import cycles
from ribbon_control import inverse, paired_darts, split_ribbon


def run(packet):
    assert version("graph-genus") == "0.1.4"
    checked = []
    for case in packet["configurations"]:
        initial, labels = case["initial"],case["labels"]
        pair = paired_darts(initial,labels)
        if not case["id"].endswith(":all") or pair != initial or any(i==j for i,j in enumerate(pair)):
            continue
        by_name = {name:i for i,name in enumerate(sorted(set(labels)))}
        neighbors = [[] for _ in by_name]
        slot_of = {}
        for source, target in enumerate(initial):
            i,j = by_name[labels[source]],by_name[labels[target]]
            neighbors[i].append(j)
            slot_of[i,j] = source
        pending = [0]
        seen = set()
        while pending:
            v = pending.pop()
            if v not in seen:
                seen.add(v)
                pending.extend(neighbors[v])
        if len(seen) != len(neighbors):
            continue
        genus, rotation = graph_genus.embed(neighbors,algorithm="page")
        target = [None]*len(initial)
        for name,order in enumerate(rotation):
            assert sorted(neighbors[name]) == sorted(order)
            for a,b in zip(order,order[1:]+order[:1]):
                target[slot_of[name,a]] = slot_of[name,b]
        ribbon = split_ribbon(initial,labels,target)
        assert ribbon["genus"] == genus
        old_inverse = inverse(initial)
        relative = [old_inverse[j] for j in target]
        swaps = [[a,b] for cycle in cycles(relative) for a,b in zip(cycle,cycle[1:])]
        prediction = {"successor":target,"swaps":swaps,"changed_slots":list(range(len(initial))),
                      "swap_count":len(swaps),"changed_count":len(initial)}
        changed,cost = verify_result(case,prediction)
        assert len(changed) == len(initial)
        assert cost == case["expected_swaps"] == len(initial)//2+len(neighbors)-2+2*genus
        checked.append({"id":case["id"],"genus":genus,"original_swap_optimum":cost,
                        "adjacency":neighbors,"rotation":rotation,"native":prediction})
    assert any(case["genus"]>0 for case in checked)
    assert any(case["genus"]==0 for case in checked)
    return {"package":"graph-genus==0.1.4","backend":"page","cases":checked}


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--packet",required=True,type=Path)
    args=cli.parse_args()
    print(json.dumps(run(json.loads(args.packet.read_text())),indent=2,sort_keys=True))
