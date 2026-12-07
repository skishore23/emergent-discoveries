"""Prospective original permutation families for the forest adjudication."""
import argparse
from collections import defaultdict
import json
import random

from original_control import active_set, direct_endpoints, direct_swap_bfs, permutation_from_cycles


def connected_components(edges, vertices):
    parent = {vertex:vertex for vertex in vertices}
    for u, v in edges:
        left, right = parent[u], parent[v]
        if left != right:
            parent = {k:(left if group == right else group) for k, group in parent.items()}
    return set(parent.values())


def graph_fixture(edges, separate_rings, runs, rng):
    labels, mate = [], []
    by_ring = defaultdict(list)
    for u, v in edges:
        i = len(labels)
        labels.extend((u,v))
        mate.extend((i+1,i))
        by_ring[u].append(i)
        by_ring[v].append(i+1)
    cycles = []
    for ring, slots in by_ring.items():
        rng.shuffle(slots)
        if runs:
            extras = [len(labels),len(labels)+1]
            labels.extend((ring,ring))
            mate.extend(extras)
            cycles.append([slots[0], extras[0]])
            cycles.extend([slot] for slot in slots[1:])
            cycles.append([extras[1]])
        else:
            cycles.extend([slot] for slot in slots)
    for ring in separate_rings:
        extras = [len(labels),len(labels)+1]
        labels.extend((ring,ring))
        mate.extend(extras)
        cycles.append(extras)
    rings = set(labels)
    expected_forest = len(edges) == len(rings)-len(connected_components(edges,rings))
    provisional = permutation_from_cycles(cycles)
    initial = [provisional[j] for j in mate]
    return initial, labels, expected_forest


def relabel(initial, labels, rng):
    ids = list(range(len(initial)))
    rng.shuffle(ids)
    originals = sorted(set(labels))
    color = dict(zip(originals, rng.sample(range(70), len(originals))))
    renamed = permutation_from_cycles([[ids[i] for i in cycle] for cycle in original_cycles(initial)])
    original_order = sorted(range(len(ids)),key=ids.__getitem__)
    return renamed, [color[labels[i]] for i in original_order]


def original_cycles(permutation):
    allowed = set(range(len(permutation)))
    cycles = []
    while allowed:
        root = cursor = min(allowed)
        this = []
        while cursor in allowed:
            allowed.remove(cursor)
            this.append(cursor)
            cursor = permutation[cursor]
        assert cursor == root
        cycles.append(this)
    return cycles


def group(family, initial, labels, in_forest):
    editable = [True]*len(initial)
    boundary = [i for i,j in enumerate(initial) if labels[i]!=labels[j]]
    support = active_set(initial,labels,editable)
    variants = {"all":editable,
                "only selected anchors": [i in support for i in range(len(initial))]}
    if boundary:
        variants["one protected boundary"] = [i!=boundary[0] for i in range(len(initial))]
    mono = [cycle for cycle in original_cycles(initial)
            if len({labels[i] for i in cycle}) == 1 and len(cycle)<labels.count(labels[cycle[0]])]
    if mono:
        variants["one protected proper cycle"] = [i not in mono[0] for i in range(len(initial))]
        variants["one editable chosen anchor"] = [i not in mono[0][:-1] for i in range(len(initial))]
    return [dict(id=f"{family}:{variant}", family=family, initial=initial, labels=labels,
                 editable=flags, forest=in_forest)
            for variant,flags in variants.items()]


def survey(seed):
    rng = random.Random(seed)
    graph_specs = [
        ("path",[(0,1),(1,2),(2,3)],[4],False),
        ("star",[(0,1),(0,2),(0,3),(0,4)],[],False),
        ("path with nontrivial runs",[(0,1),(1,2)],[],True),
        ("forest with two mixed components",[(0,1),(2,3),(3,4)],[5],False),
        ("triangle",[(0,1),(1,2),(2,0)],[],False),
        ("chorded quadrilateral",[(0,1),(1,2),(2,3),(3,0),(0,2)],[],False),
        ("complete graph on four rings",[(i,j) for i in range(4) for j in range(i+1,4)],[],False),
        ("complete bipartite",[(i,j) for i in range(3) for j in range(3,6)],[],False),
    ]
    data = []
    for family, edges, isolated, runs in graph_specs:
        initial, labels, expected_forest = graph_fixture(edges,isolated,runs,rng)
        renamed, colors = relabel(initial,labels,rng)
        data.extend(group(family,renamed,colors,expected_forest))
    initial = permutation_from_cycles([[0,1],[2,3],[4,5],[6,7]])
    labels = [0,0,0,0,1,1,2,2]
    initial, labels = relabel(initial,labels,rng)
    data.extend(group("all monochromatic",initial,labels,True))
    for index in range(5):
        n = 7 + index % 3
        path = list(range(n))
        rng.shuffle(path)
        labels = [i%3 for i in range(n)]
        rng.shuffle(labels)
        initial = permutation_from_cycles([path])
        names = f"general paired or unpaired transitions {index}"
        renamed, labels = relabel(initial,labels,rng)
        # This class has deliberately no forest-specific prediction.
        data.extend(group(names,renamed,labels,None)[:2])
    for case in data:
        initial, labels, editable = [case[k] for k in ("initial","labels","editable")]
        endpoints = direct_endpoints(initial,labels,editable)
        if endpoints:
            swap = min(s for s,_,_,_ in endpoints)
            support = min(c for _,c,_,_ in endpoints)
            selected = active_set(initial,labels,editable, max)
            assert selected is not None and len(selected)==support
            assert min(s for s,_,changed,_ in endpoints if changed==selected)==swap
            case["anchor_support"] = sorted(selected)
            case["expected_swaps"], case["expected_changed"] = swap, support
            # Include an exact optimum and one endpoint from the other end of the cost range.
            case["targets"] = [row[3] for row in sorted(endpoints,key=lambda row:row[:2])[::max(1,len(endpoints)-1)]]
        else:
            case["expected_swaps"], case["expected_changed"] = None,None
            case["targets"] = []
        case["ordinary_compatible_endpoints"] = len(endpoints)
        if sum(editable)<=7 and len(initial)<=10:
            bfs,visited = direct_swap_bfs(initial,labels,editable)
            assert bfs == case["expected_swaps"]
            case["native_bfs_discovered"] = visited
    return {"seed":seed,"configurations":data}


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--seed",required=True,type=int)
    args = cli.parse_args()
    print(json.dumps(survey(args.seed),sort_keys=True,indent=2))
