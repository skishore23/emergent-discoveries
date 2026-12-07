"""Construct new original ring arrays and exact controls after the freeze."""
import argparse
from collections import defaultdict
from itertools import groupby
from math import factorial, prod
import json
import random

from original_control import active_set, cycles, direct_endpoints, direct_swap_bfs, permutation_from_cycles


def cycle_edges(connected_names):
    return list(zip(connected_names, connected_names[1:]+connected_names[:1]))


def prospective_fixture(cycle_list, bridges, block, interior_at, isolated, rng):
    edges = [edge for names in cycle_list for edge in cycle_edges(names)] + bridges
    edges = [edge if rng.randrange(2) else edge[::-1] for edge in edges]
    rng.shuffle(edges)
    assigned = [name for edge in edges for name in edge]
    mate = [i^1 for i in range(len(assigned))]
    outgoing = {edge:i for i, edge in enumerate(
        edge for u,v in edges for edge in ((u,v),(v,u)))}
    provisional = [[i] for i in range(len(assigned))]

    def merge(d1,d2):
        first = next(c for c in provisional if d1 in c)
        second = next(c for c in provisional if d2 in c)
        if first is not second:
            provisional.remove(second)
            first.extend(second)

    for vertex, a, b in block:
        merge(outgoing[vertex,a],outgoing[vertex,b])
    for vertex, neighbor in interior_at:
        slot = outgoing[vertex,neighbor]
        orbit = next(c for c in provisional if slot in c)
        degree = len(assigned)
        orbit.append(degree)
        mate.append(degree)
        assigned.append(vertex)

    for vertex in isolated:
        begin = len(assigned)
        assigned.extend((vertex,vertex))
        mate.extend((begin,begin+1))
        provisional.append([begin,begin+1])
    p = permutation_from_cycles(provisional)
    initial = [p[j] for j in mate]
    names = sorted(set(assigned))
    rename_rings = dict(zip(names,rng.sample(range(101,301),len(names))))
    ids = list(range(len(assigned)))
    rng.shuffle(ids)
    label_order = sorted(range(len(assigned)),key=ids.__getitem__)
    initial = [ids[initial[i]] for i in label_order]
    assigned = [rename_rings[assigned[i]] for i in label_order]
    return initial,assigned


def variants(tag, initial, names, admitted):
    all_slots = [True]*len(initial)
    parts = active_set(initial,names,all_slots)
    boundary = {i for i,j in enumerate(initial) if names[i]!=names[j]}
    flags = [("all",all_slots)]
    if parts != set(range(len(initial))):
        flags.append(("minimum editable", [i in parts for i in range(len(initial))]))
    if boundary:
        first = min(boundary)
        flags.append(("one protected boundary", [i!=first for i in range(len(initial))]))
    for cycle in cycles(initial):
        if len({names[i] for i in cycle})==1 and len(cycle)<names.count(names[cycle[0]]):
            flags.append(("protected proper cycle", [i not in cycle for i in range(len(initial))]))
            break
    return [{"id":f"{tag}:{variation}","family":tag,"initial":initial,
             "labels":names,"editable":editable,"admitted_scope":admitted}
            for variation,editable in flags]


def build(seed):
    rng = random.Random(seed)
    parameters = [
        ("new tree",[],[(0,1),(1,2),(1,3)],[],[(1,3)],[4],True),
        ("marked square",[[0,1,2,3]],[(1,4)],[(1,0,4)],[],[],True),
        ("unmarked square same counts",[[0,1,2,3]],[(1,4)],[(1,0,2)],[],[],True),
        ("marked square with internals",[[0,1,2,3]],[(2,4)],[],[(1,2),(2,4)],[0],True),
        ("paired cycles with bridged path",[[0,1,2],[3,4,5,6]],[(2,7),(7,3)],
         [(3,4,7)],[],[],True),
        ("mixed marks across disjoint components",[[0,1,2],[3,4,5],[6,7,8]],[],
         [(4,3,5)],[],[9],True),
        ("shared center with incompatible full bonuses",[[0,1,2],[0,3,4]],[],
         [(0,1,3),(0,2,4)],[],[],False),
    ]
    data = []
    for case in parameters:
        tag,graph,bridges,block,internal,isolated,admitted = case
        before, colors = prospective_fixture(graph,bridges,block,internal,isolated,rng)
        data.extend(variants(tag,before,colors,admitted))
    for case in data:
        before,names,editable = [case[k] for k in ("initial","labels","editable")]
        endpoint_limit = prod(factorial(sum(1 for _ in group)-1)
                              for _,group in groupby(sorted(names)))
        assert endpoint_limit<=100_000
        outputs=direct_endpoints(before,names,editable)
        if outputs:
            swap=min(row[0] for row in outputs)
            changed=min(row[1] for row in outputs)
            support=active_set(before,names,editable,max)
            assert any(row[0]==swap and row[2]==support for row in outputs)
            case["witness"]=next(row[3] for row in outputs if row[:2]==(swap,changed))
            case["alternative_anchors"]=sorted(support - {i for i,j in enumerate(before)
                                                            if names[i]!=names[j]})
        else:
            swap=changed=None
        if sum(editable)<=7 and len(before)<=10:
            distance, discovered=direct_swap_bfs(before,names,editable)
            assert distance==swap
            case["bfs_discovered"]=discovered
        case.update(expected_swaps=swap,expected_changed=changed,
                    ordinary_compatible_endpoints=len(outputs))
    return {"seed":seed,"configurations":data}


if __name__ == "__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--seed",required=True,type=int)
    args=cli.parse_args()
    print(json.dumps(build(args.seed),indent=2,sort_keys=True))
