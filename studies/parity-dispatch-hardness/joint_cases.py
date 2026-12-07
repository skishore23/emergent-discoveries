"""Prospective native parity cuts and original MAX-CUT controls."""
import argparse
from itertools import combinations
import json
import random

import z3

from native_joint_control import maxcut, minimum
from parity_reference import native_flows, original_disclosures


def signed_value(edges,mask):
    return sum(weight for u,v,weight in edges if (mask>>u&1)!=(mask>>v&1))


def original_network(tag,n,signed,rng):
    labels=list(range(n))
    rng.shuffle(labels)
    edges=[(labels[u],labels[v],w) for u,v,w in signed]
    rng.shuffle(edges)
    arcs=[(a,b,0,w+2) for u,v,w in edges for a,b in ((u,v),(v,u))]
    rng.shuffle(arcs)
    degree=[0]*n
    for u,v,_ in edges:
        degree[u]+=1
        degree[v]+=1
    proof_admissible=all(d%2==0 for d in degree)
    control=minimum(n,arcs,[0]*n)
    assert control is not None
    worst_signed=min(signed_value(edges,mask) for mask in range(1<<n))
    if proof_admissible:
        assert worst_signed==control["minimum"]
    direct=None
    if len(arcs)<=8:
        native=native_flows(n,arcs,[0]*n)
        local=original_disclosures(n,arcs,[0]*n)
        assert (len(local)==len(native))==(control["minimum"]>=0)
        direct={"local":len(local),"lifted":len(native)}
    return {"id":tag,"nodes":n,"signed_edges":edges,"arcs":arcs,"supply":[0]*n,
            "all_degrees_even":proof_admissible,"exact_original":control,
            "ordinary_signed_minimum":worst_signed,"exhaustive_original":direct}


def source_cases(rng):
    facts=[
        ("complete-four",4,list(combinations(range(4),2))),
        ("pentagon",5,[(i,(i+1)%5) for i in range(5)]),
        ("five-spoke-star",6,[(0,i) for i in range(1,6)]),
        ("two-joined-triangles",6,[(0,1),(1,2),(2,0),(2,3),(3,4),(4,5),(5,3)]),
    ]
    for i in range(3):
        n=5+i
        edges=[p for p in combinations(range(n),2) if rng.randrange(3)!=0]
        facts.append((f"seeded-maxcut-{i}",n,edges))
    records=[]
    for tag,n,edges in facts:
        edges=sorted(tuple(sorted(edge)) for edge in edges)
        optimal,witness=maxcut(n,edges)
        by_brute_force=max(sum((mask>>u&1)!=(mask>>v&1) for u,v in edges) for mask in range(1<<n))
        assert by_brute_force==optimal
        for threshold in (optimal,optimal+1):
            records.append({"id":f"{tag}:{threshold}","nodes":n,"edges":edges,
                            "threshold":threshold,"exact_maxcut":optimal,"maxcut_witness":witness,
                            "expected_negative":optimal>=threshold})
    return records


def build(seed):
    rng=random.Random(seed)
    tri=[(0,1,-1),(1,2,1),(2,0,1)]
    pent=[(i,(i+1)%5,-1 if i in (0,3) else 1) for i in range(5)]
    bow=tri+[(0,3,-1),(3,4,-1),(4,0,1)]
    k5=[(u,v,1 if (u+v)%4 else -1) for u,v in combinations(range(5),2)]
    all_positive=[(u,v,1) for u,v in combinations(range(5),2)]
    net_specs=[
        ("isolated-even",2,[]),
        ("odd-degree-unit-pair",2,[(0,1,-1)]),
        ("odd-degree-positive-path",3,[(0,1,1),(1,2,1)]),
        ("triangle-zero-tie",3,tri),
        ("odd-cycle-obstruction",5,pent),
        ("bow-tie-vertex-even",5,bow),
        ("complete-graph-signed",5,k5),
        ("complete-graph-positive",5,all_positive),
        ("disconnected-cycles",6,tri+[(3,4,-1),(4,5,1),(5,3,-1)]),
    ]
    for i in range(4):
        n=4+i
        net_specs.append((f"seeded-cycle-{i}",n,[(j,(j+1)%n,rng.choice((-1,1))) for j in range(n)]))
    networks=[original_network(tag,n,edges,rng) for tag,n,edges in net_specs]
    return {"seed":seed,"z3_version":z3.get_version_string(),
            "networks":networks,"reductions":source_cases(rng)}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--seed",required=True,type=int)
    args=cli.parse_args()
    print(json.dumps(build(args.seed),indent=2,sort_keys=True))
