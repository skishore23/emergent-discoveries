"""Check original named certificates and both sides of the MAX-CUT threshold."""
import argparse
from collections import Counter, defaultdict
import importlib.util
from itertools import product
import json
from pathlib import Path

from joint_cases import signed_value
from parity_reference import balance, cut_margin, original_disclosures


def candidate_edges(signed):
    return [(u,v,w+2) for u,v,w in signed]


def check_arc_instance(n,edges):
    allowed = set()
    degree=[0]*n
    for u,v,width in edges:
        assert 0<=u<n and 0<=v<n and u!=v and width in (1,3)
        pair=frozenset((u,v))
        assert pair not in allowed
        allowed.add(pair)
        degree[u]+=1
        degree[v]+=1
    assert all(d%2==0 for d in degree)
    return allowed


def original_check(n, arcs, witness, expected_margin):
    bits=witness["bits"]
    assert len(arcs)==len(bits) and all(type(bit) is int and bit in (0,1) for bit in bits)
    assert all(not x%2 for x in balance(n,arcs,bits))
    cut=witness["cut"]
    assert type(cut) is int and 0<=cut<1<<n
    assert cut_margin(n,arcs,[0]*n,cut,bits)==expected_margin==witness["margin"]


def check_network(module,case):
    n,edges = case["nodes"],candidate_edges(case["signed_edges"])
    if not case["all_degrees_even"]:
        try:
            module.signed_cut(n,edges,0)
        except ValueError:
            return {"id":case["id"],"status":"outside","ordinary":case["exact_original"]}
        raise AssertionError("odd support escaped the scope check")
    check_arc_instance(n,edges)
    arcs=[(i,j,0,w) for u,v,w in edges for i,j in ((u,v),(v,u))]
    labels = original_disclosures(n,arcs,[0]*n) if len(arcs)<=8 else None
    witnesses=[]
    for mask in range(1<<n):
        expected=signed_value(case["signed_edges"],mask)
        answer=module.signed_cut(n,edges,mask)
        original_check(n,arcs,answer,expected)
        if labels is not None:
            assert min(cut_margin(n,arcs,[0]*n,mask,r) for r in labels)==expected
        witnesses.append(answer)
    best=min(item["margin"] for item in witnesses)
    assert best==case["exact_original"]["minimum"]
    return {"id":case["id"],"status":"saturated" if best>=0 else "negative",
            "minimum":best,"cuts":len(witnesses),"original_witnesses":witnesses}



def verify_stronger_reduction_scope(n,edges):
    full=defaultdict(list)
    positive=defaultdict(list)
    negative_ends=[]
    for u,v,w in edges:
        full[u].append(v)
        full[v].append(u)
        if w==1:
            negative_ends.extend((u,v))
        else:
            positive[u].append(v)
            positive[v].append(u)
    assert len(negative_ends)==len(set(negative_ends))
    seen={0}
    queue=[0]
    for u in queue:
        for v in positive[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    assert len(seen)==n
    side={0:0}
    queue=[0]
    for u in queue:
        for v in full[u]:
            if v not in side:
                side[v]=1-side[u]
                queue.append(v)
            assert side[u]!=side[v]
    assert len(side)==n


def check_reduction(module,case):
    n, edges, k = [case[field] for field in ("nodes","edges","threshold")]
    if k>len(edges):
        try:
            module.reduce_maxcut(n,edges,k)
        except ValueError:
            return {"id":case["id"],"status":"trivial-threshold-outside"}
        raise AssertionError("source trivial threshold was not separately handled")
    reduced=module.reduce_maxcut(n,edges,k)
    N, expanded = reduced["n"],reduced["edges"]
    assert reduced["source_order"]==n and reduced["source_edges"]==edges and reduced["threshold"]==k
    support=check_arc_instance(N,expanded)
    verify_stronger_reduction_scope(N,expanded)
    weights={frozenset((u,v)): w-2 for u,v,w in expanded}
    o=defaultdict(int)
    used_vertices=set()
    used_edges=set()
    path_checks=0
    for u,a,b,c,v,sign in reduced["paths"]:
        assert 0<=u<n+2 and 0<=v<n+2 and u!=v
        internal={a,b,c}
        assert len(internal)==3 and min(internal)>=n+2 and max(internal)<N
        assert not internal & used_vertices
        used_vertices.update(internal)
        path_edges=[frozenset((p,q)) for p,q in zip((u,a,b,c),(a,b,c,v))]
        assert not set(path_edges)&used_edges
        used_edges.update(path_edges)
        ws=[weights[e] for e in path_edges]
        local_min={}
        for end in (0,1):
            values=[]
            for center in product((0,1),repeat=3):
                labels=(0,*center,end)
                values.append(sum(weight for i,weight in enumerate(ws) if labels[i]!=labels[i+1]))
                path_checks+=1
            local_min[end]=min(values)
        assert local_min=={0:0,1:-1 if sign else 1}
        o[frozenset((u,v))]+=local_min[1]
    assert support==used_edges and used_vertices==set(range(n+2,N))
    m=len(edges)
    target={frozenset(edge):-2 for edge in edges}
    target.update({frozenset((i,a)):2*(m+1) for i in range(n) for a in (n,n+1)})
    target[frozenset((n,n+1))]=2*(k-1-n*(m+1))
    assert o==target
    weighted=[(min(pair),max(pair),cost) for pair,cost in o.items()]
    values=[signed_value(weighted,mask) for mask in range(1<<(n+2))]
    true_min=min(values)
    assert true_min==2*min(0,k-1-case["exact_maxcut"])
    assert (true_min<0)==case["expected_negative"]
    arcs=[(i,j,0,w) for u,v,w in expanded for i,j in ((u,v),(v,u))]
    # Verify actual legal all-zero flow and the attaining native parities on core cuts.
    assert balance(N,arcs,[0]*len(arcs))==(0,)*N
    representative_masks={0,values.index(true_min),case["maxcut_witness"]|(1<<n)}
    verified=[]
    for mask in sorted(representative_masks):
        shore=module.extend_cut(reduced,mask)
        assert shore % (1<<(n+2))==mask
        answer=module.signed_cut(N,expanded,shore)
        original_check(N,arcs,answer,values[mask])
        verified.append({"core":mask,"witness":answer})
    assert len(verified)>1
    return {"id":case["id"],"status":"negative" if true_min<0 else "saturated",
            "expanded_vertices":N,"expanded_edges":len(expanded),
            "gadget_assignment_checks":path_checks,"core_cuts":len(values),
            "minimum":true_min,"threshold":k,"original_witnesses":verified}


def run(module,packet):
    net=[check_network(module,item) for item in packet["networks"]]
    red=[check_reduction(module,item) for item in packet["reductions"]]
    checked=next(row for row in net if row.get("minimum",0)<0)
    source=next(case for case in packet["networks"] if case["id"]==checked["id"])
    good=next(item for item in checked["original_witnesses"] if item["margin"]<0)
    broken=good["bits"].copy()
    broken[0]^=1
    try:
        original_check(source["nodes"],source["arcs"],good|{"bits":broken},good["margin"])
    except AssertionError:
        pass
    else:
        raise AssertionError("corrupted original cut certificate was accepted")
    return {"seed":packet["seed"],"native_cases":len(net),"source_thresholds":len(red),
        "original_tamper_rejections":1,
        "native_outcomes":dict(Counter(row["status"] for row in net)),
        "reduction_outcomes":dict(Counter(row["status"] for row in red)),
        "verified_native_cut_minima":sum(row.get("cuts",0) for row in net),
        "gadget_local_assignments":sum(row.get("gadget_assignment_checks",0) for row in red),
        "original_obstruction_replays":sum(item["witness"]["margin"]<0 for row in red
                                            for item in row.get("original_witnesses",[])),
        "source_core_cuts_checked":sum(row.get("core_cuts",0) for row in red),
        "max_expanded_vertices":max(row.get("expanded_vertices",0) for row in red),
        "networks":net,"reductions":red}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--candidate",required=True,type=Path)
    cli.add_argument("--packet",required=True,type=Path)
    args=cli.parse_args()
    spec=importlib.util.spec_from_file_location("signed_dispatch",args.candidate)
    candidate=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(candidate)
    print(json.dumps(run(candidate,json.loads(args.packet.read_text())),indent=2,sort_keys=True))
