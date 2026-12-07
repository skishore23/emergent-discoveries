"""Independently reconstruct unit imbalance by Euler tours in symmetric capacity-two networks."""
from collections import defaultdict
from itertools import combinations
import random

from parity_reference import balance


def euler_lift(n, arcs, bits):
    """Choose named assignments for each even-degree graph of unequal pairs."""
    slot = {(u,v):i for i,(u,v,lo,hi) in enumerate(arcs)}
    assert len(slot)==len(arcs)
    assert all(lo==0 and hi==2 and u!=v and (v,u) in slot for u,v,lo,hi in arcs)
    adjacency = defaultdict(set)
    flow = list(bits)
    for u,v in slot:
        if u<v and bits[slot[u,v]]!=bits[slot[v,u]]:
            adjacency[u].add(v)
            adjacency[v].add(u)
    assert all(len(neighbors)%2==0 for neighbors in adjacency.values())
    for root in range(n):
        current=root
        while adjacency[current]:
            following=min(adjacency[current])
            adjacency[current].remove(following)
            adjacency[following].remove(current)
            first,second=slot[current,following],slot[following,current]
            flow[first],flow[second]=(1,0) if bits[first] else (2,1)
            current=following
        assert current==root
    assert balance(n,arcs,flow)==(0,)*n
    return flow


def cases(seed):
    rng=random.Random(seed)
    results=[]
    for n in (6,8):
        pairs=list(combinations(range(n),2))
        arcs=[(u,v,0,2) for a,b in pairs for u,v in ((a,b),(b,a))]
        rng.shuffle(arcs)
        slot={(u,v):i for i,(u,v,_,_) in enumerate(arcs)}
        disclosures=[]
        for pattern in range(8):
            bits=[0]*len(arcs)
            for _ in range(3+pattern):
                a,b,c=rng.sample(range(n),3)
                for u,v in ((a,b),(b,c),(c,a)):
                    bits[slot[u,v]]^=1
            assert all(x%2==0 for x in balance(n,arcs,bits))
            disclosures.append(bits)
        results.append({"id":f"symmetric-{n}","nodes":n,"arcs":arcs,"supply":[0]*n,
                        "disclosures":disclosures,"affine_dimension":len(arcs)-n+1})
    return results


def score(module,seed):
    entries=[]
    for case in cases(seed):
        n,arcs,b = [case[k] for k in ("nodes","arcs","supply")]
        assert module.solve(n,arcs,b)["status"]=="saturated"
        checked=[]
        for bits in case["disclosures"]:
            candidate=module.lift(n,arcs,b,bits)
            ordinary=euler_lift(n,arcs,bits)
            for flow in (candidate,ordinary):
                assert len(flow)==len(arcs)
                assert all(lo<=x<=hi and x%2==bit for (_,_,lo,hi),bit,x in zip(arcs,bits,flow))
                assert balance(n,arcs,flow)==tuple(b)
            checked.append({"bits":bits,"candidate":candidate,"ordinary_euler":ordinary})
        entries.append(case | {"verified_lifts":checked})
    return entries
