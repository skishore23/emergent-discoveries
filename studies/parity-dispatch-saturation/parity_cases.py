"""Create original dispatch arrays and exhaustive independent labels after the freeze."""
import argparse
from itertools import product
from math import prod
import json
import random

from parity_reference import balance, cut_margin, native_flows, original_disclosures


def named_case(name, family, n, arcs, b, rng):
    labels=list(range(n))
    rng.shuffle(labels)
    order=list(range(len(arcs)))
    rng.shuffle(order)
    return {"id":name,"family":family,"nodes":n,
            "arcs":[[labels[u],labels[v],lo,hi] for u,v,lo,hi in (arcs[i] for i in order)],
            "supply":[b[i] for i in sorted(range(n),key=labels.__getitem__)]}


def construct(seed):
    rng=random.Random(seed)
    data=[]
    swap_bounds=[(0,1,-1,3),(1,0,-1,3),(0,0,-5,0),(1,1,1,1)]
    for i,net in enumerate((0,2,4,-4)):
        data.append(named_case(f"shared-negative-{i}","same signed-capacity network",2,
                               swap_bounds,[net,-net],random.Random(seed)))
    families=[
        ("parallel turns",3,[(0,1,0,1),(0,1,1,2),(1,2,-1,2),(2,0,0,2)],(1,0,-1)),
        ("modular obstruction",3,[(0,1,0,1),(1,2,0,1),(0,2,0,1)],(0,0,0)),
        ("positive even total",3,[(0,1,-1,1),(2,2,-3,-1)],(0,0,2)),
        ("negative even total",2,[(0,1,0,1),(0,0,1,2)],(-2,0)),
        ("empty affine despite circulation balance",4,
         [(0,1,0,1),(2,3,1,3),(3,2,-1,1)],(1,0,-1,0)),
        ("nonzero isolated pair signed",4,
         [(0,1,0,2),(1,0,0,2),(2,3,-1,2),(3,2,0,1)],(0,2,0,-2)),
        ("only compulsory signed arcs",3,[(0,1,-2,-2),(1,2,1,1),(2,2,-2,1)],(-2,3,-1)),
        ("nonempty budgetless fixed loop",1,[(0,0,-1,-1)],(0,)),
    ]
    data.extend(named_case(family,family,n,arcs,b,rng) for family,n,arcs,b in families)

    bow = [(0,1,0,1),(1,2,0,1),(2,0,0,1),(0,3,0,1),(3,4,0,1),(4,0,0,1)]
    turned = bow[:-1] + [(0,4,0,1)]
    theta = [(0,i,0,1) for i in (1,2,3)] + [(i,4,0,1) for i in (1,2,3)]
    for name, arcs, b, expected in [
        ("directed bow admits every disclosure", bow, [0]*5, True),
        ("turning one bow arc loses a disclosure", turned, [0]*5, False),
        ("theta from zero dispatch", theta, [0]*5, False),
        ("theta from positive dispatch", theta, [2,0,0,0,-2], False),
    ]:
        data.append(named_case(name,"unit-width structural tests",5,arcs,b,rng)
                    | {"structural_prediction":expected})

    for index in range(14):
        n=3+index%3
        arc_count=5+index%4
        arcs=[]
        for edge in range(arc_count):
            u=rng.randrange(n)
            v=(u+1)%n if edge<n else rng.randrange(n)
            lo=rng.randrange(-3,3)
            hi=lo+rng.randrange(4)
            arcs.append((u,v,lo,hi))
        baseline=[rng.randint(lo,hi) for _,_,lo,hi in arcs]
        b=list(balance(n,arcs,baseline))
        if index%3==0:
            b[0]-=2
            b[1]+=2
        data.append(named_case(f"seeded-network-{index}","random signed dispatch",n,arcs,b,rng))
    for case in data:
        n,arcs,b = [case[k] for k in ("nodes","arcs","supply")]
        assert 1<=n<=5 and len(arcs)<=8
        finite_choices=prod(hi-lo+1 for _,_,lo,hi in arcs)
        labels=original_disclosures(n,arcs,b)
        feasible=native_flows(n,arcs,b)
        if "structural_prediction" in case:
            assert feasible and (len(labels)==len(feasible))==case["structural_prediction"]
        local=[]
        for r in labels:
            local.append({"disclosure":list(r),"named_flow":feasible.get(r)})
        cut_table=[]
        for mask in range(1<<n):
            eligible = [cut_margin(n,arcs,b,mask,r) for r in labels]
            cut_table.append({"cut":[i for i in range(n) if (mask>>i)&1],
                              "expected_margin":min(eligible) if eligible else None})
        case["oracle"]={"enumerated_original_dispatches":finite_choices,"disclosures":local,"cut_minima":cut_table}
    return {"seed":seed,"configurations":data}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--seed",required=True,type=int)
    args=cli.parse_args()
    print(json.dumps(construct(args.seed),sort_keys=True,indent=2))
