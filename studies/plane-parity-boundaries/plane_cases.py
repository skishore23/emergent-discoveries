"""Original rotations, direct bit disclosures, and circuit controls."""
import argparse
from collections import defaultdict
import json
from math import atan2
import random

from plane_reference import dualize, enumerate_native, map_data


def geometry(edges, xy):
    turns=defaultdict(list)
    for i,(u,v) in enumerate(edges):
        for d,a,b in ((2*i,u,v),(2*i+1,v,u)):
            x,y=xy[a]
            z,w=xy[b]
            turns[a].append((atan2(w-y,z-x),d))
    return [[d for _,d in sorted(turns[v])] for v in range(len(xy))]


def relabel(rotations,widths,rng):
    labeled=list(range(len(widths)))
    rng.shuffle(labeled)
    rename={}
    new_widths=[None]*len(widths)
    for before,after in enumerate(labeled):
        if rng.randrange(2):
            rename[2*before],rename[2*before+1]=2*after+1,2*after
            new_widths[after]=widths[before][::-1]
        else:
            rename[2*before],rename[2*before+1]=2*after,2*after+1
            new_widths[after]=widths[before]
    new_rotations=[[rename[d] for d in row] for row in rotations]
    rng.shuffle(new_rotations)
    for i,row in enumerate(new_rotations):
        k=rng.randrange(len(row))
        new_rotations[i]=row[k:]+row[:k]
    return new_rotations,new_widths


def circuits(topology,widths):
    by_face=defaultdict(list)
    for edge in range(len(widths)):
        for d in (edge*2,edge*2+1):
            a,b=topology["face_of"][d],topology["face_of"][d^1]
            by_face[a].append((b,d))
    found=[]

    def visit(root,vertices,darts,used):
        for end,d in by_face[vertices[-1]]:
            if d//2 in used:
                continue
            trail=(*darts,d)
            if end==root:
                weight=sum(widths[t//2][t%2]-2 for t in trail)
                found.append({"darts":trail,"signed":weight,"predicted":weight+len(trail)%2})
            elif end>root and end not in vertices:
                visit(root,(*vertices,end),trail,used|{d//2})

    for face in range(len(topology["faces"])):
        visit(face,(face,),(),set())
    return found



def bond_shores(n,arcs):
    adjacency=[set() for _ in range(n)]
    for u,v,_,_ in arcs:
        if u!=v:
            adjacency[u].add(v)
            adjacency[v].add(u)

    def connected(vertices):
        root=min(vertices)
        reached={root}
        queue=[root]
        for u in queue:
            for v in adjacency[u] & vertices:
                if v not in reached:
                    reached.add(v)
                    queue.append(v)
        return reached==vertices

    all_vertices=set(range(n))
    bonds=set()
    for mask in range(1,(1<<n)-1):
        side={v for v in all_vertices if (mask>>v)&1}
        if connected(side) and connected(all_vertices-side):
            bonds.add(mask)
    return bonds


def verification_record(case_id,rotations,widths,plane_expected):
    assert len(rotations)<=5 and len(widths)<=8

    topology=map_data(rotations,widths)
    assert topology["plane"]==plane_expected
    case={"id":case_id,"rotations":rotations,"widths":widths,"plane":plane_expected}
    if plane_expected:
        cuts=enumerate_native(rotations,widths)
        known=circuits(topology,widths)
        by_darts={frozenset(d for _,_,d in row["boundary"]):row for row in cuts}
        for cycle in known:
            row=by_darts[frozenset(cycle["darts"])]
            assert row["original_minimum"]==cycle["predicted"]
        signed=min(row["signed"] for row in cuts)
        true=min(row["original_minimum"] for row in cuts)
        assert (true<0)==any(cycle["predicted"]<0 for cycle in known)
        bonds=bond_shores(len(rotations),topology["arcs"])
        native_bond_min = min((row["signed"]+len(row["boundary"])%2
                               for row in cuts if row["shore"] in bonds),default=0)
        assert (native_bond_min<0)==(true<0)
        case|={"cut_table":cuts,"dual_circuits":known,
               "native_bond_min":native_bond_min,"oriented_native_bonds":len(bonds),
               "min_signed":signed,"min_original":true}
    return case


def build(seed):
    rng=random.Random(seed)
    triangle=[[0,5],[1,2],[3,4]]
    four_path_dual=[[0,2,4,8],[13,7,3,1],[5,6],[9,10],[11,12]]
    # Last path is 0--3--4--1, so the two long paths here have lengths 2 and 3.
    # Add one subdivision to make its length four.
    four_path_dual[1]=[15,7,3,1]
    four_path_dual.append([13,14])
    wheel=geometry([(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1)],
                   [(0,0),(2,0),(0,2),(-2,0),(0,-2)])
    tetra=geometry([(u,v) for u in range(4) for v in range(u+1,4)],
                   [(0,0),(4,0),(2,5),(2,1)])
    tree=geometry([(0,1),(1,2),(1,3)],[(0,0),(1,0),(2,1),(2,-1)])
    specs=[
        ("signed-three-edge-tree",tree,[[1,1],[1,1],[3,3]],True),
        ("signed-triangle-tie",triangle,[[1,1]]*3,True),
        ("asymmetric-triangle",triangle,[[1,5],[3,1],[5,1]],True),
        ("primal-parallel",[[0,2,4],[5,3,1]],[[1,3],[3,1],[5,3]],True),
        ("primal-loop-and-bridge",[[0,1,2],[3]],[[1,5],[1,1]],True),
        ("dual-digon-and-six-cycle",dualize(four_path_dual),[[1,1]]*8,True),
        ("nonplane-bouquet",[[0,2,1,3]],[[1,1],[3,3]],False),
    ]
    for name,rotation in (("wheel",wheel),("tetrahedron",tetra)):
        for i in range(3):
            widths=[[rng.choice([1,3,5]) for _ in (0,1)] for _ in range(sum(map(len,rotation))//2)]
            specs.append((f"{name}-{i}",rotation,widths,True))
    records=[]
    for name,rotations,widths,plane in specs:
        renamed, capacities = relabel(rotations,widths,rng)
        records.append(verification_record(name,renamed,capacities,plane))
    return {"seed":seed,"configurations":records}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--seed",required=True,type=int)
    args=cli.parse_args()
    print(json.dumps(build(args.seed),indent=2,sort_keys=True))
