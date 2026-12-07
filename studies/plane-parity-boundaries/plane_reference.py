"""Independent original map walks, literal arcs, and edge bipartization."""
from itertools import product

from parity_reference import cut_margin, original_disclosures


def successors(rotations):
    return {i: row[(index+1)%len(row)] for row in rotations for index,i in enumerate(row)}


def partition(step):
    left=set(step)
    cycles=[]
    while left:
        start=i=min(left)
        row=[]
        while i in left:
            left.remove(i)
            row.append(i)
            i=step[i]
        assert i==start
        cycles.append(row)
    return cycles


def map_data(rotations, widths):
    n_darts=2*len(widths)
    rotate=successors(rotations)
    assert set(rotate)==set(range(n_darts))
    assert len(rotate)==sum(map(len,rotations))
    face_step={i:rotate[i^1] for i in rotate}
    faces=partition(face_step)
    face_of={d:f for f,row in enumerate(faces) for d in row}
    node_of={d:v for v,row in enumerate(rotations) for d in row}
    connected={0}
    todo=[0]
    for d in todo:
        for j in (rotate[d],d^1):
            if j not in connected:
                connected.add(j)
                todo.append(j)
    plane=(len(connected)==n_darts and len(rotations)-len(widths)+len(faces)==2)
    arcs=[(node_of[i],node_of[i^1],0,widths[i//2][i%2]) for i in range(n_darts)]
    return {"arcs":arcs,"faces":faces,"face_of":face_of,"node_of":node_of,"plane":plane,
            "face_step":face_step}


def dualize(rotations):
    rotate=successors(rotations)
    return partition({i:rotate[i^1] for i in rotate})


def shore_statistics(rotations,widths,shore):
    topo=map_data(rotations,widths)
    assert topo["plane"]
    boundary=[]
    signed=0
    for i in range(len(widths)):
        first=2*i
        u,v=topo["node_of"][first],topo["node_of"][first+1]
        if (shore>>u&1)==(shore>>v&1):
            continue
        d=first if shore>>u&1 else first+1
        a,b=topo["face_of"][d],topo["face_of"][d^1]
        boundary.append((a,b,d))
        signed+=widths[d//2][d%2]-2
    # Assign the original dual face labels to the two sides of a dual cut.
    maximum=max(sum((mask>>a&1)!=(mask>>b&1) for a,b,_ in boundary)
                for mask in range(1<<len(topo["faces"])))
    correction=len(boundary)-maximum
    return {"signed":signed,"correction":correction,"expected":signed+correction,"boundary":boundary}


def enumerate_native(rotations,widths):
    topo=map_data(rotations,widths)
    assert topo["plane"]
    n=len(rotations)
    labels=original_disclosures(n,topo["arcs"],[0]*n)
    scores=[]
    for shore in range(1<<n):
        anatomy=shore_statistics(rotations,widths,shore)
        low=min(cut_margin(n,topo["arcs"],[0]*n,shore,r) for r in labels)
        assert low==anatomy["expected"]
        scores.append({"shore":shore,"original_minimum":low,**anatomy})
    return scores
