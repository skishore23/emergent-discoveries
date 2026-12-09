"""Independent exact verifier for generated finite threshold tables."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import sys

PAIRS = (("L","R"), ("L","O"), ("I","R"))
ROLE = {"L":0,"R":1,"I":2,"O":2}


def solve_three(planes):
    system = [[F(x) for x in (*row[1:],-row[0])] for row in planes]
    for column in range(3):
        first = next((i for i in range(column,3) if system[i][column]),None)
        if first is None:
            return None
        system[column],system[first]=system[first],system[column]
        divisor=system[column][column]
        system[column]=[x/divisor for x in system[column]]
        for j in range(3):
            if j!=column:
                factor=system[j][column]
                system[j]=[a-factor*b for a,b in zip(system[j],system[column])]
    return tuple(row[3] for row in system)


def case_data(mode):
    if mode=="products":
        return [(PAIRS,ROLE)]
    return [((("L","R"),),{"L":a,"R":b}) for a,b in combinations(range(3),2)]


def masses(point):
    p,a,b=point
    return {"L":2-4*a,"R":2-4*b,"I":2-4*p+4*b,"O":2-4*p+4*a}


def direct_union(table, pairs, roles, point):
    x=masses(point)
    all_lengths=[]
    for compartment in range(3):
        cuts={F(0),F(1)}
        for name,index in roles.items():
            left,right=table[index][compartment]
            u=(x[name]-left)/(right-left)
            if 0<u<1:
                cuts.add(u)
        width=0
        points=sorted(cuts)
        for lo,hi in zip(points,points[1:]):
            u=(lo+hi)/2
            kept=set()
            for name,index in roles.items():
                left,right=table[index][compartment]
                if x[name]<left+(right-left)*u:
                    kept.add(name)
            if any(a in kept and b in kept for a,b in pairs):
                width+=hi-lo
        all_lengths.append(width)
    return sum(all_lengths)


def plane_form(row):
    pivot=next((x for x in row if x),None)
    return tuple(x/pivot for x in row) if pivot is not None else None


def reconstructed_planes(table,roles):
    domain = [(0,1,0,0), (-1,1,0,0), (1,0,2,0), (-1,0,2,0),
              (1,0,0,2), (-1,0,0,2), (0,-1,1,1)]
    forms = {plane_form(tuple(map(F,row))) for row in domain}
    # Obtain crossing affine coefficients by evaluating the threshold at four points.
    for compartment in range(3):
        crossings=[(F(0),)*4,(F(1),F(0),F(0),F(0))]
        for name,index in roles.items():
            start,end=table[index][compartment]
            values=[(masses(v)[name]-start)/F(end-start)
                    for v in ((0,0,0),(1,0,0),(0,1,0),(0,0,1))]
            crossings.append((values[0], *(v-values[0] for v in values[1:])))
        for x,y in combinations(crossings,2):
            diff=tuple(a-b for a,b in zip(x,y))
            if any(diff[1:]):
                forms.add(plane_form(diff))
    return forms


def feasible(point):
    p,a,b=point
    return 0<=p<=1 and abs(a)<=F(1,2) and abs(b)<=F(1,2) and a+b<=p


def verify(path):
    artifact=json.loads(path.read_text())
    table=artifact["table"]
    for role,row in enumerate(table):
        assert row[role]==[2,3]
        assert all(0<=x<=3 and 0<=y<=3 and 1<=abs(x-y)<=2 for x,y in row)
        assert all(sum(F(1,abs(x-y)) for x,y in row if min(x,y)<=i<max(x,y))==1
                   for i in range(3))
    counts=[]
    cases = case_data(artifact["mode"])
    assert len(cases)==len(artifact["certificates"])
    for (pairs,roles),cert in zip(cases,artifact["certificates"]):
        # The generator lists every breakpoint plane relevant to a pair. The
        # independent reconstruction uses all endpoints in the same compartment
        # and can add irrelevant planes. Verify it on its own full subdivision.
        derived=reconstructed_planes(table,roles)
        recorded={plane_form(tuple(map(F,row))) for row in cert["planes"]}
        assert recorded<=derived, str(path)
        recorded_vertices={tuple(map(F,p)) for p in cert["vertices"]}
        expected_vertices=set()
        all_vertices=set()
        for triple in combinations(sorted(derived),3):
            point=solve_three(triple)
            if point is not None and feasible(point):
                all_vertices.add(point)
                if set(triple)<=recorded:
                    expected_vertices.add(point)
        assert expected_vertices==recorded_vertices
        assert all(direct_union(table,pairs,roles,p)<=4*p[0] for p in all_vertices)
        counts.append(len(all_vertices))
    print(path.name, "independent chart vertices", counts, "verified", artifact["table"])


if __name__=="__main__":
    for argument in sys.argv[1:]:
        verify(Path(argument))
