"""Exact ADR372 frozen released and directly prescribed velocity transcripts."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import time


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def matvec(a,x):
    return [dot(row,x) for row in a]


def det(a):
    if not a:
        return F(1)
    return sum((-1)**i*a[0][i]*det([r[:i]+r[i+1:] for r in a[1:]])
               for i in range(len(a)))


def eliminate(rows,width):
    a = [list(map(F,row)) for row in rows]
    pivots = []
    for j in range(width):
        r = len(pivots)
        i = next((i for i in range(r,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[r],a[i] = a[i],a[r]
        a[r] = [x/a[r][j] for x in a[r]]
        for i,row in enumerate(a):
            if i != r:
                a[i] = [x-row[j]*y for x,y in zip(row,a[r])]
        pivots.append(j)
    return a,pivots


def solve(a,b):
    reduced,pivots = eliminate([row+[rhs] for row,rhs in zip(a,b)],len(a[0]))
    assert all(any(row[:-1]) or row[-1] == 0 for row in reduced)
    assert pivots == list(range(len(a[0])))
    x = [row[-1] for row in reduced[:len(pivots)]]
    assert matvec(a,x) == b
    return x


def construct(epsilon):
    # Two-support first reply. Cross rows are both (1/4,1/4);
    # the perturbation is in the first-coordinate difference mode to axis 4.
    r = [[F(1),F(-1,2),F(1,4),F(1,4)+epsilon],
         [F(-1,2),F(1),F(1,4),F(1,4)-epsilon],
         [F(1,4),F(1,4),F(1),F(1,4)],
         [F(1,4)+epsilon,F(1,4)-epsilon,F(1,4),F(1)]]
    assert [r[i][i] for i in range(4)] == [1]*4
    assert all(r[i][j] == r[j][i] for i in range(4) for j in range(4))
    minors = {' '.join(map(str,k)):det([[r[i][j] for j in k] for i in k])
              for size in range(1,5) for k in combinations(range(4),size)}
    assert min(minors.values()) > 0
    basis = [[1,1,0,0],[1,-1,0,0],[0,0,1,0],[0,0,0,1]]
    change = [[dot(x,matvec(r,y)) for y in basis] for x in basis]
    a,c = change[0][0],change[0][1:]
    schur = [[change[i+1][j+1]-c[i]*c[j]/a for j in range(3)] for i in range(3)]
    assert a == 1 and c == [0,F(1,2),F(1,2)]
    assert [schur[i][i] for i in range(3)] == [3,F(3,4),F(3,4)]
    assert det(schur)*a == 4*det(r)
    for i in range(4):
        for j in range(4):
            assert change[i][j] == (a if i == j == 0 else c[max(i,j)-1]
               if min(i,j) == 0 else schur[i-1][j-1]+c[i-1]*c[j-1]/a)
    return r,minors,schur


EDGES = list(combinations(range(4),2))
AXES = [[F(i == j) for i in range(4)] for j in range(4)]


def equations(velocities,forces):
    rows,rhs = [],[]
    for y,g in zip(velocities,forces):
        for i in range(4):
            rows.append([y[b] if i == a else y[a] if i == b else F(0) for a,b in EDGES])
            rhs.append(g[i]-y[i])
    return rows,rhs


def run(path):
    source = path.read_bytes()
    p = json.loads(source)
    assert p['dimension'] == 4 and p['resistance_diagonal'] == [1]*4 and p['seeds'] == []
    assert p['second_force'] == ('unit vector at smallest zero coordinate of first observed velocity, '
                                'else smallest absolute coordinate with least index tie break')
    assert p['third_force'] == 'first coordinate axis independent of the first two forces'
    start = time.perf_counter()
    arms = []
    for epsilon in (F(0),F(1,4)):
        r,minors,schur = construct(epsilon)
        g1 = list(map(F,p['first_force']))
        y1 = solve(r,g1)
        g2 = AXES[min(range(4),key=lambda i:(abs(y1[i]),i))]
        y2 = solve(r,g2)
        g3 = next(e for e in AXES if len(eliminate([g1,g2,e],4)[1]) == 3)
        y3 = solve(r,g3)
        g,y = [g1,g2,g3],[y1,y2,y3]
        assert [matvec(r,v) for v in y] == g
        rows,rhs = equations(y,g)
        ranks = [len(eliminate(rows[:4*n],6)[1]) for n in (1,2,3)]
        assert ranks == [3,5,6]
        assert solve(rows,rhs) == [r[i][j] for i,j in EDGES]
        direct = [list(map(F,v)) for v in p['direct_velocities']]
        assert len(eliminate(direct,4)[1]) == 2
        direct_force = [matvec(r,v) for v in direct]
        drows,drhs = equations(direct,direct_force)
        assert solve(drows,drhs) == [r[i][j] for i,j in EDGES]
        assert [solve(r,b) for b in direct_force] == direct
        arms.append({'resistance':r,'principal_minors':minors,'first_schur':schur,
                     'forces':g,'velocities':y,'released_constraint_ranks':ranks,
                     'direct':{'prescribed_velocities':direct,'observed_forces':direct_force,
                               'off_diagonal_rank':6}})
    a,b = arms
    assert a['resistance'] != b['resistance'] and a['forces'] == b['forces']
    assert a['velocities'][:2] == b['velocities'][:2] and a['velocities'][2] != b['velocities'][2]
    return {'freeze_sha256':hashlib.sha256(source).hexdigest(),'arms':arms,
            'fixture_computation_wall_seconds':time.perf_counter()-start,
            'fixture_count':1,'extra_cases':0}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('freeze',type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.freeze),indent=2,default=str))

