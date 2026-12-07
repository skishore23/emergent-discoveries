"""Prospective catalogue and complete Latin inputs with original exact controls."""
import argparse
from itertools import permutations
import json
import random

import z3

from symbol_reference import exact_menu, exchange


def cycle(positive,negative,offset=0):
    n=len(positive)
    assert len(negative)==n
    return [(offset+i,offset+i,positive[i]) for i in range(n)] + [
        (offset+(i+1)%n,offset+i,negative[i]) for i in range(n)
    ]


def cycle_order(n, positive, negative, offset=0):
    return cycle([positive]*n,[negative]*n,offset)


def relabel(records,queries,rng):
    changes=[]
    for axis in range(3):
        labels=sorted({row[axis] for row in records})
        changes.append(dict(zip(labels,rng.sample(range(211,451),len(labels)))))
    renamed=[tuple(changes[axis][label] for axis,label in enumerate(row)) for row in records]
    rng.shuffle(renamed)
    return renamed, [(changes[2][source],changes[2][destination]) for source,destination in queries]


def latin_test(table):
    labels=set(range(len(table)))
    assert all(set(row)==labels for row in table)
    assert all(set(column)==labels for column in zip(*table))


def group_catalogue(table):
    latin_test(table)
    return [(i,j,value) for i,row in enumerate(table) for j,value in enumerate(row)]


def normalized_abelian(records):
    rows=sorted({r for r,_,_ in records})
    cols=sorted({c for _,c,_ in records})
    lookup={(r,c):s for r,c,s in records}
    n=len(rows)
    assert len(cols)==n and len(lookup)==n*n
    left={lookup[r,cols[0]]:r for r in rows}
    right={lookup[rows[0],c]:c for c in cols}
    assert set(left)==set(right)
    op={(x,y):lookup[r,c] for x,r in left.items() for y,c in right.items()}
    return all(op[x,y]==op[y,x] and
               all(op[op[x,y],z]==op[x,op[y,z]] for z in left)
               for x in left for y in left)


def add_case(data,name,family,records,pairs,rng,scope="sparse"):
    records, targets=relabel(records,pairs,rng)
    report=[]
    for source,destination in targets:
        report.append({"source":source,"destination":destination,
                       "integer":exchange(records,source,destination),
                       "rational":exchange(records,source,destination,True)})
    item={"id":name,"family":family,"scope":scope,"records":records,"queries":report}
    if scope=="complete":
        item["ordinary_abelian"]=normalized_abelian(records)
    elif len(records)<=14:
        item["native_menu"]=exact_menu(records)
    data.append(item)


def build(seed):
    rng=random.Random(seed)
    data=[]
    for k in (3,4,5,7):
        add_case(data,f"torsion-{k}","cycles with repeated symbols",
                 cycle_order(k,0,1),[(1,0)],rng)
    add_case(data,"coprime disjoint components","composed torsion",
             cycle_order(3,0,1) + cycle_order(5,0,1,3),[(1,0)],rng)
    add_case(data,"common factor disjoint components","composed torsion",
             cycle_order(4,0,1) + cycle_order(6,0,1,4),[(1,0)],rng)
    add_case(data,"infinite independent symbol direction","unique symbols",
             cycle([0,2,4],[1,3,5]),[(1,0),(4,2)],rng)
    add_case(data,"long row-column exchange","long cycle",
             cycle([3,0,1,2,5],[1,2,5,4,0]),[(4,3)],rng)
    core=[(0,1,2),(0,2,1),(1,0,3),(2,0,1),(1,2,0),(2,1,0)]
    extra=[(3,3,4),(4,4,5),(5,5,6)]
    add_case(data,"core with isolated records","incomplete six-cell prefix",
             core+extra,[(3,2)],rng)
    add_case(data,"core with real prefix","complete six-cell prefix",
             core+extra+[(0,6,7)],[(3,2)],rng)
    for n in (6,8,9):
        table=[[(a+b)%n for b in range(n)] for a in range(n)]
        add_case(data,f"cyclic-{n}","abelian groups",group_catalogue(table),
                 [(0,1),(0,2),(1,n-1)],rng,"complete")
    permutations_3=list(permutations(range(3)))
    table=[[permutations_3.index(tuple(a[j] for j in b)) for b in permutations_3]
           for a in permutations_3]
    add_case(data,"symmetric-group","nonabelian groups",group_catalogue(table),
             [(0,3),(0,1),(4,3)],rng,"complete")
    base=[[(a+b)%8 for b in range(8)] for a in range(8)]
    for i in (1,5):
        for j in (1,5):
            base[i][j]=(base[i][j]+4)%8
    add_case(data,"symmetric Latin trade","nontrivial Latin table",group_catalogue(base),
             [(0,1),(2,6),(0,4)],rng,"complete")
    return {"seed":seed,"z3_version":z3.get_version_string(),"configurations":data}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--seed",required=True,type=int)
    args=cli.parse_args()
    print(json.dumps(build(args.seed),indent=2,sort_keys=True))
