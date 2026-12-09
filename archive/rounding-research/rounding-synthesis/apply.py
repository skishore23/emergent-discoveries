"""Run a certified product threshold table on an original grouped-cover input."""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

ROLES={"L":0,"R":1,"H":2}


def round_original(fixture, table):
    vertices=fixture["vertices"]
    groups={g["id"]:g for g in fixture["groups"]}
    x={v:F(data["mass"]) for v,data in vertices.items()}
    z={g:F(data["mass"]) for g,data in groups.items()}
    assert all(v>=0 for v in (*x.values(),*z.values()))
    for data in groups.values():
        for name,role in (("L","L"),("R","R"),("I","H"),("O","H")):
            assert all(vertices[v]["role"]==role for v in data[name])
    edges={g:{pair for a,b in ((d["L"],d["R"]),(d["L"],d["O"]),(d["I"],d["R"]))
                    for pair in product(a,b)} for g,d in groups.items()}
    assert all(x[u]+x[v]+z[g]>=1 for g,es in edges.items() for u,v in es)
    distribution={}
    for compartment in range(3):
        rules={v:table[ROLES[d["role"]]][compartment] for v,d in vertices.items()}
        breaks={F(0),F(1)}
        for v,(a,b) in rules.items():
            t=(4*x[v]-a)/(b-a)
            if 0<t<1:
                breaks.add(t)
        ordered=sorted(breaks)
        for l,r in zip(ordered,ordered[1:]):
            u=(l+r)/2
            selected=frozenset(v for v,(a,b) in rules.items() if 4*x[v]>=a+u*(b-a))
            distribution[selected]=distribution.get(selected,F(0))+(r-l)/3
    assert sum(distribution.values())==1
    details=[]
    for S,w in sorted(distribution.items(),key=lambda t:sorted(t[0])):
        missed={g for g,es in edges.items() if any(u not in S and v not in S for u,v in es)}
        price=sum(F(vertices[v]["price"]) for v in S)+sum(F(groups[g]["penalty"]) for g in missed)
        details.append({"weight":str(w),"selected":sorted(S),"missed_groups":sorted(missed),"cost":str(price)})
    for v,mass in x.items():
        assert sum(F(row["weight"]) for row in details if v in row["selected"])<=F(4,3)*mass
    for g,mass in z.items():
        assert sum(F(row["weight"]) for row in details if g in row["missed_groups"])<=F(4,3)*mass
    best=min(F(row["cost"]) for row in details)
    return {"distribution":details,"best_cost":str(best)}


def main():
    args=ArgumentParser(description=__doc__)
    args.add_argument("certificate",type=Path)
    args.add_argument("fixture",type=Path)
    args.add_argument("answer",type=Path)
    opts=args.parse_args()
    certificate=json.loads(opts.certificate.read_text())
    assert certificate["mode"]=="products"
    fixture=json.loads(opts.fixture.read_text())
    answer=round_original(fixture,certificate["table"])
    opts.answer.write_text(json.dumps(answer,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
