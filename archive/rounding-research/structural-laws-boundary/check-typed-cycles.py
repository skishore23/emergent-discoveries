"""Independently check typed shared-core cycles and Cartesian gluing."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import runpy
from importlib import import_module

native_realization = import_module("check-counterexample").native_realization
base=Path(__file__).resolve().parents[1]
ordinary=runpy.run_path(str(base/"methods42"/"ordinary-width-control.py"))
valid=ordinary["covers_original_requests"]


def evaluate(pivots):
    owners=["L","H","R",*pivots]
    arcs={("s","L"),("a","H"),("H","b"),("R","t")}
    rows=[]
    for p in pivots:
        arcs.update({("L",p),(p,"R"),("H",p),(p,"H")})
        rows.extend([{"L",p,"R"},{"L",p,"H"},{"H",p,"R"}])
    n,lift=native_realization(arcs,owners)
    verified=0
    for k in range(len(owners)+1):
        for deleted in combinations(owners,k):
            covers=all(set(deleted)&row for row in rows)
            assert valid(arcs,set(deleted))==covers==lift(deleted)
            verified+=1
    weight={v:Fraction(1) for v in owners}
    opt,witness,_=ordinary["exact_repair"](arcs,weight)
    assert lift(witness,verify_phases=True)
    if len(pivots)>1:
        assert opt==2
        # Each hinge/endpoint touches four rows. A pivot touches only three.
        dual=Fraction(1,4)
        assert all(sum(dual for row in rows if v in row)<=1 for v in owners)
        assert all(not lift(set(owners)-row) for row in rows)
        assert all(sum(Fraction(1,2) for v in row if v in {"L","H","R"})>=1 for row in rows)
        assert dual*len(rows)==Fraction(3,2)
    print(len(pivots),"active pivots;",n,"physical tokens;",verified,"original decisions; exact integer",opt)


if __name__=="__main__":
    evaluate(("P0",))
    evaluate(("P0","P1"))
