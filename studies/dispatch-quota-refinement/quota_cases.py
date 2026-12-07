"""Generate original dispatch certification cases only after sealed freeze."""

from fractions import Fraction
from itertools import chain
import json
from pathlib import Path
from random import Random
import sys

from quota_reference import direct_integer, direct_relaxation, exact_z3, native_rows, smith_profile

import z3


SEED = 31220261206


def graph_case(name, vertices, arcs, flows, *, lower=None, upper=None, quota=None, cost=None):
    rows = native_rows(vertices, arcs)
    totals = [sum(c*x for c,x in zip(row,flows,strict=True)) for row in rows]
    count = len(arcs)
    return name, {"vertices": vertices, "arcs": arcs, "instance": {
        "lower": [0]*count if lower is None else lower,
        "upper": [1]*count if upper is None else upper,
        "balance": totals[:-2],
        "quota": totals[-2:] if quota is None else quota,
        "cost": ["0"]*count if cost is None else cost,
    }}


def families():
    yield graph_case("three-loops-bounds", 1, [(0,0,0,1),(0,0,1,0),(0,0,1,1)],
                     [1,1,0], lower=[1,0,0], upper=[2,2,0], cost=["-3/7","1/11","2/5"])
    yield graph_case("empty" ,1, [], [])
    yield graph_case("isolated-net-flow", 3, [(0,1,0,1)], [2], upper=[1])
    yield graph_case("tree-reverse-orientation", 4, [(0,1,1,1),(2,1,1,0),(2,3,0,1)],
                     [3,2,1], lower=[2,0,1], upper=[4,3,1], cost=["1/3","-10","2/9"])
    arcs = [(0,1,1,1),(0,1,0,0),(0,1,1,0),(1,2,1,0),(1,2,0,1)]
    yield graph_case("articulation-safe-quotas-native-cost-gap", 3, arcs, [0,0,1,0,1],
                     cost=["0","0","7/9","0","0"])
    yield graph_case("articulation-safe-quotas-rational-only", 3,[arcs[i] for i in (0,1,3,4)],
                     [1,0,0,1], quota=[1,1])
    arcs = [(0,2,0,0),(2,1,0,0),(0,3,1,0),(3,1,0,0),
            (0,4,0,1),(4,1,0,0),(0,5,1,1),(5,1,0,0)]
    yield graph_case("four-overlapping-paths", 6, arcs, [0,0,1,1,1,1,0,0],
                     cost=["0","2/5","-3/5","4/5","-6/5","7/5","-9/5","5/11"])
    yield graph_case("four-overlapping-paths-rational-infeasible", 6, arcs, [1,1,0,0,0,0,0,0],
                     quota=[2,0])
    arcs = [(0,1,1,1),(1,2,1,0),(2,0,1,0)]
    yield graph_case("dependent-quota-repairs-index", 3, arcs, [1,1,1], upper=[2,2,2],
                     cost=["-23/17","0","1/19"])
    arcs = [(0,1,1,1),(1,0,1,1),(2,3,1,1),(3,4,1,1),(4,2,1,1)]
    yield graph_case("period-lcm-six", 5, arcs, [1,1,0,0,0], quota=[1,1],
                     cost=["5/11","1/7","1/3","0","5/19"])
    yield graph_case("period-lcm-six-integer-and-fractional-costs",5,arcs,[1,1,0,0,0],
                     upper=[2]*5,cost=["9/7","13/23","-23/37","-11/47","-19/41"])
    arcs = [(0,1,0,0),(0,1,1,1),(2,3,1,0),(2,3,0,1),(4,5,1,0),(4,5,0,0)]
    yield graph_case("disjoint-primitive-cycles", 6, arcs, [1,0,0,1,0,1],
                     quota=[1,1],cost=["0","0","0","0","-2/9","0"])
    arcs = [(0,1,1,0),(1,0,1,1),(1,2,0,1),(2,1,0,1),(1,1,1,0)]
    yield graph_case("overlapping-counter-periods", 3, arcs, [0,0,1,1,1],
                     upper=[1,1,2,2,1],cost=["-19/17","-17/13","9/19","-2/7","0"])
    arcs = [(0,1,1,0),(0,1,0,1),(1,2,1,1),(2,0,0,0),(2,1,0,0),(0,0,0,1)]
    yield graph_case("antiparallel-arcs-with-loop", 3, arcs,[1,0,1,1,0,0],
                     cost=["1/100000000000000000000000000000003","-1/5","29/7","0","1/5","2/13"])
    yield graph_case("zero-degree-pure-box", 1, [(0,0,0,0),(0,0,0,0)],[2,0],
                     lower=[1,0],upper=[2,2],cost=["1/9","-2/31"])
    yield graph_case("redundant-counters", 2, [(0,1,1,1),(0,1,0,0),(1,0,1,1)],
                     [1,0,1], upper=[2,2,2], cost=["-3/11","1/9","7/13"])


def relabel(task, random):
    vertices = task["vertices"]
    permutation = random.sample(range(vertices), vertices)
    arcs = task["arcs"]
    order = random.sample(range(len(arcs)), len(arcs))
    moved_arcs = [[permutation[arcs[i][0]], permutation[arcs[i][1]], *arcs[i][2:]]
                   for i in order]
    previous = task["instance"]
    moved_instance = {field:[previous[field][i] for i in order] for field in ("lower","upper","cost")}
    moved_instance["quota"] = previous["quota"]
    moved_instance["balance"] = [previous["balance"][permutation.index(i)] for i in range(vertices)]
    return {"vertices":vertices,"arcs":moved_arcs,"instance":moved_instance}


def guards():
    yield {"vertices": -1,"arcs":[]}
    yield {"vertices": 2,"arcs":[[0,2,0,1]]}
    yield {"vertices": 1,"arcs":[[0,0,1,5]]}
    yield {"vertices": 1,"arcs":[[0,0,1]]}
    _, template = graph_case("guard",1,[(0,0,0,0)],[0])
    for change in ({"lower":[2]}, {"balance":[]}, {"quota":[0,0,0]},
                   {"cost":["1/0"]}, {"upper":[1,2]}):
        yield {**template,"instance":{**template["instance"],**change}}


def main():
    rng = Random(SEED)
    results = []
    for original_name, registered in families():
        task = relabel(registered, rng)
        structure = smith_profile(task["vertices"],task["arcs"])
        integer = direct_integer(task)
        relaxation = direct_relaxation(task)
        assert integer["objective"] == exact_z3(task,z3.Int)["objective"]
        assert relaxation["objective"] == exact_z3(task,z3.Real)["objective"]
        assert structure["joint"]["D"] % relaxation["vertex_denominator"] == 0
        results.append({"id":original_name,"task":task,"structure":structure,
                        "integer":integer,"relaxation":relaxation})
    with Path(sys.argv[1]).open("x") as output:
        json.dump({"seed":SEED,"cases":results,"guards":list(guards())},output,separators=(",", ":"))
        output.write("\n")


if __name__ == "__main__":
    main()
