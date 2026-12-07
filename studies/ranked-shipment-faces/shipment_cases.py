"""Unseen original shipment policies for the frozen theorem."""

from fractions import Fraction
import json
from pathlib import Path
from random import Random
import sys

from shipment_reference import (
    direct_winners, exact_exposure, extreme_plans, flow_winner,
    optimum_capacity, scenarios, structural_oracle, whole_shipments,
)


SEED = 31320261207


def registered_shapes():
    yield "fixed-clause-duplicates", [0,2], [0,2], [[0,0,0],[0,0,4],[1,1,2]], (0,3), True
    yield "no-lanes-zero", [0], [0], [], (0,2), True
    yield "fixed-full-plus-unreachable-upper", [3], [3], [[0,0,5],[0,0,0]], (2,), True
    yield "parallel-segment", [2], [2], [[0,0,2],[0,0,7]], (0,1,3), True
    yield "parallel-pentagon", [4], [4], [[0,0,2],[0,0,3],[0,0,7]], (1,2), True
    yield "asymmetric-dimension-three", [3,5], [2,2,2,2], [[a,b,2] for a in range(2) for b in range(4)], (1,2,3), True
    yield "generic-three-party-sparse", [4,4,4], [1,1,10], [
        [a,b,min(4,[1,1,10][b])+1] for a in range(3) for b in range(3) if (a,b)!=(2,1)
    ], (1,2), True
    yield "mixed-customer-and-independent-lane-bounds", [2,4], [2,4], [
        [0,0,2],[0,0,3],[1,1,2],[1,1,3],[1,1,7]
    ], (1,2), True
    yield "native-triangle-nonfacet", [2], [2], [[0,0,2]]*3, (1,), False
    yield "octahedron-nonsimple", [4,4], [2,2,2,2], [[a,b,2] for a in range(2) for b in range(4)], (1,), False
    yield "unroutable-margins", [1,1], [1,1], [[0,0,1],[1,0,1]], (1,), False


def weighted_policy(rng, vertices):
    shuffled = rng.sample(vertices,len(vertices))
    chosen = shuffled[:max(1, len(shuffled)*3//4)]
    if chosen:
        chosen.extend(rng.choices(chosen,k=3))
    values = [Fraction(-2,7),Fraction(1,11),Fraction(-2,7),
              Fraction(-17,10000000000000000000000000007)]
    return [{"id":f"row-{index*7}","plan":v,"weight":str(rng.choice(values))}
            for index,v in enumerate(chosen)]


def packet(rng):
    for name,supply,demand,lanes,budgets,admitted in registered_shapes():
        perm_a = rng.sample(range(len(supply)),len(supply))
        perm_b = rng.sample(range(len(demand)),len(demand))
        relabelled = [[perm_a[a],perm_b[b],c] for a,b,c in lanes]
        rng.shuffle(relabelled)
        original = {"supply":[supply[perm_a.index(i)] for i in range(len(supply))],
                    "demand":[demand[perm_b.index(i)] for i in range(len(demand))],
                    "lanes":relabelled}
        whole = whole_shipments(original)
        vertices = extreme_plans(original,whole)
        structure = structural_oracle(original,vertices)
        assert structure["admitted"] == admitted, (name,structure)
        if not admitted:
            yield {"id":name,"task":{**original,"k":budgets[0]},"structure":structure,
                   "native_plan_count":len(whole)}
            continue
        for budget in budgets:
            task = {**original,"k":budget}
            prices = [Fraction(0) for _ in lanes] if budget % 2 == 0 else [
                Fraction(rng.randrange(-14,9),rng.choice([7,11,13,100000000003])) for _ in lanes
            ]
            native_queries = scenarios(task,budget)
            native_winners = direct_winners(task,whole,native_queries,prices)
            exact_control = [flow_winner(task,scenario,prices) for scenario in native_queries]
            assert native_winners == exact_control, name
            native_count = len({x for x in native_winners if x is not None})
            capacity = optimum_capacity(task,vertices,native_queries)
            assert capacity["capacity"] == native_count == sum(structure["h"][:budget+1])
            exposure = exact_exposure(task,whole,vertices,prices,structure["dimension"])
            assert sum(x["minimum"] <= budget for x in exposure) == native_count
            policy = weighted_policy(rng,vertices)
            order = sorted(range(len(policy)),key=lambda idx:(Fraction(policy[idx]["weight"]),idx))
            ranked_winners = [next((policy[idx]["id"] for idx in order if all(
                policy[idx]["plan"][i] == relabelled[i][2]*side for i,side in query)),None)
                for query in native_queries]
            yield {"id":f"{name}-{budget}","task":task,"prices":list(map(str,prices)),
                   "structure":structure,"native_plan_count":len(whole),"vertices":vertices,
                   "queries":native_queries,"winners":native_winners,"capacity":capacity,
                   "exposure":exposure,"policy":policy,"ranked_winners":ranked_winners}


def main():
    cases = list(packet(Random(SEED)))
    with Path(sys.argv[1]).open("x") as output:
        json.dump({"seed":SEED,"cases":cases},output,separators=(",", ":"))
        output.write("\n")


if __name__ == "__main__":
    main()
