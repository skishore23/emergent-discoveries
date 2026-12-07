"""Enumerate native twelve-station placements from the visible transfer example."""

from itertools import combinations, product
from fractions import Fraction
import json

from shipment_reference import direct_winners, flow_winner, scenarios, whole_shipments


def cycles(permutation):
    remaining = set(range(len(permutation)))
    result = []
    while remaining:
        vertex = min(remaining)
        start = vertex
        cycle = []
        while vertex in remaining:
            remaining.remove(vertex)
            cycle.append(vertex)
            vertex = permutation[vertex]
        assert vertex == start
        result.append(cycle)
    return result


def main():
    original = [1,2,3,4,5,0,7,8,9,10,11,6]
    valid = {}
    searched = 0
    for (p,q),(r,s) in product(combinations(range(1,6),2),combinations(range(7,12),2)):
        searched += 1
        placement = (0,p,q,6,s,r)
        modified = original.copy()
        for a,b in ((0,3),(1,4),(2,5)):
            modified[placement[a]],modified[placement[b]] = (
                modified[placement[b]],modified[placement[a]]
            )
        edited = cycles(modified)
        if sorted(map(len,edited)) == [4,4,4]:
            gaps = (p,q-p,6-q,r-6,12-s,s-r)
            residual = tuple(x-1 for x in gaps)
            valid[residual] = {"placement":placement,"swaps":[[placement[a],placement[b]]
                               for a,b in ((0,3),(1,4),(2,5))],"edited":edited}
    instance = {
      "supply":[3,3],"demand":[2,2,2],
      "lanes":[[0,0,2],[0,1,2],[0,2,2],[1,2,2],[1,0,2],[1,1,2]]
    }
    assert set(valid) == set(whole_shipments(instance)) and len(valid) == 7
    price = list(map(Fraction,[1,2,4,0,0,0]))
    queries = scenarios(instance,1)
    winners = direct_winners(instance,list(valid),queries,price)
    assert winners == [flow_winner(instance,clause,price) for clause in queries]
    distinct = {v for v in winners if v is not None}
    assert len(distinct) == 5 and searched == 100
    print(json.dumps({"searched_named_placements":searched,"qualifying_placements":len(valid),
                     "queries":len(queries),"distinct_optimal_placements":len(distinct),
                     "certificates":[{"residual":v,**valid[v]} for v in sorted(distinct)]},indent=2))


if __name__ == "__main__":
    main()
