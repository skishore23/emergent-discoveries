"""Generate unseen ranked original networks after the coordinator freeze."""

import json
import sys
from itertools import combinations
from pathlib import Path
from random import Random

from graph_rank_reference import exact_native, h_from_faces, reliable_face_counts, review_chain, trees
from graph_support_audit import support_rank, weighted_oracle


SEED = 311206134


def graph_designs():
    yield "singleton-no-edges", 1, [], (0, 2), True
    yield "singleton-loop-only", 1, [(0, 0), (0, 0)], (1, 2), True
    yield "cycle-with-two-extra-failures", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], (0, 1, 3), True
    yield "bridge-between-triangles", 6, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 3)], (1, 2), True
    yield "theta-network", 6, [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 1)], (1, 2, 3), True
    yield "parallel-doubled-cycle", 3, [(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)], (1, 2, 3), True
    yield "named-loop-and-repeated-link", 3, [(0, 1), (0, 1), (1, 2), (1, 2), (1, 1)], (0, 1, 2, 3), True
    yield "dense-five", 5, [edge for edge in combinations(range(5), 2) if edge != (0, 4)], (1, 2), False
    yield "ladder", 8, [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(0,4),(1,5),(2,6),(3,7)], (1, 3), False


def packet(rng):
    for name, width, edges, budgets, direct in graph_designs():
        permutation = rng.sample(range(width), width)
        edges = [(permutation[a], permutation[b]) for a, b in edges]
        rng.shuffle(edges)
        whole = trees(width, edges)
        h = h_from_faces(reliable_face_counts(width, edges))
        for k in budgets:
            chosen = rng.sample(whole, len(whole))[:max(1, len(whole) * 3 // 4)]
            if k:
                chosen.extend(rng.choices(chosen, k=3))
            else:
                chosen = chosen[:1]
            candidates = [{"id": f"witness-{index * 19}", "tree": tree,
                           "weight": "2/3" if index % 3 else f"{rng.randrange(-12, 8)}/3"}
                          for index, tree in enumerate(chosen)]
            if name == "singleton-no-edges" and k == 2:
                candidates = []
            args = {"vertices": width, "edges": edges, "k": k, "candidates": candidates}
            cap = sum(h[:k+1])
            arithmetic, input_trees, viable_failures = support_rank(width, edges, k)
            assert arithmetic == cap
            controls = {"arithmetic_rank": arithmetic, "whole_trees": input_trees, "viable_failures": viable_failures}
            if direct:
                plan, masks, seen = exact_native(whole, len(edges), k)
                assert len(plan) == cap
                review_chain(width, edges, k, plan)
                controls.update(exhaustive_capacity=len(plan), native_masks=masks, native_search_states=seen)
            failures = [failed for size in range(min(k, len(edges)) + 1)
                        for failed in combinations(range(len(edges)), size)]
            yield {"id": f"{name}-{k}", "args": args, "capacity": cap, "h": h,
                   "expected": weighted_oracle(candidates, failures), "controls": controls}


def guards():
    yield {"vertices": 3, "edges": [(0, 1)], "k": 0}
    yield {"vertices": 2, "edges": [(0, 1)], "k": -1}
    yield {"vertices": 2, "edges": [(0, 9)], "k": 0}
    yield {"vertices": 2, "edges": [(0, 1)], "k": 1,
           "candidates": [{"id": "out-of-universe", "tree": [0, 99], "weight": 0}]}
    yield {"vertices": 2, "edges": [(0, 1)], "k": 1,
           "candidates": [{"id": "invalid-tree", "tree": [], "weight": 0}]}


def main():
    with Path(sys.argv[1]).open("x") as stream:
        json.dump({"seed": SEED, "cases": list(packet(Random(SEED))), "guards": list(guards())},
                  stream, separators=(",", ":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
