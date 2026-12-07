"""Register graph transfers and arbitrary pair-linear catalogue tests."""

import json
from itertools import combinations
from pathlib import Path
from random import Random
import sys

from withdrawal_reference import (
    NativeMenus, exact_vertex_cover, native_optimum, vertex_catalogue,
)


SEED = 31420261206


def core(offset=0):
    return [tuple(offset+x for x in point) for point in
            [(0,1,2),(0,2,1),(1,0,3),(2,0,1),(1,2,0),(2,1,0)]]


def catalogue_shapes(rng):
    yield "empty", []
    yield "bare-core", core()
    yield "first-prefix-only", core()+[(7,7,7),(8,8,8),(9,9,9)]
    yield "second-prefix-only", core()+[(0,3,4),(0,4,5),(0,5,6),(0,6,7)]
    yield "unequal-ingress", [(c,a,b) for a,b,c in core()+[(0,3,4),(3,4,5),(4,5,6)]]
    yield "unequal-egress", [(a,c,b) for a,b,c in core()+[(0,3,4),(3,4,5),(4,5,6)]]
    yield "two-disjoint-obstructions", core()+core(20)+[(0,3,4),(20,23,24),(60,60,60),(61,61,61)]
    shape = [(a,b,(a+b)%5) for a in range(5) for b in range(5)]
    yield "masked-cyclic",rng.sample(shape,13)
    for index in range(3):
        records = []
        all_cells = [(a,b,c) for a in range(4) for b in range(4) for c in range(5)]
        rng.shuffle(all_cells)
        for point in all_cells:
            if all(sum(a==b for a,b in zip(point,existing,strict=True)) < 2 for existing in records):
                records.append(point)
                if len(records)==13:
                    break
        yield f"pair-linear-random-{index}",records


def relabel(triples, rng):
    coords = [sorted({row[i] for row in triples}) for i in range(3)]
    mappings = []
    for axis,labels in enumerate(coords):
        encoded = [value*107+idx*17+axis
                   for idx,value in enumerate(rng.sample(labels,len(labels)))]
        mappings.append(dict(zip(labels,encoded,strict=True)))
    records = [{"id":f"route-{i*13+5}","labels":[mappings[j][code] for j,code in enumerate(triple)]}
               for i,triple in enumerate(triples)]
    rng.shuffle(records)
    return records


def graph_shapes(rng):
    yield "empty-graph", 0, [], True
    yield "isolated-vertices", 3, [], True
    yield "single-edge", 2, [(0,1)], True
    yield "path-three-edges", 4, [(0,1),(1,2),(2,3)], True
    yield "four-cycle", 4, [(0,1),(1,2),(2,3),(3,0)], True
    yield "disjoint-edge-pair", 4, [(0,1),(2,3)], True
    yield "five-cycle", 5, [(0,1),(1,2),(2,3),(3,4),(4,0)], False
    yield "clique-four", 4, list(combinations(range(4),2)), False
    yield "star-five-leaves", 6, [(0,i) for i in range(1,6)], False
    yield "wrapped-two-triangles",5,[(0,1),(1,2),(2,0),(2,3),(3,4),(4,2)],False
    chosen = rng.sample(list(combinations(range(6),2)),8)
    yield "unseen-labelled-six",6,chosen,False


def main():
    rng = Random(SEED)
    catalogues = []
    for name,triples in catalogue_shapes(rng):
        records = relabel(triples,rng)
        oracle = NativeMenus(records)
        optimum = native_optimum(oracle,min(4,len(records)))
        assert optimum is not None
        catalogues.append({"id":name,"records":records,"native":optimum,
                           "start_has_eight":oracle.find() is not None})
    graphs = []
    for name,n,edges,full_native in graph_shapes(rng):
        permutation = rng.sample(range(n),n)
        shuffled = [[permutation[a],permutation[b]] for a,b in edges]
        rng.shuffle(shuffled)
        optimum = exact_vertex_cover(n,shuffled)
        native = None
        if full_native:
            catalogue = vertex_catalogue(n,shuffled)
            native = native_optimum(NativeMenus(catalogue),len(optimum))
            assert native["optimum"]==len(optimum)
        graphs.append({"id":name,"vertices":n,"edges":shuffled,"vertex_cover":optimum,
                       "native_minimum":native})
    with Path(sys.argv[1]).open("x") as stream:
        json.dump({"seed":SEED,"catalogues":catalogues,"graphs":graphs},stream,separators=(",",":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
