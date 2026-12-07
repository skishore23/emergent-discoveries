"""Original affine witness transport and tight retained-size certification."""

import json
from pathlib import Path
from random import Random
import sys

from affine_reference import (
    affine_spaces, evaluate_original, full_support_audit, representative_equations,
)


SEED = 31520261206


def native_record(width, name, mask, redundant=False):
    equations = representative_equations(width,mask)
    if redundant:
        equations = [[0,0],*reversed(equations)]
    return {"id":name,"equations":equations}


def case_with_expected(name, settings, records, requests, tight=False):
    width,modulus,threshold = [settings[key] for key in ("width","period","threshold")]
    for request in requests:
        request["expected"] = evaluate_original(
            width,records,request["continuation"],request["common"],request["withdraw"],
            modulus,threshold,
        )
    flat_count = sum(d==threshold for d in affine_spaces(width).values())
    return {"id":name,"settings":settings,"records":records,"requests":requests,
            "flat_count":flat_count,"exact_required_rows":len(records) if tight else None}


def make_query(continuation=(), common=(), withdrawn=()):
    return {"continuation":list(continuation),"common":list(common),"withdraw":list(withdrawn)}


def randomized(rng, case_name, width, prime, period, threshold, budget):
    space_map = affine_spaces(width)
    pool = sorted(space_map)
    selected = rng.sample(pool,min(16,len(pool)))
    full = (1 << (1 << width))-1
    selected = [0,full,*selected,*rng.choices(selected,k=6)]
    records = [native_record(width,f"{case_name}-system-{idx*13}",m,idx%3==0)
               for idx,m in enumerate(selected)]
    queries = [make_query(),make_query(common=[[1,0]]),
               make_query(common=[[0,1]]),make_query(continuation=[[0,1]])]
    for shift in range(35):
        continuation = representative_equations(width,rng.choice(pool))
        common = representative_equations(width,rng.choice(pool)) if shift%4==0 else []
        withdrawn = [r["id"] for r in rng.sample(records,rng.randrange(budget+1))]
        queries.append(make_query(continuation,common,withdrawn))
    settings = {"width":width,"prime":prime,"period":period,"threshold":threshold,"budget":budget}
    return case_with_expected(case_name,settings,records,queries)


def fully_tight(width,prime,period,threshold,budget):
    flats = [mask for mask,k in sorted(affine_spaces(width).items()) if k==threshold]
    records,queries = [],[]
    for i,flat in enumerate(flats):
        rest = []
        equations = representative_equations(width,flat)
        for copy in range(budget+1):
            name = f"flat-{i*19}-copy-{copy}"
            records.append(native_record(width,name,flat,copy%2==1))
            queries.append(make_query(equations,withdrawn=rest))
            rest.append(name)
    settings = {"width":width,"prime":prime,"period":period,"threshold":threshold,"budget":budget}
    result = case_with_expected("all-required-original-copies",settings,records,queries,tight=True)
    assert all(request["expected"]["id"]==row["id"] for request,row in zip(queries,records,strict=True))
    return result


def catalogues(rng):
    yield randomized(rng,"width-four-odd",4,3,2,1,1)
    yield randomized(rng,"ternary-period-threshold-two",4,7,3,2,2)
    yield randomized(rng,"quartic-period-threshold-three",4,5,4,3,1)
    yield randomized(rng,"fifth-period-threshold-two",5,31,5,2,3)
    yield randomized(rng,"threshold-above-width",2,31,5,3,1)
    yield fully_tight(3,3,2,1,2)
    yield fully_tight(2,7,3,2,1)
    records = [{"id":"empty","equations":[[0,1]]},
               {"id":"plane","equations":[]},{"id":"fixed-line","equations":[[1,0]]},
               {"id":"line-copy","equations":[[0,0],[1,0]]}]
    yield case_with_expected("common-restriction-creates-a-winner",
                             {"width":2,"prime":3,"period":2,"threshold":1,"budget":1},records,
                             [make_query(),make_query(common=[[1,0]]),
                              make_query(common=[[1,1]]),make_query(withdrawn=["fixed-line"]),
                              make_query(continuation=[[1,0]],common=[[1,1]])])
    yield case_with_expected("width-zero",{"width":0,"prime":3,"period":2,"threshold":1,"budget":0},
                             [{"id":"consistent-empty-system","equations":[]}],[make_query()])
    yield case_with_expected("empty-catalogue",{"width":3,"prime":5,"period":4,"threshold":2,"budget":2},
                             [],[make_query(),make_query(common=[[3,1]])])


def main():
    rng=Random(SEED)
    checks=[full_support_audit(4,4,3,5),
            full_support_audit(3,3,1,7)]
    cases=list(catalogues(rng))
    with Path(sys.argv[1]).open("x") as stream:
        json.dump({"seed":SEED,"rank_audits":checks,"cases":cases},stream,separators=(",",":"))
        stream.write("\n")


if __name__=="__main__":
    main()
