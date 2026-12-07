"""Independent checks of original integer witnesses and their lower certificates."""
import argparse
from collections import Counter, defaultdict
import importlib.util
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path

from symbol_reference import verify_native


def check_character(records, source, destination, obstruction):
    """Verify the symbol weights are an original row–column coboundary."""
    symbols=sorted({s for *_,s in records})
    weights=dict(zip(symbols,obstruction["weights"],strict=True))
    modulus=obstruction["modulus"]
    assert type(modulus) is int and modulus>=0
    delta=weights[destination]-weights[source]
    assert delta!=0
    edges=defaultdict(list)
    for _,r,c,symbol in records:
        edges[(0,r)].append(((1,c),weights[symbol]))
        edges[(1,c)].append(((0,r),-weights[symbol]))
    potentials={}
    for root in edges:
        if root in potentials:
            continue
        potentials[root]=0
        pending=[root]
        for current in pending:
            for neighbor,weight in edges[current]:
                induced=potentials[current]+weight
                if modulus:
                    induced%=modulus
                if neighbor not in potentials:
                    potentials[neighbor]=induced
                    pending.append(neighbor)
                assert potentials[neighbor]==induced
    return None if modulus==0 else modulus//gcd(modulus,delta)


def check_exchange(records,source,destination,reported,exact):
    order=reported["order"]
    assert order==exact
    requirements=[check_character(records,source,destination,c) for c in reported["obstruction"]]
    if order is None:
        assert None in requirements
        assert "plus" not in reported and "minus" not in reported
        return
    assert type(order) is int and order>=1 and None not in requirements
    assert lcm(1,*requirements)==order
    ids={r[0] for r in records}
    assert all(set(reported[key])<=ids for key in ("plus","minus"))
    left,right=([reported[key].get(r[0],0) for r in records] for key in ("plus","minus"))
    verify_native([r[1:] for r in records],left,right,source,destination,order)


def menu_replay(records,reported):
    assert len({name for _,name in reported})==len(reported)
    lookup={r[0]:r[1:] for r in records}
    for index,(query,witness) in enumerate(reported):
        assert all(x!=y for x,y in zip(query,lookup[witness]))
        for _,later in reported[index+1:]:
            assert any(x==y for x,y in zip(query,lookup[later]))



def native_unit_classes(records):
    # Derive defect pairs by all original row/column pivots, then close under
    # two-record slices against one fixed normalized identity row.
    lookup={(r,c):s for _,r,c,s in records}
    rows=sorted({r for _,r,_,_ in records})
    cols=sorted({c for _,_,c,_ in records})
    symbols=sorted({s for *_,s in records})
    equivalence={s:s for s in symbols}

    def unite(a,b):
        left,right=equivalence[a],equivalence[b]
        if left==right:
            return False
        for s in symbols:
            if equivalence[s]==right:
                equivalence[s]=left
        return True

    for pivot_row in rows:
        for pivot_col in cols:
            where_row={lookup[r,pivot_col]:r for r in rows}
            where_col={lookup[pivot_row,c]:c for c in cols}
            for a,b in combinations(symbols,2):
                unite(lookup[where_row[a],where_col[b]],lookup[where_row[b],where_col[a]])
    fixed_row={lookup[r,cols[0]]:r for r in rows}
    fixed_col={lookup[rows[0],c]:c for c in cols}
    change=True
    while change:
        change=False
        for a,b in combinations(symbols,2):
            if equivalence[a]==equivalence[b]:
                for r in fixed_row.values():
                    change |= unite(lookup[r,fixed_col[a]],lookup[r,fixed_col[b]])
    return equivalence

def score_case(module,case):
    rows=[[f"record-{i:03}",*r] for i,r in enumerate(case["records"])]
    solver=module.Exchange(rows)
    decisions=[]
    for target in case["queries"]:
        source,destination=target["source"],target["destination"]
        independent=target["integer"]
        order=independent["least_positive"] if independent else None
        result=solver.solve(source,destination)
        check_exchange(rows,source,destination,result,order)
        assert (order is not None)==(target["rational"] is not None)
        decisions.append({"source":source,"destination":destination,"order":order,
                          "rational_unit":target["rational"] is not None,"candidate":result})
    replay={"id":case["id"],"family":case["family"],"records":rows,"orders":decisions}
    if case["scope"]=="complete":
        defect=module.pivot_defect(rows)
        expected_capacity=7 if case["ordinary_abelian"] else 8
        assert (defect is None)==case["ordinary_abelian"]
        replay["complete_capacity"]=expected_capacity
        if defect is not None:
            assert len(defect["menu"])==8
            menu_replay(rows,defect["menu"])
            source,destination=defect["pair"]
            check_exchange(rows,source,destination,defect["exchange"],1)
            replay["native_menu_and_exchange"]=defect
        n=len({r[1] for r in rows})
        assert n>=6 and all(entry["order"] is not None and n%entry["order"]==0
                            for entry in decisions)
        classes=native_unit_classes(rows)
        closure=[]
        for source,destination in combinations(sorted(classes),2):
            result=solver.solve(source,destination)
            check_exchange(rows,source,destination,result,result["order"])
            assert (result["order"]==1)==(classes[source]==classes[destination])
            closure.append({"source":source,"destination":destination,"order":result["order"]})
        replay["complete_unit_closure"] = closure
    elif "native_menu" in case:
        menu,_=module.ordinary_menu(rows)
        assert len(menu)==len(case["native_menu"])
        menu_replay(rows,menu)
        replay["sparse_menu"]=menu
    return replay


def run(module,packet):
    assert len(packet["configurations"])<=20
    rows=[score_case(module,case) for case in packet["configurations"]]
    queries=[entry for row in rows for entry in row["orders"]]
    failure=next((row,entry) for row in rows for entry in row["orders"] if entry["order"]==2)
    parent,certificate=failure
    answer=certificate["candidate"]
    try:
        check_exchange(parent["records"],certificate["source"],certificate["destination"],
                       answer|{"obstruction":[]},2)
    except AssertionError:
        rejects=1
    else:
        raise AssertionError("removed minimality certificate was accepted")
    return {"seed":packet["seed"],"configurations":len(rows),"rows":rows,
            "queries":len(queries),"order_histogram":dict(Counter(str(q["order"]) for q in queries)),
            "original_finite_witnesses":sum(q["order"] is not None for q in queries),
            "original_infinite_obstructions":sum(q["order"] is None for q in queries),
            "sparse_menus_checked":sum("sparse_menu" in row for row in rows),
            "complete_classification_checks":sum("complete_capacity" in row for row in rows),
            "complete_eight_witnesses":sum("native_menu_and_exchange" in row for row in rows),
            "all_pair_unit_closure_checks":sum(len(row.get("complete_unit_closure",[])) for row in rows),
            "tamper_rejections":rejects}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--candidate",required=True,type=Path)
    cli.add_argument("--packet",required=True,type=Path)
    args=cli.parse_args()
    spec=importlib.util.spec_from_file_location("exchange",args.candidate)
    candidate=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(candidate)
    print(json.dumps(run(candidate,json.loads(args.packet.read_text())),indent=2,sort_keys=True))
