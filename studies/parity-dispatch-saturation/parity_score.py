"""Replay original arcs, all low-bit disclosures, and separating cut certificates."""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path

from dense_control import score as score_dense
from parity_reference import balance, cut_margin, explicit_join_margin


def verify_native(n, arcs, b, bits, output):
    assert len(output)==len(arcs)
    assert all(type(x) is int and lo<=x<=hi and x%2==r
               for (_,_,lo,hi),r,x in zip(arcs,bits,output))
    assert balance(n,arcs,output)==tuple(b)


def adjudicate(module,case):
    n,arcs,b, oracle = [case[k] for k in ("nodes","arcs","supply","oracle")]
    actual=module.solve(n,arcs,b)
    labels={tuple(row["disclosure"]):row["named_flow"] for row in oracle["disclosures"]}
    if not labels:
        status="empty"
    elif sum(b):
        status="total"
        assert actual["imbalance"]==sum(b) and tuple(actual["bits"]) in labels
        assert sum(b)!=0
    elif any(f is None for f in labels.values()):
        status="cut"
        mask,bits,margin= [actual[k] for k in ("cut","bits","margin")]
        assert type(mask) is int and 0<=mask<1<<n
        assert tuple(bits) in labels and labels[tuple(bits)] is None
        assert margin==cut_margin(n,arcs,b,mask,bits)<0
    else:
        status="saturated"
    assert actual["status"]==status,(case["id"],status,actual)
    scored_cuts=[]
    for row in oracle["cut_minima"]:
        mask=sum(1<<v for v in row["cut"])
        expected=row["expected_margin"]
        outcome=module.cut_minimum(n,arcs,b,mask)
        assert explicit_join_margin(n,arcs,b,mask)==expected
        if expected is None:
            assert outcome is None
        else:
            found,bits=outcome
            assert tuple(bits) in labels
            assert found==expected==cut_margin(n,arcs,b,mask,bits)
        scored_cuts.append({"mask":mask,"expected_margin":expected,"outcome":outcome})
    lifted=[]
    for bits,native in labels.items():
        answer=module.lift(n,arcs,b,list(bits))
        if native is None:
            assert answer is None
        else:
            assert answer is not None
            verify_native(n,arcs,b,bits,answer)
        lifted.append({"bits":bits,"flow":answer})
    return {"id":case["id"],"family":case["family"],"status":status,
            "result":actual,"cuts":scored_cuts,"individual":lifted}


def run(module,packet):
    rows=[adjudicate(module,case) for case in packet["configurations"]]
    assert {"empty","total","cut","saturated"} == set(row["status"] for row in rows)
    dense = score_dense(module, packet["seed"])
    return {"seed":packet["seed"], "configurations":len(rows), "rows":rows, "dense":dense,
        "outcomes":dict(Counter(row["status"] for row in rows)),
        "independent_named_assignments":sum(case["oracle"]["enumerated_original_dispatches"]
                                            for case in packet["configurations"]),
        "cut_checks":sum(len(row["cuts"]) for row in rows),
        "individual_disclosures":sum(len(row["individual"]) for row in rows),
        "original_witnesses":sum(q["flow"] is not None for row in rows for q in row["individual"]),
        "feasible_original_missing_disclosures":sum(row["status"]=="cut"
            and any(q["flow"] is not None for q in row["individual"]) for row in rows)}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--candidate",required=True,type=Path)
    cli.add_argument("--packet",required=True,type=Path)
    args=cli.parse_args()
    spec=importlib.util.spec_from_file_location("parity_dispatch",args.candidate)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    print(json.dumps(run(module,json.loads(args.packet.read_text())),sort_keys=True,indent=2))
