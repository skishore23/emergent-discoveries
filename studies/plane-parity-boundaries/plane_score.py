"""Replay the plane theorem on independent original rotations and disclosures."""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import sys

from parity_reference import balance, cut_margin
from plane_reference import map_data


def bitvector(mask, length):
    assert type(mask) is int and 0<=mask<1<<length
    return [(mask>>i)&1 for i in range(length)]


def verify_original(n,arcs,shore,mask,expected):
    bits=bitvector(mask,len(arcs))
    assert all(not x%2 for x in balance(n,arcs,bits))
    assert all(lo<=bit<=hi for (_,_,lo,hi),bit in zip(arcs,bits))
    assert cut_margin(n,arcs,[0]*n,shore,bits)==expected


def score_case(module,case):
    n=len(case["rotations"])
    topology=map_data(case["rotations"],case["widths"])
    arcs=topology["arcs"]
    pair_capacity=tuple(width for row in case["widths"] for width in row)
    obj=module.Instance(case["id"],tuple(tuple(row) for row in case["rotations"]),pair_capacity)
    if not case["plane"]:
        try:
            module.plane_faces(obj)
        except ValueError as error:
            assert "nonspherical" in str(error)
            return {"id":case["id"],"status":"nonspherical"}
        raise AssertionError("positive-genus rotation was accepted")
    result=module.instance_result(obj)
    face,face_count=module.plane_faces(obj)
    assert len(face)==len(arcs) and face_count==len(topology["faces"])
    assert [(entry["tail"],entry["head"],entry["lower"],entry["upper"])
            for entry in result["named_arcs"]]==arcs
    assert result["native_minimum"]==case["min_original"]
    assert result["signed_minimum"]==case["min_signed"]
    assert (result["bond_minimum"]<0)==(case["native_bond_min"]<0)
    tab={row["shore"]:row for row in case["cut_table"]}
    assert len(tab)==len(result["shores"])
    for row in result["shores"]:
        shore=row["shore_mask"]
        expected=tab[shore]
        darts=tuple(d for _,_,d in expected["boundary"])
        assert tuple(row["crossing_outgoing_darts"])==darts
        assert row["signed"]==expected["signed"] and row["correction"]==expected["correction"]
        assert row["native"]==expected["original_minimum"]
        for key in ("lifted_disclosure_mask","control_disclosure_mask"):
            verify_original(n,arcs,shore,row[key],row["native"])
    by_circuit={frozenset(row["darts"]):row["predicted"] for row in case["dual_circuits"]}
    assert len(by_circuit)==len(result["circuits"])
    for row in result["circuits"]:
        darts=row["darts"]
        assert len({i//2 for i in darts})==len(darts)
        assert len({face[i] for i in darts})==len(darts)
        for a,b in zip(darts,darts[1:]+darts[:1]):
            assert face[a^1]==face[b]
        margin=by_circuit.pop(frozenset(darts))
        assert row["margin"]==margin
        verify_original(n,arcs,row["shore_mask"],row["lifted_disclosure_mask"],margin)
    assert not by_circuit
    status="negative" if result["native_minimum"]<0 else "saturated"
    return {"id":case["id"],"status":status,"result":result}


def run(module,packet):
    assert 0<len(packet["configurations"])<=40
    rows=[score_case(module,case) for case in packet["configurations"]]
    valid=[row["result"] for row in rows if "result" in row]
    supplied={case["id"]:case for case in packet["configurations"]}
    pair=[supplied[name] for name in ("signed-three-edge-tree","signed-triangle-tie")]
    assert [case["min_signed"] for case in pair]==[-2,-2]
    assert [case["min_original"] for case in pair]==[0,-2]
    union=supplied["dual-digon-and-six-cycle"]
    hit=next(row for row in union["cut_table"] if len(row["boundary"])==8)
    assert (hit["signed"],hit["original_minimum"],hit["correction"])==(-8,-6,2)
    negative=[row for row in valid if row["native_minimum"]<0]
    case=supplied[negative[0]["name"]]
    arcs=map_data(case["rotations"],case["widths"])["arcs"]
    dart=next(i for i,(u,v,_,_) in enumerate(arcs) if u!=v)
    cert=next(row for row in negative[0]["shores"] if row["native"]<0)
    try:
        verify_original(len(case["rotations"]),arcs,cert["shore_mask"],
                        cert["lifted_disclosure_mask"]^(1<<dart),cert["native"])
    except AssertionError:
        corruption_detected=1
    else:
        raise AssertionError("a tampered original disclosure passed")
    return {"seed":packet["seed"],"configurations":len(rows),"rows":rows,
            "outcomes":dict(Counter(row["status"] for row in rows)),
            "exact_original_shores":sum(len(row["shores"]) for row in valid),
            "simple_circuit_lifts":sum(len(row["circuits"]) for row in valid),
            "original_admissible_labels":sum(row["admissible_disclosures"] for row in valid),
            "native_oriented_bonds":sum(c.get("oriented_native_bonds",0)
                                        for c in packet["configurations"]),
            "matched_signed_pair":[{"id":row["id"],"signed":row["min_signed"],
                                     "original":row["min_original"]} for row in pair],
            "joint_correction_example":hit,"tamper_rejections":corruption_detected}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--candidate",required=True,type=Path)
    cli.add_argument("--packet",required=True,type=Path)
    args=cli.parse_args()
    spec=importlib.util.spec_from_file_location("plane_dispatch",args.candidate)
    module=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=module
    spec.loader.exec_module(module)
    print(json.dumps(run(module,json.loads(args.packet.read_text())),indent=2,sort_keys=True))
