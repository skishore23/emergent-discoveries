"""Verify original route witnesses and complete lower-budget branch proofs."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from withdrawal_reference import NativeMenus, native_accepts, replay, vertex_catalogue


def encode(records):
    return [[row["id"],*row["labels"]] for row in records]


def decode(wire):
    return [{"id":name,"labels":list(labels)} for name,*labels in wire]


def verify_menu(records, menu, removed=()):
    assert len(menu["queries"]) == len(menu["witnesses"]) == 8
    labels = [{r["labels"][i] for r in records} for i in range(3)]
    for query in menu["queries"]:
        assert len(query) == 3
        assert all(value is None or value in pool for value,pool in zip(query,labels,strict=True))
    replay(records,[{"query":q,"witness":w} for q,w in zip(menu["queries"],menu["witnesses"],strict=True)],removed)


def verify_lower(records, proof, budget):
    assert isinstance(proof,list) and proof
    originals = {row["id"]:row for row in records}
    seen = {}
    pending = [(len(proof)-1,frozenset(),budget)]
    while pending:
        ref,removed,left = pending.pop()
        if ref in seen:
            assert seen[ref] == (removed,left)
            continue
        seen[ref] = removed,left
        node = proof[ref]
        menu = node["menu"]
        verify_menu(records,menu,removed)
        q1,q2 = menu["queries"][:2]
        active = originals.keys()-removed
        p = frozenset(name for name in active if native_accepts(originals[name],q1))
        q = frozenset(name for name in active if not native_accepts(originals[name],q1)
                      and native_accepts(originals[name],q2))
        assert p and q
        moves = [] if left==0 else [frozenset([w]) for w in menu["witnesses"][2:]] + [
            pool for pool in (p,q) if len(pool)<=left
        ]
        assert len(moves)==len(node["children"])
        for deletions,child in zip(moves,node["children"],strict=True):
            assert type(child) is int and 0 <= child < ref
            assert deletions <= active and 0 < len(deletions) <= left
            pending.append((child,removed|deletions,left-len(deletions)))
    assert len(seen)==len(proof)


def check_optimal(records, result, expected):
    assert result["status"]=="optimal" and result["optimum"]==expected
    withdrawals = result["withdraw"]
    assert len(withdrawals)==len(set(withdrawals))==expected
    assert set(withdrawals) <= {r["id"] for r in records}
    if expected:
        verify_lower(records,result["lower_proof"],expected-1)
    else:
        assert result["lower_proof"] is None


def check_graph_output(case, actual):
    n = case["vertices"]
    edges = sorted(tuple(sorted(edge)) for edge in case["edges"])
    pred = vertex_catalogue(n,edges)
    expected = {}
    for row in pred:
        name = row["id"]
        if name.startswith("e-"):
            _,e,role = name.split("-")
            a,b = edges[int(e)]
            name = f"e-{a}-{b}-{role}"
        elif name.startswith("G"):
            v,copy = name[1:].split("-")
            name = f"guard-{v}-{copy}"
        expected[name] = row["labels"]
    assert len(actual)==len(expected) and {r["id"] for r in actual}==expected.keys()
    maps = [{} for _ in range(3)]
    for row in actual:
        for axis,(a,b) in enumerate(zip(expected[row["id"]],row["labels"],strict=True)):
            assert maps[axis].setdefault(a,b)==b
    assert all(len(table)==len(set(table.values())) for table in maps)


def cover_from_original_withdrawals(withdrawals):
    cover = set()
    for name in withdrawals:
        if name.startswith("v-"):
            cover.add(int(name[2:]))
        elif name.startswith("e-"):
            cover.add(int(name.split("-")[1]))
    return cover


def call(solver, request, seconds=30, code=0):
    reply = subprocess.run([sys.executable,"-B",str(solver)],input=json.dumps(request),
                           text=True,capture_output=True,timeout=seconds)
    assert reply.returncode == code, (reply.returncode,reply.stdout,reply.stderr)
    return json.loads(reply.stdout)


def check_case(solver, case, graph):
    start = perf_counter_ns()
    if graph:
        rows = call(solver,{"mode":"graph-to-catalogue","order":case["vertices"],"edges":case["edges"]})["records"]
        records = decode(rows)
        check_graph_output(case,records)
        expected = len(case["vertex_cover"])
        native = case["native_minimum"] is not None
    else:
        records = case["records"]
        rows = encode(records)
        expected = case["native"]["optimum"]
        native = True
    optimum = call(solver,{"mode":"optimize","records":rows,"max_budget":expected+1})
    computed = perf_counter_ns()
    check_optimal(records,optimum,expected)
    invariant = call(solver,{"mode":"find-eight","records":rows,"withdraw":optimum["withdraw"]})
    assert invariant["menu"] is None
    if native:
        assert NativeMenus(records).find(withdrawn=optimum["withdraw"]) is None
    if graph:
        recovered = cover_from_original_withdrawals(optimum["withdraw"])
        assert len(recovered)==expected and all(a in recovered or b in recovered for a,b in case["edges"])
        forward = [f"v-{i}" for i in case["vertex_cover"]]
        graph_input = {"order":case["vertices"],"edges":case["edges"]}
        lifted = call(solver,{"mode":"graph-lift",**graph_input,"cover":case["vertex_cover"]})
        assert set(lifted["withdraw"]) == set(forward)
        projected = call(solver,{"mode":"graph-project",**graph_input,"withdraw":optimum["withdraw"]})
        assert set(projected["cover"]) == recovered
        assert call(solver,{"mode":"find-eight","records":rows,"withdraw":forward})["menu"] is None
    if expected:
        exposed = call(solver,{"mode":"find-eight","records":rows})["menu"]
        assert exposed is not None
        verify_menu(records,exposed)
        negative = call(solver,{"mode":"optimize","records":rows,"max_budget":expected-1})
        assert negative["status"] == "over_budget" and negative["budget"] == expected-1
        verify_lower(records,negative["lower_proof"],expected-1)

    response = {"mode":"verify","records":rows,"max_budget":expected+1,"answer":optimum}
    assert call(solver,response)=={"verified":True}
    damaged = deepcopy(optimum)
    damaged["withdraw"].append("unknown-record")
    assert call(solver,{**response,"answer":damaged},seconds=8,code=1)["status"]=="invalid"
    lower_count = 0
    if expected:
        lower_count = len(optimum["lower_proof"])
        damaged = deepcopy(optimum)
        damaged["lower_proof"][-1]["menu"]["witnesses"][0]="unknown-original-witness"
        assert call(solver,{**response,"answer":damaged},seconds=8,code=1)["status"]=="invalid"
        if expected>=2:
            damaged = deepcopy(optimum)
            damaged["lower_proof"][-1]["children"].pop()
            assert call(solver,{**response,"answer":damaged},seconds=8,code=1)["status"]=="invalid"

    return {"id":case["id"],"graph":graph,"actual_records":len(records),"optimum":optimum,
            "lower_branch_nodes":lower_count,"independent_native_control":native,
            "mutations_rejected":1+int(expected>0)+int(expected>=2),
            "construct_elapsed_ns":computed-start,"checking_elapsed_ns":perf_counter_ns()-computed}


def invalid_inputs():
    yield 1, {"mode":"find-eight","records":[["a",0,0,0],["b",0,0,1]]}
    yield 1, {"mode":"find-eight","records":[["duplicate",0,0,0],["duplicate",1,1,1]]}
    yield 1, {"mode":"find-eight","records":[["a",0,-1,0]]}
    yield 1, {"mode":"find-eight","records":[],"withdraw":["ghost"]}
    yield 1, {"mode":"graph-to-catalogue","order":1,"edges":[[0,0]]}
    yield 1, {"mode":"graph-to-catalogue","order":2,"edges":[[0,1],[1,0]]}
    yield 2, {"mode":"find-eight","records":[[]]*5001}


def main():
    solver,packet,output = map(Path,sys.argv[1:])
    test = json.loads(packet.read_bytes())
    results = {"packet_sha256":sha256(packet.read_bytes()).hexdigest(),
               "solver_sha256":sha256(solver.read_bytes()).hexdigest(),"cases":[],"guards":[]}
    for group in ("catalogues","graphs"):
        for case in test[group]:
            results["cases"].append(check_case(solver,case,group=="graphs"))
    for code,request in invalid_inputs():
        result = call(solver,request,seconds=8,code=code)
        assert result["status"] == ("invalid" if code==1 else "limit")
        results["guards"].append(result)
    with output.open("x") as stream:
        json.dump(results,stream,separators=(",", ":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
