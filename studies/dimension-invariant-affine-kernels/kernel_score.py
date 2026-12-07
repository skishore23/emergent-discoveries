"""Original affine oracle, exact coefficient optimization and mutation replay."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import resource
import subprocess
import sys
from time import perf_counter_ns

from affine_reference import affine_model, affine_spaces, modular_rank
from kernel_cases import normalized_period, predicate
from kernel_reference import degree, extension_transform, literal_rank_from_coeffs


def verify_kernel(case, answer, asymptotic):
    p=case["prime"]
    extension=len(case.get("modulus",[0,1]))-1
    if asymptotic:
        basis, reason=normalized_period(case["prefix"],case["period"],p,case["order"])
        if reason:
            assert not answer["singly_exponential"]
            return
        assert answer["singly_exponential"] and answer["period_checked"]==len(basis)
        score=degree
        expected=case["asymptotic_degree"]
        assert answer["exponential_base"]==(2**(expected+1) if expected>=0 else None)
    else:
        basis=[predicate(case["prefix"],case["period"],i) for i in range(case["width"]+1)]
        score=lambda values:literal_rank_from_coeffs(case["width"],values)
        expected=case["finite_rank_oracle"]["objective"]
    amplitudes=answer["amplitudes"]
    assert all(type(x) is int and 0 <= x < p**extension for x in amplitudes)
    assert [int(bool(x)) for x in amplitudes]==basis
    coefficients=extension_transform(amplitudes,p,extension)
    assert coefficients==answer["coefficients"]
    assert score(coefficients)==answer["objective"]==expected
    assert score(extension_transform(basis,p,extension))==answer["indicator_objective"]


def verify_catalogue(case, answer):
    verify_kernel(case,answer["kernel"],False)
    kept={}
    original=case["records"]
    original_order={row["id"]:i for i,row in enumerate(original)}
    width,p=case["width"],case["prime"]
    assert len(answer["layers"])==min(case["budget"]+1,len(original))
    for i,layer in enumerate(answer["layers"]):
        assert layer==sorted(set(layer),key=original_order.__getitem__)
        for name in layer:
            assert name not in kept
            kept[name]=i
    dimensions=affine_spaces(width)
    active=[f for f,d in dimensions.items() if d>=0 and answer["kernel"]["coefficients"][d]]
    assert len(active)==answer["feature_count"]==answer["kernel"]["objective"]
    prior=[[] for _ in answer["layers"]]
    for row in original:
        name=row["id"]
        points=affine_model(width,row["equations"])
        incidence=[int(points & flat==flat) for flat in active]
        if name in kept:
            layer=prior[kept[name]]
            layer.append(incidence)
            assert modular_rank(layer,p)==len(layer)
        else:
            assert all(modular_rank([*layer,incidence],p)==len(layer) for layer in prior)
    for query,result in zip(case["queries"],answer["answers"],strict=True):
        expected=query["expected"]
        if expected is None:
            assert result is None
            continue
        assert result["id"]==expected["id"] and result["id"] in kept
        point,basis=result["point"],result["basis"]
        assert type(point) is int and 0<=point < 1<<width
        points={point}
        for vector in basis:
            assert type(vector) is int and 0<vector < 1<<width
            added={x^vector for x in points}
            assert not points.intersection(added)
            points.update(added)
        assert sum(1<<x for x in points)==expected["mask"]


def filtered_native_control(case):
    width = case["width"]
    least_dim = next((d for d in range(width+1)
                      if predicate(case["prefix"],case["period"],d)),width+1)
    retained = []
    counts = {}
    for record in case["records"]:
        points = affine_model(width,record["equations"])
        dim = points.bit_count().bit_length()-1
        if dim >= least_dim and counts.get(points,0) <= case["budget"]:
            retained.append((record["id"],points))
            counts[points] = counts.get(points,0)+1
    visits = 0
    for query in case["queries"]:
        removed = set(query["withdraw"])
        context = affine_model(width,query["common"]+query["continuation"])
        winner = None
        for name,points in retained:
            if name in removed:
                continue
            visits += 1
            shared = points & context
            if shared and predicate(case["prefix"],case["period"],shared.bit_count().bit_length()-1):
                winner = {"id":name,"mask":shared}
                break
        assert winner==query["expected"]
    return {"retained":len(retained),"visits":visits}


def call(solver, payload, seconds=30, code=0):
    completed=subprocess.run([sys.executable,"-B",str(solver)],input=json.dumps(payload),
                            text=True,capture_output=True,timeout=seconds)
    assert completed.returncode==code, (completed.stdout,completed.stderr)
    observed = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    observed_bytes = observed if sys.platform=="darwin" else observed*1024
    assert 0 < observed_bytes <= 256*1024**2
    return json.loads(completed.stdout)


def check_case(solver,case):
    args={"prime":case["prime"],"predicate":{"prefix":case["prefix"],"word":case["period"]}}
    if "modulus" in case:
        args["modulus"]=case["modulus"]
    start=perf_counter_ns()
    classification=call(solver,{**args,"operation":"classify"})
    finite=call(solver,{**args,"operation":"rank","width":case["width"]})
    queries=[{k:v for k,v in query.items() if k!="expected"} for query in case["queries"]]
    result=call(solver,{**args,"operation":"catalogue","width":case["width"],
                       "records":case["records"],"queries":queries,"withdrawal_budget":case["budget"]})
    solved=perf_counter_ns()
    verify_kernel(case,classification,True)
    verify_kernel(case,finite,False)
    verify_catalogue(case,result)
    native = filtered_native_control(case)
    mutations=[{**finite,"objective":finite["objective"]+1}]
    if classification["singly_exponential"]:
        changed={**classification,"exponential_base":3 if classification["exponential_base"] is None
                 else classification["exponential_base"]+1}
        try:
            verify_kernel(case,changed,True)
        except AssertionError:
            pass
        else:
            raise AssertionError("Accepted wrong asymptotic base")
        mutation_count=1
    else:
        mutation_count=0
    for copy in mutations:
        try:
            verify_kernel(case,copy,False)
        except AssertionError:
            mutation_count+=1
        else:
            raise AssertionError("Accepted wrong finite rank")
    for i,answer in enumerate(result["answers"]):
        if answer is not None:
            modified=deepcopy(result)
            modified["answers"][i]["point"]=1 << case["width"]
            try:
                verify_catalogue(case,modified)
            except AssertionError:
                mutation_count+=1
            else:
                raise AssertionError("Accepted impossible original point")
            break
    return {"id":case["id"],"classification":classification,"finite":finite,
            "query_count":len(queries),"native_witnesses":sum(x is not None for x in result["answers"]),
            "kept_records":sum(map(len,result["layers"])),
            "cached_native_records":len(result["native_deduplicated"]),
            "dimension_filtered_native":native,
            "native_visits":result["visits"],"mutations_rejected":mutation_count,
            "solver_host_ns":solved-start,"independent_verification_ns":perf_counter_ns()-solved}


def guard_cases():
    base={"prime":3,"predicate":{"prefix":[],"word":[1]},"operation":"rank","width":2}
    yield {**base,"prime":9}
    yield {**base,"prime":2}
    yield {**base,"modulus":[0,0,1]}
    yield {**base,"predicate":{"prefix":[],"word":[]}}
    yield {**base,"width":5}
    yield {**base,"operation":"catalogue","withdrawal_budget":0,
           "records":[{"id":"duplicate","equations":[]}]*2,"queries":[]}
    yield {**base,"operation":"catalogue","withdrawal_budget":0,
           "records":[{"id":"known","equations":[]}],"queries":[{"withdraw":["known"]}]}
    yield {**base,"operation":"classify","prime":7,
           "predicate":{"prefix":[],"word":[1]*20+[0]}}


def main():
    solver,packet,output=map(Path,sys.argv[1:])
    data=json.loads(packet.read_bytes())
    results={"packet_sha256":sha256(packet.read_bytes()).hexdigest(),
             "solver_sha256":sha256(solver.read_bytes()).hexdigest(),
             "cases":[check_case(solver,case) for case in data["cases"]],"guards":[]}
    for raw in guard_cases():
        failure=call(solver,raw,seconds=8,code=2)
        assert "error" in failure
        results["guards"].append(failure)
    observed = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    results["peak_child_rss_bytes"] = observed if sys.platform=="darwin" else observed*1024
    with output.open("x") as stream:
        json.dump(results,stream,separators=(",",":"))
        stream.write("\n")


if __name__=="__main__":
    main()
