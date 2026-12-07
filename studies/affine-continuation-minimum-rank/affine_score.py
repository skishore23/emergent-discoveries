"""Check frozen affine representative layers and native equation answers."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from affine_reference import affine_model, affine_spaces


def input_case(case):
    s = case["settings"]
    return {
        "n":s["width"],"m":s["period"],"k":s["threshold"],"p":s["prime"],"b":s["budget"],
        "records":case["records"],
        "requests":[{"withdrawn":r["withdraw"],"common":r["common"],"continuation":r["continuation"]}
                    for r in case["requests"]],
    }


def field_reduce(row, basis, prime):
    residual = list(row)
    for column, pivot in sorted(basis.items(),reverse=True):
        factor = residual[column]
        if factor:
            residual = [(a-factor*b)%prime for a,b in zip(residual,pivot,strict=True)]
    column = next((i for i in reversed(range(len(residual))) if residual[i]),None)
    if column is None:
        return None
    inverse = pow(residual[column],-1,prime)
    return column,[x*inverse%prime for x in residual]


def verify_layers(case, layers):
    settings = case["settings"]
    width,prime,threshold = (settings[key] for key in ("width","prime","threshold"))
    flats = [mask for mask,d in sorted(affine_spaces(width).items()) if d==threshold]
    assert len(flats)==case["flat_count"]
    assert len(layers)==min(len(case["records"]),settings["budget"]+1)
    order = {r["id"]:i for i,r in enumerate(case["records"])}
    assignment = {}
    for k,layer in enumerate(layers):
        assert len(layer)<=len(flats)
        assert layer==sorted(set(layer),key=order.__getitem__)
        for name in layer:
            assert name not in assignment
            assignment[name]=k
    pivots = [{} for _ in layers]
    omitted = 0
    omissions_with_features = 0
    for record in case["records"]:
        name = record["id"]
        actual = affine_model(width,record["equations"])
        vector = [int(actual & flat == flat) for flat in flats]
        if name in assignment:
            fitted = pivots[assignment[name]]
            row = field_reduce(vector,fitted,prime)
            assert row is not None
            column,normal = row
            fitted[column]=normal
        else:
            omitted += 1
            omissions_with_features += any(vector)
            assert all(field_reduce(vector,stage,prime) is None for stage in pivots)
    expected = case["exact_required_rows"]
    if expected is not None:
        assert len(assignment)==expected
    return {"retained":len(assignment),"omitted":omitted,
            "omissions_with_nonzero_features":omissions_with_features}


def verify_answer(case, request, result):
    expected = request["expected"]
    if expected is None:
        assert result is None
        return
    assert result["id"]==expected["id"]
    n = case["settings"]["width"]
    point,basis = result["point"],result["basis"]
    assert type(point) is int and 0 <= point < (1<<n)
    assert type(basis) is list and len(basis)==expected["dimension"]
    all_points = {point}
    for vector in basis:
        assert type(vector) is int and 0 < vector < (1<<n)
        additions = {x^vector for x in all_points}
        assert not all_points.intersection(additions)
        all_points.update(additions)
    assert sum(1<<x for x in all_points)==expected["point_mask"]


def verify_solve(case, result):
    layers = verify_layers(case,result["layers"])
    for request,answer in zip(case["requests"],result["answers"],strict=True):
        verify_answer(case,request,answer)
    return layers


def call_solver(solver, mode, request, seconds=30, returncode=0):
    completed = subprocess.run([sys.executable,"-B",str(solver),mode],
                               input=json.dumps(request),text=True,capture_output=True,timeout=seconds)
    assert completed.returncode==returncode,(completed.stdout,completed.stderr)
    return json.loads(completed.stdout if returncode==0 else completed.stderr)


def malformed_cases():
    valid = {"n":2,"m":2,"k":1,"p":3,"b":0,"records":[],"requests":[]}
    yield {**valid,"p":9}
    yield {**valid,"m":1}
    yield {**valid,"p":7,"m":2}
    yield {**valid,"n":-1}
    yield {**valid,"records":[{"id":"duplicate","equations":[]}]*2}
    yield {**valid,"records":[{"id":"out-of-bounds","equations":[[4,0]]}]}
    yield {**valid,"requests":[{"common":[],"continuation":[],"withdrawn":["ghost"]}]}


def main():
    solver,packet,output=map(Path,sys.argv[1:])
    packet_info=json.loads(packet.read_bytes())
    results={"packet_sha256":sha256(packet.read_bytes()).hexdigest(),
             "solver_sha256":sha256(solver.read_bytes()).hexdigest(),"cases":[],"guards":[]}
    for case in packet_info["cases"]:
        request=input_case(case)
        start=perf_counter_ns()
        solved=call_solver(solver,"solve",request)
        solved_at=perf_counter_ns()
        layer_metrics=verify_solve(case,solved)
        original=call_solver(solver,"control",request)
        for query,answer in zip(case["requests"],original["answers"],strict=True):
            verify_answer(case,query,answer)
        assert call_solver(solver,"verify",{"case":request,"result":solved})=={"verified":True}
        mutations=[]
        if solved["layers"]:
            broken=deepcopy(solved)
            broken["layers"][0].append("forged-original-ID")
            mutations.append(broken)
        for index,answer in enumerate(solved["answers"]):
            if answer is not None:
                bad=deepcopy(solved)
                bad["answers"][index]["point"]=1<<request["n"]
                mutations.append(bad)
                break
        if any(solved["layers"]):
            bad=deepcopy(solved)
            layer=next(layer for layer in bad["layers"] if layer)
            layer.append(layer[-1])
            mutations.append(bad)
        for altered in mutations:
            failure=call_solver(solver,"verify",{"case":request,"result":altered},seconds=8,returncode=2)
            assert "error" in failure
        profile=call_solver(solver,"profile",request)
        assert profile["retained"]==layer_metrics["retained"]
        results["cases"].append({"id":case["id"],"requests":len(case["requests"]),
                                 "native_witnesses":sum(x is not None for x in solved["answers"]),
                                 "omission_and_rank":layer_metrics,
                                 "flat_count":case["flat_count"],
                                 "tight_required":case["exact_required_rows"],
                                 "mutations_rejected":len(mutations),"profile":profile,
                                 "solve_elapsed_ns":solved_at-start,
                                 "verification_and_control_elapsed_ns":perf_counter_ns()-solved_at})
    for malformed in malformed_cases():
        result=call_solver(solver,"solve",malformed,seconds=8,returncode=2)
        assert "error" in result
        results["guards"].append(result)
    with output.open("x") as stream:
        json.dump(results,stream,separators=(",",":"))
        stream.write("\n")


if __name__=="__main__":
    main()
