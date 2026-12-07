"""Score unrestricted growth certificates and original witnesses."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from affine_reference import affine_spaces, set_bits
from kernel_reference import affine_counts, extension_transform, literal_rank_from_coeffs
from unrestricted_reference import power_bound


def native_order(matrix,width):
    masks=sorted(affine_spaces(width))
    ordinal={mask:i for i,mask in enumerate(masks)}
    desired=sorted((m for m in masks if m),key=lambda m:(m.bit_count(),tuple(set_bits(m))))
    return [[matrix[ordinal[a]][ordinal[b]] for b in desired] for a in desired]


def solver_input(case):
    n=case["width"]
    data={"width":n,"field":{"p":case["prime"]},"direct":n<=4}
    if case["degree"]==2:
        data["field"]["modulus"]=[1,0,1]
    if case["period_description"] is None:
        data["mask"]=case["mask"]
    else:
        data["period"]={k:v for k,v in case["period_description"].items() if k!="growth"}
    if case["records"]:
        data["records"]=case["records"]
        data["queries"]=[{"withdrawn":q["withdraw"],"common":q["common"],"continuation":q["continuation"]}
                         for q in case["queries"]]
        data["point_replay"]=True
    if case["exact_small"] is not None:
        data["matrix"]=native_order(case["exact_small"]["witness"],n)
    elif case["asymmetric"] is not None:
        data["matrix"]=native_order(case["asymmetric"]["matrix"],n)
    return data


def check_answer(query,winner,width):
    expected=query["expected"]
    if expected is None:
        assert winner is None
        return
    assert winner["id"]==expected["id"]
    point,basis=winner["point"],winner["basis"]
    assert type(point) is int and 0<=point<1<<width
    assert type(basis) is list and len(basis)==winner["dimension"]
    span={point}
    for vector in basis:
        assert type(vector) is int and 0<vector<1<<width
        shifted={x^vector for x in span}
        assert not span.intersection(shifted)
        span.update(shifted)
    assert sum(1<<p for p in span)==expected["mask"]


def verify(case,result):
    n,p,e=case["width"],case["prime"],case["degree"]
    field_size=p**e
    assert result["width"]==n and result["field_size"]==field_size and result["mask"]==case["mask"]
    assert result["boolean_rank"]==case["boolean_rank"]
    assert result["point_or_flat_diagonal_lower"]==case["diagonal"]
    assert result["power_lower"]==case["raw_power_lower"]
    assert result["power_bound_at_lower"]==power_bound(case["raw_power_lower"],p,e)
    assert result["unrestricted_lower"]==case["lower"]
    assert result["affine_flat_counts"]==[affine_counts(n,j) for j in range(n+1)]
    assert result["boolean_coefficients"]==extension_transform(case["mask"],p,e)

    amplitudes=result["upper_amplitudes"]
    assert all(type(x) is int and 0<=x<field_size for x in amplitudes)
    assert [int(bool(x)) for x in amplitudes]==case["mask"]
    cert_rank=literal_rank_from_coeffs(n,extension_transform(amplitudes,p,e))
    if case["invariant_upper"] is not None:
        assert result["invariant_exact_rank"]==case["invariant_upper"]==cert_rank

    found=case["exact_small"] if case["exact_small"] is not None else case["asymmetric"]
    if found is not None:
        assert result["direct"]["candidate_rank"]==found["rank"]
    if n<=4:
        assert result["direct"]["boolean_rank"]==case["boolean_rank"]
        native_count=sum(affine_counts(n,j) for j in range(n+1))
        assert result["direct"]["number_of_flats"]==native_count
        assert result["direct"]["native_pair_checks"]==native_count**2
    assert result["unrestricted_upper"]==min(cert_rank,found["rank"] if found is not None else cert_rank)
    assert case["lower"]<=result["unrestricted_upper"]
    if case["exact_small"] is not None:
        assert case["lower"]<=case["exact_small"]["rank"]<=result["unrestricted_upper"]
    expected_exact=case["lower"] if case["lower"]==result["unrestricted_upper"] else None
    assert result["unrestricted_exact_rank"]==expected_exact

    if case["period_description"] is not None:
        expected=case["period_description"]
        observed=result["period_classification"]
        assert observed["growth"]==expected["growth"]
    else:
        assert result["period_classification"] is None

    if case["queries"]:
        for query,winner in zip(case["queries"],result["catalogue"]["winners"],strict=True):
            check_answer(query,winner,n)


def call(solver, payload, seconds=30, code=0):
    completed=subprocess.run([sys.executable,"-B",str(solver)],input=json.dumps(payload),
                             text=True,capture_output=True,timeout=seconds)
    assert completed.returncode==code,(completed.stdout,completed.stderr)
    return json.loads(completed.stdout if code==0 else completed.stderr)


def guards():
    yield {"width":5,"field":{"p":3},"mask":[1]*6,"direct":True}
    yield {"width":2,"field":{"p":9},"mask":[1,0,1]}
    yield {"width":2,"field":{"p":3,"modulus":[0,0,1]},"mask":[1,0,1]}
    yield {"width":1,"field":{"p":3},"mask":[1,0],"period":{"prefix":[],"word":[1]}}
    yield {"width":1,"field":{"p":3},"mask":[1,0],"matrix":[[1]]}
    yield {"width":0,"field":{"p":3},"mask":[1],"matrix":[[0]]}
    yield {"width":1,"field":{"p":3},"mask":[1,0],
           "records":[{"id":"x","equations":[]}],
           "queries":[{"common":[],"continuation":[],"withdrawn":["unknown"]}]}


def main():
    solver,packet,output=map(Path,sys.argv[1:])
    source=json.loads(packet.read_bytes())
    results={"cases":[],"guards":[],
             "packet_sha256":sha256(packet.read_bytes()).hexdigest(),
             "solver_sha256":sha256(solver.read_bytes()).hexdigest()}
    for case in source["cases"]:
        start=perf_counter_ns()
        answer=call(solver,solver_input(case))
        solved=perf_counter_ns()
        verify(case,answer)
        mutations=[{**answer,"unrestricted_lower":answer["unrestricted_lower"]+1}]
        if answer["unrestricted_exact_rank"] is None:
            mutations.append({**answer,"unrestricted_exact_rank":answer["unrestricted_lower"]})
        for i,winner in enumerate(answer.get("catalogue",{}).get("winners",[])):
            if winner is not None:
                modified=deepcopy(answer)
                modified["catalogue"]["winners"][i]["point"]=1<<case["width"]
                mutations.append(modified)
                break
        for mutated in mutations:
            try:
                verify(case,mutated)
            except AssertionError:
                pass
            else:
                raise AssertionError("Unrestricted rank or native witness mutation accepted")
        results["cases"].append({"id":case["id"],"answer":answer,"query_count":len(case["queries"]),
                                 "native_witnesses":sum(q["expected"] is not None for q in case["queries"]),
                                 "mutation_rejections":len(mutations),"solver_wall_ns":solved-start,
                                 "verifier_wall_ns":perf_counter_ns()-solved})
    for guard in guards():
        refused=call(solver,guard,seconds=8,code=2)
        assert "error" in refused
        results["guards"].append(refused)
    with output.open("x") as stream:
        json.dump(results,stream,separators=(",",":"))
        stream.write("\n")


if __name__=="__main__":
    main()
