"""Replay exact frozen shipment winners against original native constraints."""

from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from shipment_reference import affine_dimension, flow_winner, integer_price, satisfies


def original_subset(task, vertex_vectors, reasons):
    assert len(set(map(tuple,reasons))) == len(reasons)
    fixed = []
    for i,side in reasons:
        assert type(i) is int and 0 <= i < len(task["lanes"]) and type(side) is int and side in (0,1)
        fixed.append((i,task["lanes"][i][2]*side))
    return frozenset(v for v in vertex_vectors if all(v[i] == value for i,value in fixed))


def verify(case, answer):
    task = case["task"]
    profile = case["structure"]
    if not profile["admitted"]:
        reason = profile["reason"]
        if reason == "infeasible":
            assert answer["status"] == "infeasible"
        else:
            assert answer["status"] == "refused" and answer["reason"] == reason
        return
    assert answer["status"] == "ok"
    assert (answer["f"],answer["h"],answer["dimension"],answer["capacity"]) == (
        profile["f"],profile["h"],profile["dimension"],case["capacity"]["capacity"])
    vertices = [tuple(v["vector"]) for v in answer["vertices"]]
    assert all(type(amount) is int for vector in vertices for amount in vector)
    assert len(vertices) == len(set(vertices)) == len(case["vertices"])
    assert set(vertices) == set(map(tuple,case["vertices"]))
    exposed = {tuple(entry["plan"]):entry["minimum"] for entry in case["exposure"]}
    prices = list(map(Fraction,case["prices"]))
    facet_faces = {original_subset(task,vertices,[clause]) for clause in answer["facets"]}
    assert len(answer["facets"]) == len(facet_faces) == profile["facets"]
    assert all(affine_dimension(sorted(face)) == profile["dimension"]-1 for face in facet_faces)

    for row,vector in zip(answer["vertices"],vertices,strict=True):
        exposure = row["exposure"]
        assert len(exposure) == exposed[vector]
        assert vector in original_subset(task,vertices,exposure)
        assert satisfies(task,vector,exposure)
        assert Fraction(row["cost"]) == integer_price(vector,prices)
        assert flow_winner(task,exposure,prices) == vector

    ranked = {entry["id"]:(Fraction(entry["weight"]),idx,tuple(entry["plan"]))
              for idx,entry in enumerate(case["policy"])}
    ids = answer["retained"]
    assert len(ids) == len(set(ids)) <= answer["capacity"]
    assert all(ident in ranked for ident in ids)
    assert ids == sorted(ids,key=ranked.__getitem__)
    observed = set()
    assert len(answer["scenarios"]) == len(case["queries"])
    for scenario,query,direct,weighted in zip(answer["scenarios"],case["queries"],
                                              case["winners"],case["ranked_winners"],strict=True):
        assert scenario["requirements"] == query
        winner = scenario["winner"]
        if direct is None:
            assert winner is None
        else:
            assert type(winner) is int and 0 <= winner < len(vertices)
            assert vertices[winner] == tuple(direct)
            assert satisfies(task,vertices[winner],query)
            observed.add(winner)
        independent_retained = next((ident for ident in ids if satisfies(task,ranked[ident][2],query)),None)
        assert scenario["weighted_winner"] == weighted == independent_retained
    assert len(observed) == answer["capacity"]


def solver_input(case):
    if not case["structure"]["admitted"]:
        return case["task"]
    policy = [{"id":r["id"],"weight":r["weight"],"vector":r["plan"]} for r in case["policy"]]
    return {**case["task"],"costs":case["prices"],"weighted":policy}


def call(solver, task, seconds):
    reply = subprocess.run([sys.executable,"-B",str(solver)],input=json.dumps(task),
                           text=True,capture_output=True,check=True,timeout=seconds)
    return json.loads(reply.stdout)


def invalid_inputs():
    yield ({"supply":[1],"demand":[1],"lanes":[[0,1,2]],"k":1}, "endpoint")
    yield ({"supply":[1],"demand":[1],"lanes":[[0,0,-1]],"k":1}, "integer")
    yield ({"supply":[1],"demand":[1],"lanes":[[0,0,2]],"k":1,"costs":["1/0"]}, "price")
    yield ({"supply":[1],"demand":[1],"lanes":[[0,0,2]],"k":-1}, "integer")
    yield ({"supply":[1],"demand":[1],"lanes":[[0,0,2]],"k":1,
            "weighted":[{"id":"same","weight":0,"vector":[1]}]*2}, "duplicate_id")
    yield ({"supply":[2],"demand":[2],"lanes":[[0,0,2],[0,0,2]],"k":1,
            "weighted":[{"id":"interior","weight":0,"vector":[1,1]}]}, "not_extreme")
    yield ({"supply":[0],"demand":[0],"lanes":[[0,0,1]]*8,"k":8}, "scenarios")


def main():
    candidate,packet,output = map(Path,sys.argv[1:])
    cases = json.loads(packet.read_bytes())
    results = {"packet_sha256":sha256(packet.read_bytes()).hexdigest(),
               "solver_sha256":sha256(candidate.read_bytes()).hexdigest(),
               "cases":[],"malformed_and_limit_checks":[]}
    for case in cases["cases"]:
        before = perf_counter_ns()
        answer = call(candidate,solver_input(case),30)
        constructed = perf_counter_ns()
        verify(case,answer)
        checked = perf_counter_ns()
        mutations = []
        if case["structure"]["admitted"]:
            mutations.append({**answer,"capacity":answer["capacity"]+1})
            wrong = deepcopy(answer)
            wrong["scenarios"][0]["winner"] = None
            mutations.append(wrong)
            if answer["retained"]:
                mutations.append({**answer,"retained":[]})
            if case["task"]["lanes"]:
                damaged = deepcopy(answer)
                damaged["vertices"][0]["vector"][0] += 100
                mutations.append(damaged)
        else:
            mutations.append({**answer,"status":"ok"})
        for altered in mutations:
            try:
                verify(case,altered)
            except AssertionError:
                continue
            raise AssertionError(f"Mutation accepted on {case['id']}")
        results["cases"].append({"id":case["id"],"answer":answer,
                                "checks":{"mutations_rejected":len(mutations),
                                          "original_query_winners":len(case.get("queries",[])),
                                          "exact_exposure_certificates":len(case.get("exposure",[]))},
                                "solver_wall_ns":constructed-before,"verifier_wall_ns":checked-constructed})
    for task,reason in invalid_inputs():
        answer = call(candidate,task,8)
        assert answer["status"] == "refused" and answer["reason"] == reason, answer
        results["malformed_and_limit_checks"].append(answer)
    with output.open("x") as stream:
        json.dump(results,stream,separators=(",", ":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
