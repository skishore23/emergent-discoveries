"""Score the frozen dispatch construction using original bounded arc semantics."""

from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, lcm
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from quota_reference import native_rows, verify_native


def verify_obstructions(task, obstructions, expected):
    width = len(task["arcs"])
    vertices = task["vertices"]
    rows = native_rows(vertices, task["arcs"])
    observed = set()
    for record in obstructions:
        exponent = record["exponent"]
        assert type(exponent) is int and exponent > 1 and exponent not in observed
        support = record["support"]
        assert support == sorted(set(support))
        assert all(type(arc) is int and 0 <= arc < width for arc in support)
        basis = []
        for cycle in record["cycles"]:
            vector = [0] * width
            for arc, sign in cycle:
                assert type(arc) is int and arc in support
                assert type(sign) is int and sign in (-1, 1) and not vector[arc]
                vector[arc] = sign
            assert any(vector)
            assert not any(sum(a * x for a, x in zip(row, vector, strict=True))
                           for row in rows[:vertices])
            basis.append(vector)
        size = len(basis)
        assert size in (1, 2)
        incidence = Matrix(vertices,len(support),[row[arc] for row in rows[:vertices] for arc in support])
        assert size == len(support) - incidence.rank()
        integral_basis = Matrix([[vector[i] for vector in basis] for i in support])
        normal_form = smith_normal_form(integral_basis,domain=ZZ)
        assert all(abs(normal_form[i,i]) == 1 for i in range(size))
        scores = [[sum(a * x for a,x in zip(row,vector,strict=True)) for row in rows[-2:]]
                  for vector in basis]
        assert scores == record["scores"]
        if size == 1:
            assert record["determinant"] is None and exponent == gcd(*scores[0])
        else:
            det = scores[0][0]*scores[1][1]-scores[0][1]*scores[1][0]
            assert det and det == record["determinant"]
            assert exponent == abs(det)//gcd(*scores[0],*scores[1])
        observed.add(exponent)
    assert lcm(*observed) == expected


def verify(case, answer):
    task = case["task"]
    prof = case["structure"]
    refinement = prof["joint"]["D"]
    assert answer["status"] == "ok"
    assert type(answer["D"]) is int and answer["D"] == refinement
    assert answer["individual_D"] == [prof["first"]["D"], prof["second"]["D"]]
    verify_obstructions(task, answer["obstructions"], refinement)
    if answer["individual_D"] == [1, 1]:
        assert refinement in (1, 2)
        for obstruction in answer["obstructions"]:
            assert abs(obstruction["determinant"]) == 2
            first, second = [{arc for arc, _ in cycle} for cycle in obstruction["cycles"]]
            assert not first.intersection(second)
            first_vertices, second_vertices = (
                {v for arc in support for v in task["arcs"][arc][:2]}
                for support in (first, second)
            )
            assert len(first_vertices.intersection(second_vertices)) <= 1
    opt = answer["optimization"]
    expected_relaxed = case["relaxation"]["objective"]
    expected_native = case["integer"]["objective"]
    assert opt["relaxed_optimum"] == expected_relaxed
    for key, scale, expected in [("original",1,expected_native),("refined",refinement,expected_relaxed)]:
        witness = opt[key]
        if expected is None:
            assert witness is None
            continue
        assert witness is not None
        assert witness["cost"] == expected
        assert all(type(value) is int for value in witness["flow"])
        vector = [Fraction(value,scale) for value in witness["flow"]]
        assert verify_native(task, vector, scale) == Fraction(expected)


def call_solver(solver, raw, seconds, expected_returncode=0):
    process = subprocess.run([sys.executable, "-B", str(solver)], input=raw,
                             capture_output=True, text=True, timeout=seconds)
    assert process.returncode == expected_returncode, process.stderr
    return json.loads(process.stdout)


def main():
    solver, packet, output = map(Path,sys.argv[1:])
    input_packet = json.loads(packet.read_bytes())
    result = {"packet_sha256":sha256(packet.read_bytes()).hexdigest(),
              "solver_sha256":sha256(solver.read_bytes()).hexdigest(),
              "decisions":[],"guard_rejections":[]}
    for case in input_packet["cases"]:
        start = perf_counter_ns()
        answer = call_solver(solver,json.dumps(case["task"]),30)
        solved = perf_counter_ns()
        verify(case,answer)
        checked = perf_counter_ns()
        mutants = [{**answer,"D":answer["D"]+1}]
        if answer["obstructions"]:
            mutants.append({**answer,"obstructions":[]})
        for branch in ("refined", "original"):
            witness = answer["optimization"][branch]
            if witness and witness["flow"]:
                altered = deepcopy(answer)
                altered["optimization"][branch]["flow"][0] += 100
                mutants.append(altered)
        for mutation in mutants:
            try:
                verify(case,mutation)
            except AssertionError:
                pass
            else:
                raise AssertionError(f"Accepted mutated original certificate for {case['id']}")
        result["decisions"].append({
            "id":case["id"],"answer":answer,"native_dispatches":case["integer"]["valid_dispatches"],
            "checked_vertices":case["relaxation"]["vertices"],
            "vertex_denominator":case["relaxation"]["vertex_denominator"],
            "mutation_rejections":len(mutants),
            "solver_cli_wall_ns":solved-start,"independent_check_wall_ns":checked-solved,
        })
    for guard in input_packet["guards"]:
        reply = call_solver(solver,json.dumps(guard),8,expected_returncode=2)
        assert reply["status"] == "invalid", (guard, reply)
        result["guard_rejections"].append(reply)
    result["limit_refusal"] = call_solver(solver,json.dumps({"vertices": 33,"arcs":[]}),8,
                                         expected_returncode=2)
    assert result["limit_refusal"]["status"] == "refused"
    with output.open("x") as stream:
        json.dump(result,stream,separators=(",",":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
