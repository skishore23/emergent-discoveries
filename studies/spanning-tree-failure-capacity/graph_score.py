"""Check the frozen cographic prediction in the original network semantics."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from graph_rank_reference import connected
from graph_support_audit import weighted_oracle


def verify(case, answer):
    args = case["args"]
    width, edges, budget = args["vertices"], args["edges"], args["k"]
    menu = answer["menu"]
    assert answer["h"] == case["h"]
    assert answer["capacity"] == len(menu) == case["capacity"]
    assert answer["tree_count"] == case["controls"]["whole_trees"]
    assert answer["generic_binomial_bound"] == comb(width - 1 + budget, budget)
    assert answer["generic_binomial_bound"] >= answer["capacity"]
    for index, entry in enumerate(menu):
        tree, failure = entry["tree"], entry["first_failure"]
        assert len(tree) == len(set(tree)) == width - 1
        assert len(failure) == len(set(failure)) <= budget
        assert all(type(i) is int and 0 <= i < len(edges) for i in (*tree, *failure))
        assert connected(width, edges, tree)
        assert not set(tree).intersection(failure)
        assert all(set(old["tree"]).intersection(failure) for old in menu[:index])
    failures = [failure for size in range(min(budget, len(edges)) + 1)
                for failure in combinations(range(len(edges)), size)]
    assert answer["weighted_queries"] == len(failures)
    candidate_by_id = {data["id"]: index for index, data in enumerate(args["candidates"])}
    ids = answer["weighted_retained"]
    assert len(ids) == len(set(ids)) <= case["capacity"]
    selected = [candidate_by_id[ID] for ID in ids]
    assert selected == sorted(selected, key=lambda i: (Fraction(args["candidates"][i]["weight"]), i))
    assert weighted_oracle(args["candidates"], failures, selected) == case["expected"]


def main():
    candidate, packet, output, temp = map(Path, sys.argv[1:])
    named = json.loads(packet.read_bytes())
    results = {
        "packet_sha256": sha256(packet.read_bytes()).hexdigest(),
        "solver_sha256": sha256(candidate.read_bytes()).hexdigest(),
        "ranked_cases": [], "rejected_guards": [],
    }
    temp.mkdir()
    for n, case in enumerate(named["cases"]):
        path = temp / f"{n}.json"
        path.write_text(json.dumps(case["args"]))
        start = perf_counter_ns()
        child = subprocess.run(
            [sys.executable, "-B", str(candidate), str(path)],
            text=True, capture_output=True, check=True, timeout=30,
        )
        solved = perf_counter_ns()
        answer = json.loads(child.stdout)
        verify(case, answer)
        checked = perf_counter_ns()
        altered = {**answer, "menu": answer["menu"][1:]}
        try:
            verify(case, altered)
        except AssertionError:
            pass
        else:
            raise AssertionError("Accepted missing native witness")
        results["ranked_cases"].append({
            "id": case["id"], "controls": case["controls"], "answer": answer,
            "construct_cli_wall_ns": solved - start, "verification_wall_ns": checked - solved,
            "mutation_rejected": True,
        })
    for index, guard in enumerate(named["guards"]):
        path = temp / f"guard-{index}.json"
        path.write_text(json.dumps(guard))
        child = subprocess.run(
            [sys.executable, "-B", str(candidate), str(path)], text=True, capture_output=True,
            timeout=8,
        )
        assert child.returncode > 0 and not child.stdout, guard
        results["rejected_guards"].append(index)
    with output.open("x") as stream:
        json.dump(results, stream, separators=(",", ":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
