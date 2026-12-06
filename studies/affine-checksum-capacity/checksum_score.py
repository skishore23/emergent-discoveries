"""Check every original affine record and ordered winner in frozen certificates."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from checksum_oracle import check_menu


def native_validation(case, output):
    pairs = output["menu"]
    queries = [item["query"] for item in pairs]
    witnesses = [item["record"] for item in pairs]
    assert output["capacity"] == case["capacity"]
    check_menu(case["H"], case["b"], case["p"], queries, witnesses, case["capacity"])


def mutated(output):
    pairs = output["menu"]
    first, *suffix = pairs
    yield {**output, "menu": [{**first, "record": [0] * len(first["record"])}, *suffix]}
    bad_query = [first["record"][0], *first["query"][1:]]
    yield {**output, "menu": [{**first, "query": bad_query}, *suffix]}


def main():
    candidate, packet, destination = map(Path, sys.argv[1:])
    packet_raw = packet.read_bytes()
    workload = json.loads(packet_raw)
    report = {
        "packet_sha256": sha256(packet_raw).hexdigest(),
        "constructor_sha256": sha256(candidate.read_bytes()).hexdigest(),
        "checks": [], "guard_refusals": [],
    }
    for case in workload["cases"]:
        stdin = json.dumps({key: case[key] for key in ("H", "b", "p")})
        started = perf_counter_ns()
        proc = subprocess.run(
            [sys.executable, "-B", str(candidate)], input=stdin, text=True,
            capture_output=True, check=True, timeout=30,
        )
        solved = perf_counter_ns()
        output = json.loads(proc.stdout)
        native_validation(case, output)
        verified = perf_counter_ns()
        rejected = 0
        for altered in mutated(output):
            try:
                native_validation(case, altered)
            except AssertionError:
                rejected += 1
            else:
                raise AssertionError("a native answer mutation was accepted")
        report["checks"].append({
            "id": case["id"], "control": case["control"], "capacity": case["capacity"],
            "independent": case["independent"], "mutations_rejected": rejected,
            "construct_cli_wall_ns": solved - started, "independent_check_wall_ns": verified - solved,
            "answer": output,
        })
    for guard in workload["guards"]:
        payload = json.dumps({key: guard[key] for key in ("H", "b", "p")})
        refused = subprocess.run(
            [sys.executable, "-B", str(candidate)], input=payload, text=True,
            capture_output=True, timeout=10,
        )
        assert refused.returncode > 0 and not refused.stdout
        report["guard_refusals"].append(guard["id"])
    with destination.open("x") as stream:
        json.dump(report, stream, separators=(",", ":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
