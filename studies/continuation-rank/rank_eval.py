"""Score frozen continuation builds against original native decisions."""

import json
import resource
import signal
import subprocess
import sys
from pathlib import Path
from time import process_time_ns

from native_rank import check_minima


METHODS = ("factor", "ordinary", "full", "dedup", "native")


def checked(instance, expected, result, case):
    assert result["rank"] == case["rank"], case["id"]
    assert result["bounded_exponential"] is case["bounded"]
    assert result["answers"] == expected, case["id"]
    keep = result["kept"]
    assert len(keep) == len(set(keep)) and all(type(i) is int for i in keep)
    assert check_minima(instance, keep) == expected
    if result["method"] in ("factor", "ordinary", "full"):
        assert len(keep) <= result["rank"]
    if result["method"] in ("factor", "ordinary"):
        assert result["features"] == result["rank"]
    if result["method"] == "full":
        assert result["features"] == case["universe"]


def child(root, method, repeat, case):
    sys.path.insert(0, root)
    import continuation

    resource.setrlimit(resource.RLIMIT_CPU, (30, 30))
    signal.alarm(33)
    captured = []
    instance = case["instance"]
    started = process_time_ns()
    result = continuation.solve(instance, method)
    solved = process_time_ns()
    checked(instance, case["expected"], result, case)
    ended = process_time_ns()
    captured.append({"solve_cpu_ns": solved - started, "check_cpu_ns": ended - solved})

    mutation_rejected = False
    if repeat == 0 and method == "factor" and result["answers"]:
        altered = {**result, "answers": list(result["answers"])}
        index = next((i for i, answer in enumerate(altered["answers"]) if answer is not None), 0)
        answer = altered["answers"][index]
        altered["answers"][index] = (
            None if answer is not None else {"index": -1, "weight": "0"}
        )
        try:
            checked(instance, case["expected"], altered, case)
        except AssertionError:
            mutation_rejected = True
        else:
            raise AssertionError("accepted altered original answer")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        rss *= 1024
    assert rss <= 512 * 2**20
    return {"rank": result["rank"], "features": result["features"], "kept": len(result["kept"]),
            "queries": len(instance["queries"]), "first_repeat_details": result if repeat == 0 else None,
            "measurements": captured, "mutation_rejected": mutation_rejected, "rss_peak_bytes": rss}


def invoke(root, method, repeat, case):
    cmd = [sys.executable, "-B", str(Path(__file__).resolve()), "child", root, method, str(repeat)]
    try:
        proc = subprocess.run(cmd, input=json.dumps(case), text=True, capture_output=True, timeout=35)
    except subprocess.TimeoutExpired:
        return {"status": "wall_cap"}
    if proc.returncode < 0:
        return {"status": "process_censored", "code": proc.returncode}
    if proc.returncode:
        raise RuntimeError((case["id"], method, proc.stderr))
    return {"status": "verified", **json.loads(proc.stdout)}


def guard_cases():
    valid = {"model": "binary", "n": 2, "predicate": {"prefix": [], "period": [1]},
             "candidates": [], "queries": []}
    yield {**valid, "queries": [[4]]}
    yield {**valid, "queries": [[-1]]}
    yield {**valid, "predicate": {"prefix": [], "period": []}}
    yield {**valid, "predicate": {"prefix": [2], "period": [1]}}
    boundary = {**valid, "model": "graph"}
    yield {**boundary, "queries": [{"internal": 1, "edges": []}]}
    yield {**boundary, "queries": [{"internal": 0, "edges": [[-1, 1]]}]}
    yield {**boundary, "queries": [{"internal": 0, "edges": [[0, 2]]}]}


def main():
    action, root, *rest = sys.argv[1:]
    root = str(Path(root).resolve())
    if action == "child":
        method, repeat = rest
        print(json.dumps(child(root, method, int(repeat), json.load(sys.stdin))))
        return
    packet, target = map(Path, rest)
    assert action == "score"
    cases = json.loads(packet.read_text())["cases"]
    with target.open("x") as stream:
        for repeat in range(3):
            for case in cases:
                for method in METHODS:
                    record = {"id": case["id"], "domain": case["domain"], "repeat": repeat,
                              "method": method, **invoke(root, method, repeat, case)}
                    print(json.dumps(record), file=stream, flush=True)
        for guard in guard_cases():
            completed = subprocess.run(
                [sys.executable, "-B", str(Path(root) / "continuation.py")],
                input=json.dumps(guard), text=True, capture_output=True, timeout=10,
            )
            assert completed.returncode > 0 and not completed.stdout
            print(json.dumps({"guard": guard, "status": "rejected"}), file=stream, flush=True)


if __name__ == "__main__":
    main()
