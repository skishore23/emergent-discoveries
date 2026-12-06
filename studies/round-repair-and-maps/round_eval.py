"""Independent verification and matched control timings for one frozen submission."""

import argparse
import json
import os
import resource
import subprocess
import sys
from collections import Counter
from pathlib import Path
from threading import Event, Thread
from time import process_time_ns

from replay_round import check_map, check_native, check_succinct


def validate(case, result):
    assert (result is not None) == case["expected"], case["id"]
    if result is None:
        return
    operation, args = case["operation"], case["args"]
    if operation == "repair":
        check_native(**args, result=result)
        assert len(result["swaps"]) == case["minimum"]
    elif operation == "map":
        check_map(**args, result=result)
    elif operation == "repair-profile":
        edges = len(result["pairing"]) // 2
        assert edges == case["minimum"]
        used = Counter(result["active_lengths"])
        offered = dict(args["length_counts"])
        assert all(0 < count <= offered[length] for length, count in used.items())
        assert all(used[length] == count for length, count in offered.items()
                   if length != args["period"])
        check_succinct(result, result["active_lengths"], edges, False, period=args["period"])
    elif operation == "map-profile":
        check_succinct(result, args["degrees"], args["edges"], True, perimeters=args["perimeters"])
        genus = (2 - len(args["degrees"]) + args["edges"] - len(args["perimeters"])) // 2
        assert result["genus"] == genus and args["genus"] in (None, genus)
    else:
        raise ValueError(operation)


def gap_allocation(rows, columns, incidence):
    rows, columns = list(rows), list(columns)
    if min((*rows, *columns), default=0) < 0 or sum(rows) != sum(columns):
        return None
    row_counts = Counter(row for row, _ in incidence)
    column_counts = Counter(column for _, column in incidence)
    if any(value and not row_counts[i] for i, value in enumerate(rows)):
        return None
    if any(value and not column_counts[i] for i, value in enumerate(columns)):
        return None

    def search(index):
        if index == len(incidence):
            return ()
        row, column = incidence[index]
        limit = min(rows[row], columns[column])
        low = 0
        if row_counts[row] == 1:
            low = max(low, rows[row])
        if column_counts[column] == 1:
            low = max(low, columns[column])
        row_counts[row] -= 1
        column_counts[column] -= 1
        for amount in range(low, limit + 1):
            rows[row] -= amount
            columns[column] -= amount
            tail = search(index + 1)
            rows[row] += amount
            columns[column] += amount
            if tail is not None:
                return (1 + amount, *tail)
        row_counts[row] += 1
        column_counts[column] += 1
        return None

    return search(0)


def ordinary_flow(original, rows, columns, incidence):
    # Conventional ordinary flow on unique vertex-face adjacency.
    unique = tuple(dict.fromkeys(incidence))
    gaps = original(rows, columns, unique)
    if gaps is None:
        return None
    extras = dict(zip(unique, gaps, strict=True))
    return tuple(extras.pop(pair, 1) for pair in incidence)


def warm_topology(original):
    histories = {}

    def skeletons(degrees, edges, face_count, require_connected=False):
        caps = tuple(min(degree, 2 * edges) for degree in degrees)
        key = caps, edges, face_count, require_connected
        if key not in histories:
            histories[key] = [], original(*key)
        seen, later = histories[key]
        yield from seen
        for skeleton in later:
            seen.append(skeleton)
            yield skeleton

    return skeletons


def exact_cache(original):
    cache = {}

    def repair(histogram, period, budget):
        key = tuple(sorted(histogram.items())), period, budget
        if key not in cache:
            cache[key] = original(histogram, period, budget)
        return cache[key]

    return repair


def serve(research, mode, content):
    sys.path.insert(0, research)
    import controls
    import one_round as candidate

    resource.setrlimit(resource.RLIMIT_CPU, (30, 30))
    original = candidate.transportation
    if mode == "gap-erasure":
        candidate.transportation = gap_allocation
    elif mode in ("ordinary-flow", "warm-hall-cache"):
        def transport(rows, columns, incidence):
            if mode == "warm-hall-cache" and not controls.hall_feasible(rows, columns, incidence):
                return None
            return ordinary_flow(original, rows, columns, incidence)
        candidate.transportation = transport
        if mode == "warm-hall-cache":
            candidate.skeletons = warm_topology(candidate.skeletons)
            candidate.repair_kernel = exact_cache(candidate.repair_kernel)
    elif mode != "candidate":
        raise ValueError(mode)

    phase_cpu = Counter()

    def timed(label, function):
        def measure(*args, **kwargs):
            started = process_time_ns()
            result = function(*args, **kwargs)
            phase_cpu[label] += process_time_ns() - started
            return result

        return measure

    candidate.native_input = timed("native_validation_cpu_ns", candidate.native_input)
    candidate.repair_kernel = timed("kernel_cpu_ns", candidate.repair_kernel)
    candidate.map_kernel = timed("kernel_cpu_ns", candidate.map_kernel)
    routes = {
        "repair": candidate.repair, "repair-profile": candidate.repair_profile,
        "map": candidate.realize_map, "map-profile": candidate.map_kernel,
    }
    responses = []
    for case in content["cases"]:
        phase_cpu.clear()
        since = process_time_ns()
        answer = routes[case["operation"]](**case["args"])
        solved = process_time_ns()
        validate(case, answer)
        verified = process_time_ns()
        if mode == "candidate" and content["mutate"] and answer is not None:
            original_answer = {**answer}
            if case["operation"] == "repair":
                original_answer["offsets"] = [0, 0]
            elif case["operation"] == "map":
                original_answer["genus"] = answer["genus"] + 1
            else:
                original_answer["gaps"] = [0, *answer["gaps"][1:]]
            try:
                validate(case, original_answer)
            except AssertionError:
                mutated = True
            else:
                raise AssertionError("tampered witness accepted")
        else:
            mutated = None
        responses.append({
            "id": case["id"], "answer": answer if content["include_answers"] else None,
            "decision": answer is not None, "mutation_rejected": mutated,
            "solve_cpu_ns": solved - since, "check_cpu_ns": verified - solved,
            **phase_cpu, "overhead_and_lift_cpu_ns": solved - since - sum(phase_cpu.values()),
        })
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        rss *= 1024
    assert rss <= 512 * 2**20, rss
    return {"rss_peak_bytes": rss, "rows": responses}


def invoke(research, mode, cases, repeat, timed_scope="cold"):
    args = [sys.executable, "-B", str(Path(__file__).resolve()), "--serve", research, mode]
    data = {"cases": cases, "include_answers": mode == "candidate" and repeat == 0,
            "mutate": mode == "candidate" and repeat == 0 and timed_scope == "cold"}
    group = {"mode": mode, "scope": timed_scope, "repeat": repeat,
             "ids": [case["id"] for case in cases]}
    completed, memory_cap = Event(), Event()

    def watch(pid):
        while not completed.wait(0.25):
            sample = subprocess.run(
                ["/bin/ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True,
            )
            if sample.returncode == 0 and int(sample.stdout.strip() or 0) > 512 * 1024:
                memory_cap.set()
                child.kill()
                return

    with subprocess.Popen(
        args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, env={**os.environ, "PYTHONHASHSEED": "0"},
    ) as child:
        watcher = Thread(target=watch, args=(child.pid,), daemon=True)
        watcher.start()
        try:
            stdout, stderr = child.communicate(json.dumps(data), timeout=33)
        except subprocess.TimeoutExpired:
            child.kill()
            child.communicate()
            return {**group, "status": "wall_cap"}
        finally:
            completed.set()
            watcher.join()
    if memory_cap.is_set():
        return {**group, "status": "rss_cap"}
    if child.returncode < 0:
        return {**group, "status": "process_censored", "returncode": child.returncode}
    if child.returncode:
        raise RuntimeError((group, stderr))
    return {**group, "status": "verified", **json.loads(stdout)}


def score(research, contents, output):
    cases = contents["cases"]
    with output.open("x") as stream:
        def append(record):
            print(json.dumps(record), file=stream, flush=True)

        for repetition in range(3):
            for case in cases:
                modes = ["candidate", "ordinary-flow"]
                if case["operation"] in ("repair", "map"):
                    modes.append("gap-erasure")
                for mode in modes:
                    append(invoke(research, mode, [case], repetition))
            groups = [
                [case for case in cases if case["operation"] == "repair" and (
                    case["id"].startswith("relabeled-")
                    or case["id"].split("-")[1] in {"1", "6", "13"})],
                [case for case in cases if case["operation"] == "map"
                 and int(case["id"].split("-")[1]) in {4, 5, 6, 7, 8, 9}],
                [case for case in cases if case["operation"] == "repair-profile"
                 and case["id"].startswith("succinct-balance-")],
            ]
            for group in groups:
                requests = [*group, *group[:2]]
                for mode in ("candidate", "ordinary-flow", "warm-hall-cache"):
                    append(invoke(research, mode, requests, repetition, "warm-repeat"))
        for guard in contents["guards"]:
            child = subprocess.run(
                [sys.executable, "-B", str(Path(research) / "one_round.py"), guard["operation"]],
                input=json.dumps(guard["args"]), text=True, capture_output=True, timeout=8,
            )
            assert child.returncode > 0 and not child.stdout, guard
            append({"guard": guard, "status": "rejected"})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--serve", action="store_true")
    parser.add_argument("research")
    parser.add_argument("packet_or_mode")
    parser.add_argument("output", nargs="?")
    args = parser.parse_args()
    research = str(Path(args.research).resolve())
    if args.serve:
        print(json.dumps(serve(research, args.packet_or_mode, json.load(sys.stdin))))
    else:
        contents = json.loads(Path(args.packet_or_mode).read_text())
        score(research, contents, Path(args.output))


if __name__ == "__main__":
    main()
