"""Frozen grouped comparison and full original witness replay."""
import json
import resource
import signal
import subprocess
import sys
from copy import deepcopy
from itertools import product
from pathlib import Path
from time import perf_counter

from cases import UNKNOWN, development, frontier, transfer
from model import expand
from verifier import exhaustive, oriented, verify_result


ROOT = Path(__file__).resolve().parent
METHODS = ("candidate", "z3", "bdd")
CASE_SECONDS = 20
PHASE_CPU = 180
PHASE_WALL = 240
RSS_BYTES = 512 * 1024 * 1024
MAX_INPUT_BYTES = 1_000_000


def native_case(raw, instance):
    """Reconstruct expected native names directly from the task declarations."""
    expected = {}
    junctions = raw["junctions"]
    for i, stage in enumerate(raw["stages"]):
        for route in stage:
            links = route["links"]
            for j, link in enumerate(links):
                p = route["name"] + "/" + str(j)
                left = junctions[i] if j == 0 else route["name"] + "/" + str(j - 1) + "/next"
                right = junctions[i + 1] if j == len(links) - 1 else p + "/next"
                if link is None:
                    expected[p + "/fixed"] = (left, right, None)
                else:
                    expected[p + "/in"] = (left, p + "/a", None)
                    expected[p + "/compare"] = (p + "/a", p + "/b", tuple(link))
                    expected[p + "/out"] = (p + "/b", right, None)
    expected["system/return"] = (junctions[-1], junctions[0], None)
    actual = {r.name: (r.tail, r.head, r.literal) for r in instance.records}
    assert len(actual) == len(instance.records) and actual == expected
    assert set(instance.vertices) == {v for u, w, _ in expected.values() for v in (u, w)}
    assert len(instance.vertices) == len(set(instance.vertices))


def rank(matrix, prime):
    entries = [list(row) for row in matrix]
    pivots = 0
    for column in range(len(entries[0])):
        pivot = next((i for i in range(pivots, len(entries)) if entries[i][column] % prime), None)
        if pivot is None:
            continue
        entries[pivots], entries[pivot] = entries[pivot], entries[pivots]
        row = entries[pivots]
        unit = pow(row[column], -1, prime)
        for other in entries[pivots + 1:]:
            scale = other[column] * unit % prime
            if scale:
                other[column:] = [(a - scale * b) % prime for a, b in zip(other[column:], row[column:])]
        pivots += 1
    return pivots


def continuation(width):
    raw = frontier(width)
    instance = expand(raw)
    native_case(raw, instance)
    native = {edge.name: edge for edge in instance.records}
    subsets = list(product((0, 1), repeat=width))
    matrix = []
    witnesses = []
    for prefix in subsets:
        row = []
        for suffix in subsets:
            selected = [stage[0 if select else 1]["name"]
                        for stage, select in zip(raw["stages"], prefix + suffix)]
            names = [f"{route}/0/{kind}" for route, select in zip(selected, prefix + suffix)
                     for kind in (("in", "compare", "out") if select else ("fixed",))]
            names.append("system/return")
            forced = {}
            conflict = None
            valid_chain = [(native[name].tail, native[name].head) for name in names]
            assert all(valid_chain[i - 1][1] == u for i, (u, _) in enumerate(valid_chain))
            for name in names:
                literal = native[name].literal
                if literal is None:
                    continue
                g, bit = literal
                if g in forced and native[forced[g]].literal[1] != bit:
                    conflict = [forced[g], name]
                    break
                forced[g] = name
            row.append(int(conflict is None))
            expected = all(not (a and b) for a, b in zip(prefix, suffix))
            assert expected == (conflict is None)
            if conflict is None:
                setting = dict(instance.baseline)
                setting.update(native[name].literal for name in forced.values())
                distance = sum(setting[g] != v for g, v in instance.baseline.items())
                verify_result(instance, {"minimum": distance, "setting": setting, "cycle": names,
                                         "within_budget": distance <= instance.budget})
                witnesses.append({"setting": setting, "cycle": names})
            else:
                a, b = (native[name].literal for name in conflict)
                assert a[0] == b[0] and a[1] != b[1]
                witnesses.append({"conflict": conflict})
        matrix.append(row)
    ranks = {str(p): rank(matrix, p) for p in (2, 3)}
    assert len({tuple(row) for row in matrix}) == len(subsets) == ranks["2"] == ranks["3"]
    return {"width": width, "matrix": matrix, "ranks": ranks, "witnesses_row_major": witnesses, "input": raw}


def archived_return():
    """Reconstruct the two named permutations in the protected erratum."""
    slots = ["A0", "A1", "B0", "B1"]
    first = dict(zip(slots, slots))
    third_links = [
        dict(zip(slots, ["B0", "B1", "A0", "A1"])),
        dict(zip(slots, ["B0", "B1", "A1", "A0"])),
    ]
    replay = []
    for last in third_links:
        remaining = set(slots)
        cycles = []
        while remaining:
            start = at = min(remaining)
            cycle = []
            while at in remaining:
                remaining.remove(at)
                cycle.append(at)
                at = last[first[first[at]]]
            assert at == start
            cycles.append(cycle)
        tables = []
        for link in (first, first, last):
            tables.append([[sum(u[0] == a and v[0] == b for u, v in link.items())
                            for b in "AB"] for a in "AB"])
        assert tables == [[[2, 0], [0, 2]], [[2, 0], [0, 2]], [[0, 2], [2, 0]]]
        replay.append({"layers": [first, first, last], "tables": tables, "cycles": cycles,
                       "fixed": sum(len(c) == 1 for c in cycles)})
    assert [sorted(map(len, r["cycles"])) for r in replay] == [[2, 2], [4]]
    return replay


def guard_checks():
    base = frontier(1)
    corruptions = {}
    wrong = deepcopy(base)
    wrong["stages"][1][0]["links"][0][1] = 1
    corruptions["same_polarity"] = wrong
    wrong = deepcopy(base)
    wrong["stages"][0][1]["links"] = [["x0", 0]]
    corruptions["third_occurrence"] = wrong
    wrong = deepcopy(base)
    wrong["stages"][1][0]["name"] = wrong["stages"][0][0]["name"]
    corruptions["duplicate_route"] = wrong
    wrong = deepcopy(base)
    wrong["junctions"][1] = wrong["junctions"][0]
    corruptions["duplicate_junction"] = wrong
    wrong = deepcopy(base)
    wrong["baseline"]["unused"] = 0
    corruptions["unused_control"] = wrong
    wrong = deepcopy(base)
    wrong["budget"] = 2
    corruptions["invalid_budget"] = wrong
    wrong = deepcopy(base)
    wrong["extra_record"] = ["J1", "J0"]
    corruptions["unrecognized_native_record"] = wrong
    rejected = {}
    for name, raw in corruptions.items():
        try:
            expand(raw)
        except ValueError as exc:
            rejected[name] = {"reason": str(exc), "input": raw}
        else:
            raise AssertionError(f"Guard accepted {name}")
    return rejected


def run_method(method, raw):
    data = json.dumps({"instance": raw})
    assert len(data.encode()) <= MAX_INPUT_BYTES
    began = perf_counter()
    try:
        process = subprocess.run([sys.executable, "-B", str(ROOT / "solve.py"), method], text=True,
                                 input=data, capture_output=True, timeout=CASE_SECONDS, check=False)
    except subprocess.TimeoutExpired:
        return {"status": "unresolved", "reason": "wall limit", "cpu": CASE_SECONDS}
    if process.returncode == -signal.SIGXCPU:
        return {"status": "unresolved", "reason": "CPU limit", "cpu": CASE_SECONDS}
    if process.returncode:
        return {"status": "source_failure", "returncode": process.returncode,
                "stderr": process.stderr, "cpu": CASE_SECONDS}
    run = json.loads(process.stdout)
    run["wall"] = perf_counter() - began
    if run["rss_bytes"] > RSS_BYTES:
        run["status"] = "unresolved"
        run["reason"] = "resident memory limit"
    return run


def main():
    resource.setrlimit(resource.RLIMIT_CPU, (179, 180))
    phase = sys.argv[1]
    path = Path(sys.argv[2])
    fixtures = development() if phase == "development" else transfer(int(sys.argv[3]))
    started = perf_counter()
    spent = 0
    result = {"phase": phase, "cases": [], "discrepancies": []}
    if phase == "development":
        result["continuation"] = [continuation(w) for w in (1, 3, 5)]
        result["archived_named_returns"] = archived_return()
        result["guard_rejections"] = guard_checks()
    for name, group, raw, expectation in fixtures:
        instance = expand(raw)
        native_case(raw, instance)
        row = {"name": name, "group": group, "input": raw, "frontier_width": instance.width,
               "expected": expectation, "methods": {}}
        result["cases"].append(row)
        if len(instance.baseline) <= 12:
            oracle, table, safe = exhaustive(instance)
            row["oracle"] = {"minimum": oracle, "failure_by_setting": table, "safe_orders": safe}
            if expectation != UNKNOWN and oracle != expectation:
                result["discrepancies"].append([name, "development expectation", expectation, oracle])
            expectation = oracle
        for method in METHODS:
            usage = resource.getrusage(resource.RUSAGE_SELF)
            if spent + usage.ru_utime + usage.ru_stime + CASE_SECONDS > PHASE_CPU or perf_counter() - started + CASE_SECONDS > PHASE_WALL:
                row["methods"][method] = {"status": "unresolved", "reason": "phase budget"}
                continue
            run = run_method(method, raw)
            row["methods"][method] = run
            spent += run["cpu"]
            if run.get("status") or run["result"].get("status"):
                continue
            answer = run["result"]
            try:
                verify_result(instance, answer)
                if expectation != UNKNOWN:
                    assert answer["minimum"] == expectation
            except (AssertionError, KeyError, TypeError) as exc:
                result["discrepancies"].append([name, method, expectation, repr(exc)])
        values = {run["result"]["minimum"] for run in row["methods"].values()
                  if not run.get("status") and not run["result"].get("status")}
        if len(values) > 1:
            result["discrepancies"].append([name, "exact control disagreement", list(values)])
        path.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    usage = resource.getrusage(resource.RUSAGE_SELF)
    result["resources"] = {"children_cpu_seconds": spent, "wall_seconds": perf_counter() - started,
                           "parent_cpu_seconds": usage.ru_utime + usage.ru_stime,
                           "max_child_rss_bytes": max(run.get("rss_bytes", 0) for row in result["cases"]
                                                     for run in row["methods"].values())}
    path.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({"phase": phase, "cases": len(result["cases"]),
                      "discrepancies": result["discrepancies"], **result["resources"]}))
    if result["discrepancies"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
