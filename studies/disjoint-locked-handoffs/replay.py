"""Deterministic local development and replay driver."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from resource import RLIMIT_CPU, RUSAGE_SELF, getrusage, setrlimit
import signal
from time import monotonic_ns, process_time_ns

from return_lift import (
    LimitReached, OutsideGuard, check, fragment_control, named_control, solve,
)


def combine(case_id, group, k, specs):
    positions = []
    locks = []
    for circuit, (m, counts) in enumerate(specs):
        n = len(counts)
        names = [[f"C{circuit}.{i}.slot{j}" for j in range(m)] for i in range(n)]
        for i, count in enumerate(counts):
            following = (i + 1) % n
            positions.append({
                "id": f"C{circuit}.{i}", "checkpoint": i % k,
                "next": f"C{circuit}.{following}", "names": names[i],
            })
            locks.extend((names[i][j], names[following][m - 1 - j]) for j in range(count))
    return {"id": case_id, "group": group, "checkpoints": k,
            "positions": positions, "locks": locks}


def boundary():
    fixture = combine("long-fragment-even", "outside-guard", 10, [(2, [0] * 10)])
    slots = [row["names"] for row in fixture["positions"]]
    fixture["locks"] = [(slots[i][0], slots[(i + 1) % 10][i % 2]) for i in range(10)]
    fixture["outside_guard"] = True
    fixture["expected_native_score"] = 0
    return fixture


def development():
    cases = [
        combine("pentagon", "odd-excess", 5, [(2, [1] * 5)]),
        combine("partial-pentagon", "odd-excess", 5, [(4, [2, 2, 2, 2, 1])]),
        combine("seven", "odd-excess", 7, [(3, [1, 2, 1, 2, 1, 2, 1])]),
        combine("nine-mixed", "odd-excess", 9, [(5, [2, 3, 2, 3, 2, 3, 2, 3, 2])]),
        combine("positive-subcritical", "odd-subcritical", 5, [(3, [1] * 5)]),
        combine("broken-odd", "odd-subcritical", 7, [(4, [1, 2, 0, 3, 1, 1, 2])]),
        combine("odd-tight", "odd-subcritical", 5, [(3, [1, 1, 1, 2, 1])]),
        combine("even", "even", 6, [(3, [1, 2] * 3)]),
        combine("even-fully-locked-endpoints", "even", 6, [(2, [1] * 6)]),
        combine("two-state-monodromy", "even", 3, [(2, [1] * 6)]),
        combine("several-deadlines", "multiple", 3,
                [(3, [1, 2, 1]), (2, [1] * 6), (1, [0] * 9)]),
        combine("empty", "empty", 3, [(0, [0] * 3)]),
        combine("large-excess", "expanded", 7, [(12, [6] * 7)]),
        combine("large-even", "expanded", 8, [(12, [4, 7, 5, 6, 2, 8, 3, 1])]),
        boundary(),
    ]
    original = cases[1]
    rename = {name: f"named-{i:03}"
              for i, name in enumerate(reversed(
                  [name for row in original["positions"] for name in row["names"]]))}
    cases.append({
        **original, "id": "rename-and-reorder", "group": "relabel-seam",
        "positions": [
            {**row, "names": [rename[name] for name in reversed(row["names"])]}
            for row in reversed(original["positions"])
        ],
        "locks": [(rename[a], rename[b]) for a, b in reversed(original["locks"])],
    })
    return cases


def binary_regression():
    # Two identity layers followed by an odd preferred flip. The numbers
    # represent the four original names (0a, 0b, 1a, 1b) respectively.
    tables = []
    for seam in ((2, 3, 0, 1), (2, 3, 1, 0)):
        layers = [(0, 1, 2, 3), (0, 1, 2, 3), seam]
        tables.append([sorted((s // 2, t // 2) for s, t in enumerate(layer))
                       for layer in layers])
        assert all(s != t for s, t in enumerate(seam))
    assert tables[0] == tables[1]
    seam = (2, 3, 1, 0)
    orbit = [0]
    while seam[orbit[-1]] != 0:
        orbit.append(seam[orbit[-1]])
    assert orbit == [0, 2, 1, 3]
    return {"same_count_tables": True, "fixed": 0, "named_orbit": orbit}


def mutations(fixture, witness):
    variants = [{**witness, "score": witness["score"] + 1}]
    if witness["successors"]:
        source = next(iter(witness["successors"]))
        variants.append({**witness, "successors": {
            a: b for a, b in witness["successors"].items() if a != source}})
    first = witness["circuits"][0]
    variants.append({**witness, "circuits": [
        {**first, "short": first["short"] + 1}, *witness["circuits"][1:]
    ]})
    if fixture["locks"]:
        source, target = fixture["locks"][0]
        mapping = dict(witness["successors"])
        successor_names = next(row["names"] for row in fixture["positions"] if target in row["names"])
        different = next((name for name in successor_names if name != target), None)
        if different is not None:
            other = next(name for name in mapping if mapping[name] == different)
            mapping[source], mapping[other] = mapping[other], mapping[source]
            variants.append({**witness, "successors": mapping})
    for variant in variants:
        try:
            check(fixture, variant)
        except ValueError:
            continue
        raise AssertionError("checker accepted a deliberately corrupted result")
    return len(variants)


def run_case(fixture):
    report = {"id": fixture["id"], "group": fixture["group"]}
    outside = fixture.get("outside_guard", False)
    try:
        witness = solve(fixture)
    except OutsideGuard:
        if not outside:
            raise
        report["candidate"] = "OUTSIDE_GUARD"
        expected = fixture["expected_native_score"]
    else:
        if outside:
            raise AssertionError("the solver admitted the excluded boundary")
        start = process_time_ns()
        report["native_replay"] = check(fixture, witness)
        report["replay_cpu_ns"] = process_time_ns() - start
        report["mutations_rejected"] = mutations(fixture, witness)
        report["candidate"] = witness
        expected = witness["score"]
    for name, control in (("named", named_control), ("fragment", fragment_control)):
        start = process_time_ns()
        try:
            result = control(fixture)
        except LimitReached as issue:
            report[name] = {"status": "UNKNOWN_RESOURCE_CAP", "reason": str(issue),
                            "cpu_ns": process_time_ns() - start}
            continue
        check_started = process_time_ns()
        checked = check(fixture, result, require_profile=False)
        if checked["score"] != expected:
            raise AssertionError(f"{name} disagrees on {fixture['id']}")
        report[name] = {
            "status": "EXACT_AGREEMENT", "result": result,
            "work_cpu_ns": check_started - start,
            "check_cpu_ns": process_time_ns() - check_started,
        }
    if outside and not any(report[name]["status"] == "EXACT_AGREEMENT"
                           for name in ("named", "fragment")):
        raise AssertionError("excluded boundary requires an exact ordinary witness")
    return report


def run(fixtures):
    if len(fixtures) > 128 or len({fixture["id"] for fixture in fixtures}) != len(fixtures):
        raise ValueError("fixture count or identity cap")
    started = monotonic_ns()
    cpu = process_time_ns()
    cases = []
    for fixture in fixtures:
        try:
            cases.append(run_case(fixture))
        except AssertionError as issue:
            cases.append({"id": fixture["id"], "group": fixture["group"],
                          "status": "FALSIFIED", "reason": str(issue)})
        except (ValueError, KeyError, TypeError) as issue:
            cases.append({"id": fixture["id"], "group": fixture["group"],
                          "status": "INPUT_OR_REPLAY_ERROR", "reason": str(issue)})
        if getrusage(RUSAGE_SELF).ru_maxrss > 256 * 1024 ** 2:
            raise RuntimeError("resident memory cap")

    status = "REPLAYED" if all("status" not in case for case in cases) else "PARTIAL_FAILURE"
    return {"status": status, "cases": cases, "binary_regression": binary_regression(),
            "wall_ns": monotonic_ns() - started, "cpu_ns": process_time_ns() - cpu,
            "peak_rss_bytes": getrusage(RUSAGE_SELF).ru_maxrss}


def wall_timeout(*_):
    raise TimeoutError("wall cap")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--input", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    setrlimit(RLIMIT_CPU, (120, 120))
    signal.signal(signal.SIGALRM, wall_timeout)
    signal.alarm(180)
    if args.input:
        if args.input.stat().st_size > 512 * 1024:
            raise ValueError("fixture file size cap")
        raw = args.input.read_bytes()
        fixture_data = json.loads(raw)
        fixtures = fixture_data["fixtures"] if isinstance(fixture_data, dict) else fixture_data
    else:
        fixtures = development()
        raw = json.dumps(fixtures, sort_keys=True).encode()
    report = run(fixtures)
    report["input_sha256"] = sha256(raw).hexdigest()
    report["source_sha256"] = {
        path.name: sha256(path.read_bytes()).hexdigest()
        for path in (Path(__file__), Path(__file__).with_name("return_lift.py"))
    }
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    signal.alarm(0)


if __name__ == "__main__":
    main()
