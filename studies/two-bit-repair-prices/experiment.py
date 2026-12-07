"""Registered case loading, comparisons, replay, and cost accounting."""
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import resource
import sys
from time import perf_counter_ns, process_time_ns

import candidate
import ordinary
import verifier


def normalize(case):
    n, raw, kind = case["n"], case["edges"], case["kind"]
    if type(n) is not int or not 1 <= n <= 24 or len(raw) > 48:
        raise ValueError("size_guard")
    if kind not in ("current", "phase"):
        raise ValueError("kind_guard")
    if not isinstance(case["id"], str) or not isinstance(case["group"], str):
        raise ValueError("group_guard")
    edges = []
    for name, u, v, tariff in raw:
        if (not isinstance(name, str) or not name or len(name) > 100
                or type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n)):
            raise ValueError("edge_guard")
        if type(tariff) not in (int, str) or len(str(tariff)) > 30:
            raise ValueError("tariff_guard")
        weight = Fraction(tariff)
        if not (weight > 0 and weight.numerator.bit_length() <= 40 and weight.denominator.bit_length() <= 40):
            raise ValueError("tariff_guard")
        edges.append((name, u, v, weight))
    if len({edge[0] for edge in edges}) != len(edges):
        raise ValueError("edge_guard")
    reached = {0}
    for _ in range(n):
        for _, u, v, _ in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    if len(reached) != n:
        raise ValueError("disconnected")
    if kind == "phase":
        pairs = {tuple(sorted((u, v))) for _, u, v, _ in edges}
        if len(pairs) != len(edges) or any(u == v for _, u, v, _ in edges):
            raise ValueError("primal_not_simple")
        if type(case["anchor"]) is not int or not 0 <= case["anchor"] < n:
            raise ValueError("anchor_guard")
        values = case["offsets"]
        if not isinstance(case["rotation"], list) or any(not isinstance(xs, list) or
                any(type(d) is not int for d in xs) for xs in case["rotation"]):
            raise ValueError("malformed_rotation")
        expected = len(edges)
    else:
        values, expected = case["defects"], n
    if len(values) != expected or any(type(s) is not int or not 0 <= s <= 3 for s in values):
        raise ValueError("value_guard")
    if kind == "current" and candidate.total_xor(values):
        raise ValueError("infeasible_total_xor")
    return n, tuple(edges), tuple(values), kind


def named(edges, values):
    return {edge[0]: value for edge, value in zip(edges, values, strict=True)}


def current_case(n, edges, defects):
    return {"kind": "current", "n": n, "edges": [[name, u, v, str(w)] for name,u,v,w in edges],
            "defects": list(defects)}


def semantic_key(case):
    ignored = {"id", "group", "expected", "expected_binary", "expected_guard", "reuse"}
    return json.dumps({k: v for k, v in case.items() if k not in ignored}, sort_keys=True, separators=(",", ":"))


@lru_cache(maxsize=32)
def transform(n, edges, rotation, offsets):
    return candidate.dual(n, edges, [list(cycle) for cycle in rotation], offsets)


@lru_cache(maxsize=32)
def exact_cache(key):
    return ordinary.z3_exact(json.loads(key))


def run(case, cold=True):
    if cold:
        for function in (candidate.metrics, ordinary.floyd, ordinary.elimination_plan, transform, exact_cache):
            function.cache_clear()
    report = {"id": case["id"], "group": case["group"], "reuse": case.get("reuse"), "costs": {}}

    def measure(label, fn, *args):
        wall, cpu = perf_counter_ns(), process_time_ns()
        try:
            return fn(*args)
        finally:
            report["costs"][label] = {"wall_ns": perf_counter_ns() - wall,
                                       "cpu_ns": process_time_ns() - cpu}

    try:
        n, edges, values, kind = measure("parse_and_validate", normalize, case)
        if kind == "phase":
            dn, de, defects = measure("dual_transform", transform, n, edges,
                                      tuple(map(tuple, case["rotation"])), values)
        else:
            dn, de, defects = n, edges, values
        if sum(s != 0 for s in defects) > 10 or dn > 24:
            raise ValueError("defect_or_face_cap")
    except ValueError as error:
        report.update(status="guard", reason=str(error))
        assert case.get("expected_guard") == str(error), report
        if str(error) in ("off_sphere", "malformed_rotation") and case["kind"] == "phase":
            control_cost, control_witness = measure("unguarded_original_phase_z3", ordinary.z3_exact, case)
            assert measure("unguarded_original_verify", verifier.check, case, control_witness) == control_cost
            report.update(original_feasible=True, original_phase_optimum=str(control_cost))
        return report
    assert "expected_guard" not in case
    metric_before = candidate.metrics.cache_info().hits
    measure("prepare_metric", candidate.metrics, dn, de)
    report["metric_reused"] = candidate.metrics.cache_info().hits > metric_before
    current = measure("candidate_solve_and_current_decode", candidate.repair, dn, de, defects)
    repair_case = current_case(dn, de, defects)
    native = named(de, current)
    bill = measure("dual_or_native_current_verify", verifier.check, repair_case, native)
    if kind == "phase":
        phases = measure("original_phase_integration", candidate.integrate, n, edges, values, current, case["anchor"])
        native = {str(i): value for i, value in enumerate(phases)}
        assert measure("original_verify", verifier.check, case, native) == bill
    binary_rows = measure("projection_solve_and_decode", candidate.binary_repairs, dn, de, defects)
    binary = tuple(price for price, support in binary_rows)
    lower, upper = sum(binary) / 2, sum(sorted(binary)[:2])
    assert lower <= bill <= upper
    projection_rows = []
    for character, (price, vector) in enumerate(binary_rows, 1):
        projected = dict(repair_case, defects=[(character & d).bit_count() % 2 for d in defects])
        witness = named(de, vector)
        assert measure(f"projection_{character}_verify", verifier.check, projected, witness, 1) == price
        control_price, control_witness = measure(f"projection_{character}_z3", ordinary.z3_exact, projected, 1)
        assert measure(f"projection_{character}_control_verify", verifier.check, projected, control_witness, 1) == control_price == price
        projection_rows.append({"character": character, "price": str(price), "witness": witness})
    coordinates = [i for _, i in sorted((price, i) for i, price in enumerate(binary))[:2]]
    a, b = coordinates
    coordinate_map = {((x & (a+1)).bit_count() % 2, (x & (b+1)).bit_count() % 2): x for x in range(4)}
    upper_current = named(de, [coordinate_map[pair] for pair in zip(binary_rows[a][1], binary_rows[b][1])])
    upper_cost = measure("upper_constructive_verify", verifier.check, repair_case, upper_current)
    assert upper_cost <= upper

    key = measure("whole_input_cache_key", semantic_key, case)
    hits = exact_cache.cache_info().hits
    control_cost, control = measure("original_z3_or_cache", exact_cache, key)
    report["exact_reused"] = exact_cache.cache_info().hits > hits
    assert measure("original_z3_verify", verifier.check, case, control) == control_cost == bill
    enumeration = measure("original_exhaustive", ordinary.brute, case)
    if enumeration is not None:
        assert measure("original_exhaustive_verify", verifier.check, case, enumeration[1]) == enumeration[0] == bill
    plan_hits = ordinary.elimination_plan.cache_info().hits
    elimination = measure("original_variable_elimination", ordinary.eliminate, case)
    report["elimination_topology_reused"] = ordinary.elimination_plan.cache_info().hits > plan_hits
    if elimination is not None:
        assert measure("original_elimination_verify", verifier.check, case, elimination[1]) == elimination[0] == bill
    steiner = measure("ordinary_three_terminal_steiner", ordinary.three_terminal, dn, de, defects)
    assert steiner is None or steiner == bill
    if "expected" in case:
        assert bill == Fraction(case["expected"])
    if "expected_binary" in case:
        assert binary == tuple(map(Fraction, case["expected_binary"]))
    report.update(status="verified", optimum=str(bill), lower=str(lower), upper=str(upper),
                  unresolved_width=str(upper-lower), witness=native, current=named(de, current),
                  projections=projection_rows, upper_current=upper_current, upper_cost=str(upper_cost),
                  exact_controls={"original_z3": str(control_cost),
                                  "exhaustive": None if enumeration is None else str(enumeration[0]),
                                  "elimination": None if elimination is None else str(elimination[0]),
                                  "steiner": None if steiner is None else str(steiner)})
    return report


def main(input_path, output_path):
    start = perf_counter_ns()
    blob = Path(input_path).read_bytes()
    if len(blob) > 300000:
        raise ValueError("input byte cap")
    data = json.loads(blob)
    cases = data["cases"]
    if not 1 <= len(cases) <= 80 or len({c["id"] for c in cases}) != len(cases):
        raise ValueError("case count or duplicate ID")
    load_ns = perf_counter_ns() - start
    failures, cold, warm = [], [], []
    for label, target in (("cold", cold), ("warm", warm)):
        if label == "warm":
            for function in (candidate.metrics, ordinary.floyd, ordinary.elimination_plan, transform, exact_cache):
                function.cache_clear()
        for case in cases:
            try:
                target.append(run(case, cold=label == "cold"))
            except Exception as error:
                failures.append({"run": label, "id": case["id"], "error": repr(error)})
                target.append({"id": case["id"], "group": case["group"], "status": "failed"})
    report = {"input_bytes": len(blob), "load_ns": load_ns, "wall_ns": perf_counter_ns() - start,
              "process_peak_rss_bytes": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
              "cold": cold, "warm": warm, "failures": failures}
    Path(output_path).write_text(json.dumps(report, indent=2) + "\n")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
