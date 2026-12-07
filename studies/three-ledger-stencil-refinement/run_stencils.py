"""Replay grouped source stencils with equal-information exact controls."""
from argparse import ArgumentParser
import json
from pathlib import Path
from time import perf_counter_ns

from cycle_reduce import OutOfGuard, ReducedStencil
from native_compare import WarmNative, all_pairs, exact_equalities, scale_factor
from native_verify import AXES, replay, validate_source
from stencil import layer_intervals, valid_scale


def elapsed(operation, *args):
    start = perf_counter_ns()
    value = operation(*args)
    return value, perf_counter_ns() - start


def run_case(case):
    source = case["stencil"]
    validate_source(source)
    scales = case["scales"]
    if not 1 <= len(scales) <= 32 or len(set(scales)) != len(scales):
        raise ValueError("invalid scale list")
    if any(not valid_scale(q) for q in scales):
        raise ValueError("invalid scale")
    timings = {}
    pairs, timings["pair_flow_and_replay"] = elapsed(all_pairs, source)
    exact, timings["native_elimination"] = elapsed(exact_equalities, source)
    native_status, values = exact
    factor = scale_factor(values) if native_status == "unique" else None
    try:
        reduced, timings["cycle_preparation"] = elapsed(ReducedStencil, source)
    except OutOfGuard:
        reduced = None
    if reduced is not None and (reduced.status != native_status or reduced.factor != factor):
        raise AssertionError("native and cycle equalities disagree")
    if "factor" in case and case["factor"] != factor:
        raise AssertionError("registered factor disagrees with native equalities")
    if factor is not None and any(witness is None for witness in pairs.values()):
        raise AssertionError("a real-feasible stencil has an infeasible pair")
    if "pair_feasible" in case:
        if [witness is not None for witness in pairs.values()] != case["pair_feasible"]:
            raise AssertionError("pair witnesses disagree with registered verdicts")
    native, timings["native_smt_construction"] = elapsed(WarmNative, source)
    answers = []
    for i, q in enumerate(scales):
        direct, native_ns = elapsed(native.query, q)
        residual = None
        reduced_ns = None
        if reduced is not None:
            residual, reduced_ns = elapsed(reduced.query, q)
            if (direct is None) != (residual is None):
                raise AssertionError("direct and cycle scale verdicts disagree")
        if native_status == "unique" and (direct is not None) != (q % factor == 0):
            raise AssertionError("unique denominator disagrees with integer feasibility")
        if native_status in ("inconsistent", "outside_box") and direct is not None:
            raise AssertionError("impossible real equalities gave an integer model")
        if "feasible" in case and case["feasible"][i] != (direct is not None):
            raise AssertionError("registered scale prediction disagrees with integer feasibility")
        intervals = None
        if direct is not None:
            if values is not None and any(direct[name] != q * value
                                          for name, value in values.items()):
                raise AssertionError("unique native coordinates disagree")
            if values is not None and reduced is not None and residual != direct:
                raise AssertionError("cycle lift disagrees with unique native coordinates")
            intervals = layer_intervals(direct)
            _, validation_ns = elapsed(replay, source, q, direct, AXES, intervals)
            native_ns += validation_ns
        answers.append({"q": q, "feasible": direct is not None,
                        "counts": direct, "intervals": intervals,
                        "cycle_counts": residual, "native_ns": native_ns,
                        "cycle_ns": reduced_ns})
    return {
        "id": case["id"], "cell_count": len(source["cells"]),
        "ledger_sizes": {axis: len(source[axis]) for axis in AXES},
        "native_status": native_status, "factor": factor,
        "rational_counts": ({name: str(value) for name, value in values.items()}
                            if values is not None else None),
        "cycle_status": reduced.status if reduced is not None else "out_of_guard",
        "pair_witnesses": pairs, "answers": answers, "preparation_ns": timings,
    }


def run_packet(packet):
    groups = packet["groups"]
    if not 1 <= len(groups) <= 64:
        raise ValueError("group count limit")
    group_ids = set()
    case_ids = set()
    results = []
    for group in groups:
        if group["id"] in group_ids or not 1 <= len(group["cases"]) <= 32:
            raise ValueError("invalid group")
        group_ids.add(group["id"])
        checked = []
        for case in group["cases"]:
            if case["id"] in case_ids:
                raise ValueError("duplicate case ID")
            case_ids.add(case["id"])
            checked.append(run_case(case))
        results.append({"id": group["id"], "cases": checked})
    return {"groups": results}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    payload = args.packet.read_bytes()
    if len(payload) > 4_000_000:
        raise ValueError("packet size limit")
    result = run_packet(json.loads(payload))
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()

