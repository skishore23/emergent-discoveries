"""Exact raw sharpness checks for the mark-count bound."""

from fractions import Fraction as F
from pathlib import Path
from time import perf_counter, process_time
import json

from fixtures import literal
from independent import PhaseChecker
from native import compile_instance, merge_obstructions, prime_supports, project

ROOT = Path(__file__).resolve().parent
MARK_COUNTS = (2, 3, 4, 5)
SEED = 73481


def series(marks):
    vertices = [f"v{i}" for i in range(marks-1)]
    marked = set(zip(vertices, vertices[1:]))
    arcs = {("a", vertices[0]), (vertices[-1], "b"), *marked}
    return literal(arcs, dict.fromkeys(vertices, F(1)), SEED+marks, marked)[0]


def verify_series(data, marks):
    # A marked native table disallows exactly one of the nine phase pairs.
    assert sum(len(bad) == 1 for _, _, bad in data["conflicts"]) == marks
    owners, graph = compile_instance(data)
    projected = project(owners, graph)
    original, _ = prime_supports(owners, projected)
    assert not original
    obstructions, _ = merge_obstructions(owners, projected, original)
    full = (1 << len(owners))-1
    assert obstructions == {full: full}
    counterexamples, checks = [], 0
    native = PhaseChecker(data)
    for mask in range(full+1):
        merged = {v for k, v in enumerate(owners) if mask >> k & 1}
        quotiented = {"cap": data["cap"], "conflicts": data["conflicts"],
                      "variables": [{**v, "allowed": [0, 2]} if v["id"] in merged else v
                                    for v in data["variables"]]}
        candidate = PhaseChecker(quotiented)
        for kept in range(full+1):
            deleted = {v for k, v in enumerate(owners) if not (kept >> k & 1)}
            phase = native.solve(deleted)
            assert phase is not None and native.validate(phase, deleted)
            reconstructed = candidate.solve(deleted)
            if reconstructed is None:
                counterexamples.append({"merged": sorted(merged),
                                        "retained": sorted(set(owners)-deleted),
                                        "native_phases": phase})
            checks += 1
    assert len(counterexamples) == 1 and counterexamples[0]["merged"] == list(owners)
    assert counterexamples[0]["retained"] == list(owners)
    return {"marks": marks, "owners": len(owners), "original_tokens": len(data["variables"]),
            "checked_combinations": checks, "minimal_obstruction_size": marks - 1,
            "counterexample": counterexamples[0]}


if __name__ == "__main__":
    import sys
    directory = Path(sys.argv[2])
    if sys.argv[1] == "freeze":
        directory.mkdir(exist_ok=False)
        for m in MARK_COUNTS:
            (directory / f"series-{m}.json").write_text(json.dumps(series(m), sort_keys=True)+"\n")
    elif sys.argv[1] == "verify":
        wall, cpu = perf_counter(), process_time()
        result = [verify_series(json.loads((directory / f"series-{m}.json").read_text()), m)
                  for m in MARK_COUNTS]
        print(json.dumps({"cases": result, "wall_s": perf_counter()-wall,
                          "cpu_s": process_time()-cpu}, sort_keys=True))
    else:
        raise ValueError(sys.argv[1])
