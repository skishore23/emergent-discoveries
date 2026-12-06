"""Check the separating family and both exact search variants from a fresh checkout."""

import json
from pathlib import Path
from types import SimpleNamespace

import frontier
import refined
from independent_native import (
    circuit_output,
    minimum_by_native_enumeration,
    terminal_cut,
)
from independent_refinement import scan
from independent_separation import build, compare
from independent_transfer import run, verify_answer

ROOT = Path(__file__).resolve().parent


def native(case, labels, selected):
    if case["domain"] == "tree":
        return tuple(terminal_cut(tree, selected) for tree in case["trees"])
    return tuple(
        circuit_output(
            selected, sorted(labels), coefficients, case["modulus"], accepted
        )
        for coefficients, accepted in zip(
            case["coefficients"], case["accepts"], strict=True
        )
    )


def development_case(case):
    program = frontier.compile_pair(case)
    full = pruned = frontier.initial(program)
    for end in range(1, len(program.events) + 1):
        full = frontier.advance(program, full, end)
        pruned = refined.advance_refined(program, pruned, end)
        assert pruned.rows == refined.two_offsets(full).rows
    answer = frontier.finish(program, full)
    assert answer == frontier.finish(program, pruned)

    def observe(selected):
        return native(case, program.labels, selected)

    reference = minimum_by_native_enumeration(sorted(program.labels), observe)
    return {
        "name": case["name"],
        **verify_answer(answer, reference["cost"], program.labels, observe),
    }


def check_false_equality(case):
    program = frontier.compile_pair(case)
    seam = next(i for i, event in enumerate(program.events) if event.label == 4)
    prefix = frontier.advance(program, frontier.initial(program), seam)
    first_by_live = {}
    for (live, offset), rank in sorted(prefix.rows.items(), key=lambda row: row[1]):
        first_by_live.setdefault(live, (offset, rank))
    erased = frontier.Frontier(
        program,
        seam,
        {(live, offset): rank for live, (offset, rank) in first_by_live.items()},
    )
    assert (
        frontier.finish(program, frontier.advance(program, erased, len(program.events)))
        is None
    )
    assert refined.solve(case) == (2, [0, 1])
    assert native(case, program.labels, {0, 1}) == (1, 2)
    assert native(case, program.labels, {0, 3}) == (2, 2)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    expected = json.loads((ROOT / "expected.json").read_text())
    development = json.loads((ROOT / "development-fixtures.json").read_text())
    assert [development_case(case) for case in development] == expected["development"]
    check_false_equality(
        next(case for case in development if case["name"] == "drift-seam")
    )

    independent = json.loads((ROOT / "independent-fixtures.json").read_text())
    adapter = SimpleNamespace(
        compile_pair=frontier.compile_pair,
        advance=refined.advance_refined,
        initial=frontier.initial,
        finish=frontier.finish,
    )
    assert (
        run(independent, frontier)
        == run(independent, adapter)
        == expected["independent"]
    )

    checks = [compare(k, frontier) for k in (3, 5, 8)]
    assert checks == expected["pointwise_separation"]
    scans = [scan(k, frontier, refined) for k in (3, 5, 8)]
    for row, k in zip(scans, (3, 5, 8), strict=True):
        case = build(k)
        labels = range(8 * k)
        cost, witness = row["witness"]
        assert cost == len(witness) == 2
        for query in [set(), *({label} for label in labels)]:
            left, right = native(case, labels, query)
            assert left == right
        left, right = native(case, labels, set(witness))
        assert left != right
        row["witness"] = [cost, witness]
    assert scans == expected["width_eight"]
    print("PASS: 13 development cases and 7 independent cases across two schedules")
    print("PASS: 459 native cut comparisons and the false-equality counterexample")
    print(
        "64 terminals: 1,424 to 96 peak retained rows, same exact two-terminal witness"
    )


if __name__ == "__main__":
    main()
