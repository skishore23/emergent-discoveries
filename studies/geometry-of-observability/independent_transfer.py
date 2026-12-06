"""Replay sealed native-domain inputs through the frozen shared frontier."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

from independent_native import minimum_by_native_enumeration, native_problem


def circuit_tree(labels):
    if len(labels) == 1:
        return labels[0]
    middle = len(labels) // 2
    return [circuit_tree(labels[:middle]), circuit_tree(labels[middle:])]


def encode(group, row, ids):
    if group == "tree_base_change":
        return {"domain": "tree", "trees": [row["left"], row["right"]]}
    by_label = {label: i for i, label in enumerate(ids)}
    ordered = sorted(ids)
    return {
        "domain": "circuit",
        "trees": [circuit_tree(ids), circuit_tree(ids[::-1])],
        "modulus": row["modulus"],
        "coefficients": [
            [row[f"{side}_coeff"][by_label[label]] for label in ordered]
            for side in ("left", "right")
        ],
        "accepts": [row["left_accept"], row["right_accept"]],
    }


def verify_answer(answer, expected_cost, ids, observe):
    if expected_cost is None:
        assert answer is None
        return {"cost": None, "witness": None, "values": None}
    cost, witness = answer
    assert cost == expected_cost == len(witness) == len(set(witness))
    assert set(witness) <= set(ids)
    values = list(observe(set(witness)))
    assert values[0] != values[1]
    return {"cost": cost, "witness": witness, "values": values}


def run(fixtures, frontier):
    results = []
    for group, cases in fixtures.items():
        for row in cases:
            ids, observe = native_problem(group, row)
            reference = minimum_by_native_enumeration(ids, observe)
            case = encode(group, row, ids)
            schedules = []
            for order in (sorted(ids), sorted(ids, reverse=True)):
                program = frontier.compile_pair(case | {"order": order})
                n = len(program.events)
                initial = frontier.initial(program)
                first = frontier.advance(program, initial, n // 3)
                second = frontier.advance(program, first, 2 * n // 3)
                committed = frontier.advance(program, second, n)
                direct = frontier.advance(program, initial, n)
                assert committed.rows == direct.rows
                answer = frontier.finish(program, committed)
                verified = verify_answer(answer, reference["cost"], ids, observe)
                schedules.append(
                    verified
                    | {
                        "order": order,
                        "events": n,
                        "peak_live_width": max(len(e.after) for e in program.events),
                        "same_state_after_three_segments": True,
                    }
                )
            results.append(
                {
                    "domain": group,
                    "name": row["name"],
                    "reference": reference,
                    "schedules": schedules,
                }
            )
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("digest")
    args = parser.parse_args()
    sys.path.insert(0, str(args.candidate.resolve()))
    import frontier

    payload = args.fixtures.read_bytes()
    assert hashlib.sha256(payload).hexdigest() == args.digest
    observations = run(json.loads(payload), frontier)
    print(json.dumps({"fixture_sha256": args.digest, "cases": observations}, indent=2))
