"""Check the claimed fixed-width separation against original tree cut costs."""

import argparse
import json
import sys
from pathlib import Path

from independent_native import terminal_cut


def chain(parts):
    result = parts[0]
    for part in parts[1:]:
        result = [result, part]
    return result


def build(k):
    quartets = [list(range(4 * i, 4 * i + 4)) for i in range(2 * k)]
    first = chain([[[a, b], [c, d]] for a, b, c, d in quartets])
    second = chain([[[a, c], [b, d]] for a, b, c, d in quartets])
    return {"domain": "tree", "trees": [first, second]}


def choose(start, stop, desired):
    default = (0, 3)
    signed = (0, 1) if desired < 0 else (0, 2)
    return {
        4 * (start + i) + label
        for i in range(stop - start)
        for label in (signed if i < abs(desired) else default)
    }


def compare(k, frontier):
    case = build(k)
    first, second = case["trees"]
    program = frontier.compile_pair(case)
    seam = next(i for i, e in enumerate(program.events) if e.label == 4 * k)
    prefix = frontier.advance(program, frontier.initial(program), seam)
    drifts = sorted(delta for (live, delta) in prefix.rows if live == (0, 0))
    assert drifts == list(range(-k, k + 1))
    checks = 0
    for wanted in drifts:
        tail = choose(k, 2 * k, -wanted)
        for initial in drifts:
            support = choose(0, k, initial) | tail
            values = terminal_cut(first, support), terminal_cut(second, support)
            assert values[0] - values[1] == initial - wanted
            checks += 1
    return {
        "quartets_per_half": k,
        "labels": 8 * k,
        "live_width": max(len(e.after) for e in program.events),
        "pairwise_distinguishable_offsets_at_neutral_seam": len(drifts),
        "native_pair_checks": checks,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.candidate.resolve()))
    import frontier

    print(json.dumps([compare(k, frontier) for k in (3, 5, 8)], indent=2))
