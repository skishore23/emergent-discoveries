"""Verify objective-specific pruning on sealed cases and a fixed-width family."""

import argparse
import hashlib
import json
import sys
from pathlib import Path
from types import SimpleNamespace

from independent_separation import build
from independent_transfer import run


def scan(k, frontier, refined):
    program = frontier.compile_pair(build(k))
    full, compact = [], []
    end = len(program.events)
    complete = frontier.advance(program, frontier.initial(program), end, trace=full)
    pruned = refined.advance_refined(program, frontier.initial(program), end, trace=compact)
    witness = frontier.finish(program, complete)
    assert witness == frontier.finish(program, pruned)
    assert pruned.rows == refined.two_offsets(complete).rows
    return {
        "labels": 8 * k,
        "compiled_width": max(width for width, _, _ in full),
        "peak_full": max(rows for _, rows, _ in full),
        "peak_pruned": max(rows for _, rows, _ in compact),
        "peak_pruned_transient": max(rows for _, _, rows in compact),
        "sum_full_rows": sum(rows for _, rows, _ in full),
        "sum_pruned_rows": sum(rows for _, rows, _ in compact),
        "witness": witness,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("digest")
    args = parser.parse_args()
    sys.path.insert(0, str(args.candidate.resolve()))
    import frontier
    import refined

    raw = args.fixtures.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == args.digest
    fixtures = json.loads(raw)
    adapter = SimpleNamespace(
        compile_pair=frontier.compile_pair,
        advance=refined.advance_refined,
        initial=frontier.initial,
        finish=frontier.finish,
    )
    ordinary = run(fixtures, frontier)
    actual = run(fixtures, adapter)
    assert actual == ordinary
    across = [scan(k, frontier, refined) for k in (3, 5, 8)]
    print(
        json.dumps(
            {"fixture_sha256": args.digest, "matched_cases": actual, "fixed_width_family": across},
            indent=2,
        )
    )
