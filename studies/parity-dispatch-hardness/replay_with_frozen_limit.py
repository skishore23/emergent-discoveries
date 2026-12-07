"""Enforce the vertex limit before constructing an expanded graph."""
import argparse
import importlib.util
import json
from pathlib import Path

from joint_score import run


def projected_order(case):
    n, edges, threshold = (case[key] for key in ("nodes", "edges", "threshold"))
    m = len(edges)
    if threshold > m:
        return 0
    return n + 2 + 6 * (m + 3 * n * (m + 1) - threshold + 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--candidate", type=Path, default=Path("signed_dispatch.py"))
    parser.add_argument("--packet", type=Path, default=Path("frozen-packet.json"))
    parser.add_argument("--freeze", type=Path, default=Path("freeze-review.json"))
    args = parser.parse_args()
    packet = json.loads(args.packet.read_bytes())
    limit = json.loads(args.freeze.read_bytes())["budget"]["max_expanded_vertices"]
    excluded = [case for case in packet["reductions"] if projected_order(case) > limit]
    included = [case for case in packet["reductions"] if projected_order(case) <= limit]
    spec = importlib.util.spec_from_file_location("signed_dispatch", args.candidate)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    scored = run(module, packet | {"reductions": included})
    assert scored["max_expanded_vertices"] <= limit
    scored["excluded_by_frozen_vertex_limit"] = [
        {"id": case["id"], "vertices": projected_order(case), "limit": limit}
        for case in excluded
    ]
    print(json.dumps(scored, indent=2, sort_keys=True))
