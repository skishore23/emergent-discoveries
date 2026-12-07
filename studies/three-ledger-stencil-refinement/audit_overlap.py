"""Post-release audit for exact, axis-preserving overlap of source stencils."""
from collections import Counter
import json
from pathlib import Path

AXES = ("rows", "columns", "bins")


def graph(source):
    colors, adjacent = {}, {}
    for axis in AXES:
        for label, quota in source[axis].items():
            node = axis, label
            colors[node] = axis, quota
            adjacent[node] = set()
    for label, labels in source["cells"].items():
        node = "cells", label
        colors[node] = ("cells",)
        adjacent[node] = set(zip(AXES, labels))
        for other in adjacent[node]:
            adjacent[other].add(node)
    return colors, adjacent


def same_source(a, b):
    """Compare joint incidence graphs, allowing arbitrary renamings in each axis."""
    left, lhs = graph(a)
    right, rhs = graph(b)
    if Counter(left.values()) != Counter(right.values()):
        return False
    count = len(set(left.values()))
    while True:
        compressed = {}

        def refine(colors, neighbors):
            out = {}
            for node, color in colors.items():
                multiset = tuple(sorted(Counter(colors[x] for x in neighbors[node]).items()))
                key = color, multiset
                out[node] = compressed.setdefault(key, len(compressed))
            return out

        left = refine(left, lhs)
        right = refine(right, rhs)
        if Counter(left.values()) != Counter(right.values()):
            return False
        if len(compressed) == count:
            break
        count = len(compressed)

    mapping = {}
    available = set(right)

    def complete():
        if len(mapping) == len(left):
            return True
        best = None
        candidates = None
        for node in left.keys() - mapping.keys():
            options = [
                target for target in available
                if left[node] == right[target]
                and all((known in lhs[node]) == (image in rhs[target])
                        for known, image in mapping.items())
            ]
            if not options:
                return False
            if candidates is None or len(options) < len(candidates):
                best, candidates = node, options
        for target in sorted(candidates):
            mapping[best] = target
            available.remove(target)
            if complete():
                return True
            available.add(target)
            del mapping[best]
        return False

    return complete()


def main():
    dev = json.loads(Path("development-inputs.json").read_bytes())
    transfer = json.loads(Path("researcher-packet.json").read_bytes())
    dev_cases = [case for group in dev["groups"] for case in group["cases"]]
    overlaps = {}
    for group in transfer["groups"]:
        for case in group["cases"]:
            for other in dev_cases:
                if same_source(case["stencil"], other["stencil"]):
                    overlaps.setdefault(case["id"], []).append(other["id"])
    Path("overlap-audit.json").write_text(json.dumps(overlaps, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
