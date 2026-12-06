"""Reproduce the frozen branch and quartet tests, or verify a saved witness."""
import argparse
from functools import cache
import hashlib
from itertools import combinations_with_replacement
import json
from pathlib import Path
import resource
import time

from envelope import bounds, fibonacci, forcing, quartet_support
from original import Cut, attainable, graph

ROOT = Path(__file__).resolve().parents[1]


@cache
def shapes(n):
    if n == 1:
        return (None,)
    result = []
    for size in range(1, n // 2 + 1):
        if size * 2 == n:
            result.extend(combinations_with_replacement(shapes(size), 2))
        else:
            result.extend((a, b) for a in shapes(size) for b in shapes(n - size))
    return tuple(result)


def named(shape, names):
    if shape is None:
        return next(names)
    return tuple(named(child, names) for child in shape)


def perfect(n):
    if n == 1:
        return None
    child = perfect(n // 2)
    return child, child


def quartet_fixture(shapes_for_branches):
    names = iter(range(1_000))
    return [named(shape, names) for shape in shapes_for_branches]


def original_enumeration(cut, support):
    """Enumerate all original internal labels independently of tree DP."""
    internal = [node for node in cut.postorder if node not in cut.terminals]
    indices = {node: 1 << i for i, node in enumerate(internal)}
    constant = {node: int(node in support) for node in cut.terminals}
    best = len(cut.edges)
    for mask in range(1 << len(internal)):
        labels = constant | {node: bool(mask & bit) for node, bit in indices.items()}
        best = min(best, sum(labels[a] != labels[b] for a, b in cut.edges))
    return best, 1 << len(internal)


def certificate(branches, support):
    return {"branches": branches, "terminal_subset": sorted(support),
            "cuts": [Cut(*graph(branches, i)).witness(support) for i in (0, 1)]}


def verify(packet):
    branches = packet["branches"]
    support = packet["terminal_subset"]
    if len(packet["cuts"]) != 2:
        raise ValueError("two cuts required")
    costs = []
    assignments = 0
    for i, cert in enumerate(packet["cuts"]):
        cut = Cut(*graph(branches, i))
        cut.verify(support, cert)
        value, tried = original_enumeration(cut, support)
        if value != cert["value"]:
            raise ValueError("enumeration disagrees")
        costs.append(value)
        assignments += tried
    if costs[0] == costs[1]:
        raise ValueError("subset does not distinguish the two trees")
    return {"costs": costs, "internal_assignments": assignments}


def reject(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError("invalid input was accepted")


def score():
    manifest = json.loads((ROOT / "freeze.json").read_text())
    for name, digest in manifest["sha256"].items():
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
    cpu = time.process_time()
    wall = time.perf_counter()
    by_n = []
    states = attainable(64)
    for n in range(1, 65):
        upper_a, upper_b = bounds(n)
        assert all(a <= upper_a and b <= upper_b for a, b in states[n])
        if n & (n - 1) == 0:
            assert sum(count for (a, _), count in states[n].items() if a == upper_a) == 1
            a, b = forcing(named(perfect(n), iter(range(n))))
            assert (len(a), len(b)) == (upper_a, upper_b)
        by_n.append({"n": n, "shapes": sum(states[n].values()), "pairs": len(states[n]),
                     "max_strict": max(a for a, _ in states[n]), "upper_strict": str(upper_a),
                     "max_inclusive": max(b for _, b in states[n]),
                     "upper_inclusive": str(upper_b)})
    subset_checks = 0
    for n in range(1, 11):
        assert len(shapes(n)) == by_n[n - 1]["shapes"]
        for shape in shapes(n):
            branch = named(shape, iter(range(n)))
            cut = Cut(*graph([branch]))
            minimum_a = minimum_b = n
            for mask in range(1 << n):
                zero, one = cut.costs(mask)[cut.root]
                if one < zero:
                    minimum_a = min(minimum_a, mask.bit_count())
                if one <= zero:
                    minimum_b = min(minimum_b, mask.bit_count())
                subset_checks += 1
            a, b = forcing(branch)
            assert (len(a), len(b)) == (minimum_a, minimum_b)
            for witness, strict in ((a, True), (b, False)):
                zero, one = cut.costs(cut.mask(witness))[cut.root]
                assert one < zero if strict else one <= zero
            if n & (n - 1) == 0:
                assert (minimum_a == bounds(n)[0]) == (shape == perfect(n))
    quartet_rows = []
    packets = {}
    fixtures = [(f"perfect-{n}", [perfect(n)] * 4) for n in (1, 2, 4)]
    fixtures.append(("mixed-4", [shapes(4)[0], perfect(4), shapes(4)[0], perfect(4)]))
    for name, fixture in fixtures:
        branches = quartet_fixture(fixture)
        cuts = [Cut(*graph(branches, i)) for i in (0, 1)]
        n = len(cuts[0].terminals)
        first = n
        differences = 0
        for mask in range(1 << n):
            values = [min(cut.costs(mask)[cut.root]) for cut in cuts]
            if values[0] != values[1]:
                first = min(first, mask.bit_count(), n - mask.bit_count())
                differences += 1
        support = quartet_support(branches)
        assert first == len(support)
        if name.startswith("perfect"):
            assert first == 2 * fibonacci((n // 4).bit_length() + 1)
        packet = certificate(branches, support)
        check = verify(packet)
        packets[name] = packet
        quartet_rows.append({"case": name, "subsets": 1 << n, "differences": differences,
                             "first_smaller_shore": first, **check})
    worked = packets["perfect-4"]
    cut = Cut(*graph(worked["branches"], 0))
    reject(lambda: forcing((0, 1, 2)))
    reject(lambda: forcing((0, 0)))
    reject(lambda: quartet_support([0, 1, 2, 2]))
    reject(lambda: cut.witness([999]))
    reject(lambda: cut.witness([0, 0]))
    reject(lambda: cut.verify(worked["terminal_subset"], {"value": 1, "edges": [[999, 998]]}))
    assert by_n[10]["max_strict"] == 5 and int(bounds(11)[0]) == 6
    (ROOT / "witnesses.json").write_text(json.dumps(packets, indent=2) + "\n")
    observations = {"branch_subset_checks": subset_checks, "shape_states": by_n,
                    "quartets": quartet_rows, "rejected_invalid_cases": 6,
                    "counterexample_to_floor": by_n[10],
                    "costs": {"cpu_seconds": time.process_time() - cpu,
                              "wall_seconds": time.perf_counter() - wall,
                              "peak_rss_bytes_macos": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                              "coordinator_cpu_seconds": None, "provider_charges": None,
                              "research_session_tokens": None}}
    (ROOT / "results.json").write_text(json.dumps(observations, indent=2) + "\n")
    print(json.dumps({key: observations[key] for key in
                      ("branch_subset_checks", "quartets", "rejected_invalid_cases", "costs")}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("score", "witness"))
    parser.add_argument("case", nargs="?", default="perfect-4")
    args = parser.parse_args()
    if args.mode == "score":
        score()
    else:
        packets = json.loads((ROOT / "witnesses.json").read_text())
        print(json.dumps(verify(packets[args.case]), indent=2))
