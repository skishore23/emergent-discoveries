"""Registered test families for conditional joint repair and original phase reconstruction."""

from fractions import Fraction
from itertools import combinations
from math import atan2
from random import Random

from development import k4


def rotations(coords, pairs):
    incident = [[] for _ in coords]
    for index, (u, v) in enumerate(pairs):
        incident[u].append((v, index))
        incident[v].append((u, index))
    return [[edge for _, edge in sorted(row, key=lambda record: atan2(
                coords[record[0]][1] - coords[i][1], coords[record[0]][0] - coords[i][0]))]
            for i, row in enumerate(incident)]


def rational_data(seed):
    rng = Random(seed)
    cases = []

    def repair(name, group, edges, charges, prediction=None, enumerate_direct=False):
        rows = [[u, v, str(Fraction(cost))] for u, v, cost in edges]
        cases.append({"id": name, "kind": "repair", "group": group, "edges": rows, "defects": charges,
                      "expected_joint": str(prediction) if prediction is not None else None,
                      "native_enumeration": enumerate_direct})

    triples = [(2, 2, 2), (3, 4, 5), (Fraction(17, 9), Fraction(13, 7), Fraction(19, 12)), (5, 6, 4)]
    for index, triple in enumerate(triples):
        small, middle, large = sorted(map(Fraction, triple))
        lower = (small + middle + large) / 2
        upper = small + middle
        span = upper - lower
        for name, scale in (("lower", 0), ("interior", span / 6), ("upper", span / 3), ("saturated", span / 3 + 1)):
            edges = k4(triple, scale)
            repair(f"same-triple-{index}-{name}", "strict-rational-price-fibers", edges,
                   [1, 2, 3, 0], min(lower + 3 * scale, upper), True)
            cases[-1]["price_triple_sorted"] = list(map(str, (small, middle, large)))
            cases[-1]["comparison_group"] = index
    repair("nonstrict-distance", "projection-degeneracy", [(0, 1, 1), (0, 2, 2), (1, 2, 3)], [1, 2, 3], 3, True)
    repair("parallel-rank-one", "projection-degeneracy", [(0, 1, "9/5"), (0, 1, "4/5")], [3, 3], Fraction(4, 5), True)
    repair("no-defects", "projection-degeneracy", [(0, 1, "5/7"), (1, 2, 2)], [0, 0, 0], 0, True)
    two_stars = [(j, 6, 1) for j in range(3)] + [(j, 7, 1) for j in range(3, 6)] + [(6, 7, 20)]
    repair("independent-triplets", "zero-xor-component-choice", two_stars, [1, 2, 3, 1, 2, 3, 0, 0], 6, True)
    pair_blocks = [(0, 1, 1), (2, 3, 1), (4, 5, 1), (0, 2, 8), (2, 4, 8), (1, 3, 9), (3, 5, 9)]
    repair("separated-pairs", "zero-xor-component-choice", pair_blocks, [1, 1, 2, 2, 3, 3], 3, True)
    repair("fixed-tariff-changed-defects", "cache-controls", pair_blocks, [3, 3, 0, 0, 1, 1], 2, True)
    repair("fixed-input-repeat-left", "cache-controls", pair_blocks, [1, 1, 2, 2, 3, 3], 3, True)
    for index in range(6):
        vertices = 5 + index % 3
        pairs = [(i, (i + 1) % vertices) for i in range(vertices)]
        pairs.extend((u, v) for u, v in combinations(range(vertices), 2)
                     if (u, v) not in pairs and (v, u) not in pairs and rng.random() < 0.2)
        charges = [rng.randrange(4) for _ in range(vertices - 1)]
        odd = 0
        for charge in charges:
            odd ^= charge
        edges = [(u, v, Fraction(rng.randrange(1, 13), rng.randrange(1, 8))) for u, v in pairs]
        repair(f"named-weighted-cycle-{index}", "zero-xor-component-choice", edges, charges + [odd])

    def phase(name, group, coords, pairs, offsets=None, tariffs=None, flip=False, malformed=False):
        count = len(coords)
        if offsets is None:
            offsets = [rng.randrange(4) for _ in pairs]
        if tariffs is None:
            tariffs = [Fraction(rng.randrange(1, 14), rng.randrange(1, 8)) for _ in pairs]
        records = [[u, v, str(tariff), offset] for (u, v), tariff, offset in zip(pairs, tariffs, offsets)]
        around = [[2 * index + int(pairs[index][0] != vertex) for index in order]
                  for vertex, order in enumerate(rotations(coords, pairs))]
        if flip:
            around[0].reverse()
        if malformed:
            around[0][0] = around[0][-1]
        cases.append({"id": name, "kind": "phase", "group": group, "size": count,
                      "edges": records, "rotation": around, "anchor": rng.randrange(count),
                      "anchor_value": 0, "should_refuse": flip or malformed})

    triangle_bridge = [(0, 0), (4, 0), (0, 4), (-2, -1), (-4, -1)]
    phase("original-cycle-bridges", "sphere-native-phase", triangle_bridge,
          [(0, 1), (1, 2), (0, 2), (0, 3), (3, 4)], [1, 2, 0, 3, 1])
    wheel = [(0, 0), (3, 0), (0, 3), (-3, 0), (0, -3)]
    wheel_edges = [(0, i) for i in range(1, 5)] + [(1, 2), (2, 3), (3, 4), (1, 4)]
    phase("original-wheel", "sphere-native-phase", wheel, wheel_edges)
    prism = [(-4, -4), (4, -4), (4, 4), (-4, 4), (-2, -2), (2, -2), (2, 2), (-2, 2)]
    prism_edges = [(0, 1), (1, 2), (2, 3), (0, 3), (4, 5), (5, 6), (6, 7), (4, 7)]
    prism_edges.extend((i, i + 4) for i in range(4))
    phase("original-prism", "sphere-native-phase", prism, prism_edges)
    corners = [(0, 0), (6, 0), (0, 6), (1, 1)]
    pairs = list(combinations(range(4), 2))
    for weight in (Fraction(1), Fraction(4)):
        phase(f"k4-original-{weight}", "sphere-native-phase", corners, pairs,
              [0, 0, 0, 1, 2, 3], [Fraction(2)] * 3 + [weight] * 3)
    phase("ordered-k4-nonsphere", "rotation-refusal", corners, pairs, flip=True)
    phase("ordered-k4-malformed", "rotation-refusal", corners, pairs, malformed=True)
    return cases


def worker_case(row):
    n = len(row["defects"]) if row["kind"] == "repair" else row["size"]
    case = {"id": row["id"], "group": row["group"], "n": n,
            "kind": "current" if row["kind"] == "repair" else "phase",
            "edges": [[f"native-edge-{index}", u, v, value]
                      for index, (u, v, value, *extra) in enumerate(row["edges"])]}
    if row["kind"] == "repair":
        case["defects"] = row["defects"]
        if row["expected_joint"] is not None:
            case["expected"] = row["expected_joint"]
        if row["id"] == "fixed-tariff-changed-defects":
            case["reuse"] = "same-tariffs-new-defects"
        if row["id"] == "fixed-input-repeat-left":
            case["reuse"] = "identical-complete-input"
    else:
        case.update(offsets=[edge[3] for edge in row["edges"]], rotation=row["rotation"], anchor=row["anchor"])
        if row["should_refuse"]:
            case["expected_guard"] = "off_sphere" if row["id"].endswith("nonsphere") else "malformed_rotation"
    return case


if __name__ == "__main__":
    import json
    import sys
    from pathlib import Path

    seed, independent, worker = sys.argv[1:]
    payload = rational_data(int(seed))
    Path(independent).write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
    Path(worker).write_text(json.dumps({"cases": [worker_case(row) for row in payload]}, sort_keys=True, indent=2) + "\n")
