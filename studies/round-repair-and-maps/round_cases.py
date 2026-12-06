"""Construct the coordinator packet only after the evaluation freeze."""

import json
import sys
from pathlib import Path
from random import Random

from named_matchings import observations
from replay_round import map_exists, min_round


SEED = 307206127


def make_repair(lengths, period, budget, rng):
    origin = observations(lengths)
    new_stations = rng.sample(range(len(origin)), len(origin))
    labels = [f"obs-{rng.getrandbits(64):016x}" for _ in origin]
    a = [labels[i] if i % 2 else i - 200 for i in new_stations]
    original_by_new = {native: new for new, native in enumerate(new_stations)}
    b = [a[original_by_new[origin[i]]] for i in new_stations]
    return {"a": a, "b": b, "period": period, "budget": budget}


def native_cases(rng):
    designs = (
        ((2, 7), 3), ((4, 5), 3), ((3, 6), 3), ((2, 3, 4), 3), ((2, 2, 5), 3),
        ((2, 5, 5), 3), ((2, 2, 4, 4), 4), ((2, 2, 4, 4), 6), ((3, 9), 4),
        ((7, 5), 2), ((3, 3, 6), 2), ((4, 4, 4), 4), ((5, 5), 5), ((2, 8), 5),
        ((2, 3, 5), 5), ((2, 4, 4), 5), ((2, 3, 7), 6),
    )
    for index, (lengths, period) in enumerate(designs):
        args = make_repair(lengths, period, 0, rng)
        minimum, searched = min_round(args["a"], args["b"], period)
        cuts = (max(0, minimum - 1), minimum) if minimum else (0, sum(lengths) // 2)
        for budget in dict.fromkeys(cuts):
            yield {
                "id": f"native-{index}-{budget}", "operation": "repair",
                "group": "native-period-two" if period == 2 else "native-general",
                "args": {**args, "budget": budget}, "minimum": minimum,
                "expected": minimum is not None and minimum <= budget,
                "reference": {"original_matchings_visited": searched, "initial_lengths": lengths},
            }
        if index in (1, 6, 13) and minimum is not None:
            yield {
                "id": f"relabeled-{index}", "operation": "repair", "group": "native-relabel",
                "args": make_repair(lengths, period, minimum, rng), "minimum": minimum,
                "expected": True,
                "reference": {"original_matchings_visited": searched, "initial_lengths": lengths},
            }


def map_cases(rng):
    designs = (
        ([2, 6], [3, 5], 2, 0), ([1, 8], [1, 8], 2, 0), ([1, 8], [4, 5], 2, 0),
        ([1, 1, 7], [2, 7], 3, 0), ([2, 2, 5], [3, 6], 3, 0),
        ([3, 2, 5], [1, 3, 6], 4, 0), ([3, 2, 5], [3, 3, 4], 4, 0),
        ([1, 2, 7], [2, 3, 5], 4, 0), ([1, 1, 8], [1, 2, 7], 4, 0),
        ([4, 6], [3, 7], 4, 1), ([1, 9], [2, 8], 4, 1), ([8], [1, 7], 3, 1),
        ([9], [9], 4, 2), ([10], [1, 4, 5], 4, 1), ([10], [1, 4, 5], 4, 0),
        ([6, 2, 1], [1, 8], 3, None), ([1, 1, 7], [3, 6], 3, 0),
        ([2, 3, 3], [4, 5], 3, 0), ([3, 7], [4, 6], 6, 2),
        ([2, 2, 8], [3, 9], 3, 0), ([1, 4, 7], [2, 10], 3, 0),
    )
    for index, (degrees, perimeters, edges, genus) in enumerate(designs):
        rng.shuffle(degrees)
        rng.shuffle(perimeters)
        expected, searched = map_exists(degrees, perimeters, edges, genus)
        yield {
            "id": f"map-{index}", "operation": "map",
            "group": "positive-genus-map" if genus else "planar-or-invalid-map",
            "args": {"degrees": degrees, "perimeters": perimeters, "edges": edges, "genus": genus},
            "expected": expected, "reference": {"original_matchings_visited": searched},
        }


def succinct_cases():
    for exponent in (37, 83, 211):
        p = 10**exponent + 39
        for case, lengths, budget, minimum in (
            ("split", [[2 * p, 1], [p, 7]], 1, 1),
            ("balance", [[p - 331, 1], [p + 331, 1], [p, 10**20]], 2, 2),
            ("balance-below", [[p - 271, 1], [p + 271, 1], [p, 3]], 1, 2),
            ("too-few-splits", [[3 * p, 1]], 1, 2),
            ("already-balanced", [[p, 10**20]], 0, 0),
        ):
            yield {
                "id": f"succinct-{case}-{exponent}", "operation": "repair-profile",
                "group": "succinct-repair", "minimum": minimum, "expected": minimum <= budget,
                "args": {"length_counts": lengths, "period": p, "budget": budget},
                "reference": {"construction_or_bound": case},
            }
        for case, degrees, perimeters, edges, genus, expected in (
            ("tree", [p, 3], [p + 3], 1, 0, True),
            ("handle", [p], [p], 2, 1, True),
            ("two-faces", [p], [p - 1, 1], 1, 0, True),
            ("wrong-genus", [p], [p - 1, 1], 1, 1, False),
            ("wrong-sum", [p, 3], [p + 4], 1, 0, False),
        ):
            yield {
                "id": f"succinct-map-{case}-{exponent}", "operation": "map-profile",
                "group": "succinct-map", "expected": expected,
                "args": {"degrees": degrees, "perimeters": perimeters, "edges": edges, "genus": genus},
                "reference": {"construction_or_bound": case},
            }


def main():
    rng = Random(SEED)
    cases = [*native_cases(rng), *map_cases(rng), *succinct_cases()]
    guards = [
        {"operation": "repair", "args": {"a": [0, 1], "b": [0, 1], "period": 2, "budget": 0}},
        {"operation": "repair", "args": {"a": [0, 0], "b": [1, 0], "period": 2, "budget": 1}},
        {"operation": "repair-profile", "args": {"length_counts": [[3, 1]], "period": 2, "budget": 1}},
        {"operation": "repair-profile", "args": {"length_counts": [[4, 1], [4, 2]], "period": 2, "budget": 1}},
        {"operation": "map-profile", "args": {"degrees": [2], "perimeters": [2], "edges": 0}},
        {"operation": "map-profile", "args": {"degrees": [2], "perimeters": [2], "edges": 1, "genus": -1}},
    ]
    with Path(sys.argv[1]).open("x") as stream:
        json.dump({"seed": SEED, "cases": cases, "guards": guards}, stream, indent=2)
        stream.write("\n")


if __name__ == "__main__":
    main()
