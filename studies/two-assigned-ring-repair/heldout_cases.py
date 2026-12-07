"""Freeze this original-domain generator before it is run."""
import argparse
from itertools import chain
import json
import random

from repair_reference import direct_endpoints, make_permutation, native_bfs


def original_case(case_id, family, initial_cycles, memberships, editable, rng):
    """Use one old position per station and then permute the station names."""
    size = len(memberships)
    label = list(range(size))
    rng.shuffle(label)
    initial = make_permutation([[label[i] for i in seq] for seq in initial_cycles])
    inverse = [label.index(i) for i in range(size)]
    return {"id": case_id, "family": family, "initial": initial,
            "rings": [memberships[i] for i in inverse],
            "editable": [editable[i] for i in inverse]}


def profile_for(initial_cycles, rings):
    initial = make_permutation(initial_cycles)
    boundaries = [i for i, image in enumerate(initial) if rings[i] != rings[image]]
    mono = [cycle for cycle in initial_cycles if len({rings[i] for i in cycle}) == 1]
    return boundaries, mono


def shared_family(configuration, initial_cycles, rings, rng):
    boundaries, mono = profile_for(initial_cycles, rings)
    pins = [False] * len(rings)
    for dart in chain(boundaries, (cycle[-1] for cycle in mono)):
        pins[dart] = True
    designs = {"all editable": [True]*len(rings), "only selected slots editable": pins}
    if boundaries:
        fail = pins.copy()
        fail[boundaries[-1]] = False
        designs["one protected boundary"] = fail
    if mono:
        fail = [i not in mono[-1] and x for i, x in enumerate(pins)]
        designs["one protected original ring"] = fail
    seed = rng.randrange(2**32)
    return [original_case(f"{configuration}-{index}", configuration, initial_cycles, rings,
                          flags, random.Random(seed)) | {"variation": variation}
            for index, (variation, flags) in enumerate(designs.items())]


def build(seed):
    rng = random.Random(seed)
    records = []
    definitions = [
        ("two mixed cycles", [[0,1,2,3],[4,5,6,7]], [0,1,0,1,1,1,0,0]),
        ("mixed plus mono", [[0,1,2,3],[4,5,6],[7,8],[9]], [0,0,1,1,0,1,0,0,0,1]),
        ("mixed with parity cost", [[0,1,2,3,4,5,6,7],[8,9]], [0,1,0,1,1,1,0,0,1,1]),
        ("pure merge on two rings", [[0,1],[2,3],[4,5],[6,7,8]], [0,0,0,0,1,1,1,1,1]),
        ("pure mixed pin feasibility", [[0,1,2,3,4],[5,6],[7,8],[9]],
         [0,0,0,0,0,1,1,1,1,1]),
        ("pure ready", [[0,1,2,3,4],[5,6,7,8,9]], [0]*5+[1]*5),
        ("thin single-ring contribution", [[0,1,2,3,4,5,6,7],[8]], [0]*7+[1,0]),
        ("four mixed cycles", [[0,1],[2,3],[4,5],[6,7],[8,9]], [0,1]*4+[0,0]),
    ]
    for family, initial_cycles, rings in definitions:
        records.extend(shared_family(family, initial_cycles, rings, rng))

    for index in range(8):
        size = 7+index%5
        darts = list(range(size))
        rng.shuffle(darts)
        cuts = [0] + sorted(rng.sample(range(1, size), 1+index%3)) + [size]
        groups = [darts[i:j] for i, j in zip(cuts, cuts[1:])]
        colors = [0]*(size//2) + [1]*(size-size//2)
        rng.shuffle(colors)
        pins = [rng.choice([True,True,False]) for _ in colors] if index%2 else [True]*size
        records.append(original_case(f"independent-{index}", "independent layouts",
                                     groups, colors, pins, rng))

    for record in records:
        initial, rings, editable = (record[k] for k in ("initial","rings","editable"))
        swaps, changed, endpoints = direct_endpoints(initial, rings, editable)
        record |= {"expected_swaps":swaps, "expected_changed":changed,
                   "ordinary_compatible_endpoints":endpoints}
        if sum(editable) <= 8:
            bfs, states = native_bfs(initial, rings, editable)
            assert bfs == swaps
            record["native_bfs_visited"] = states
    return {"seed":seed, "configurations":records}


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--seed", required=True, type=int)
    args = cli.parse_args()
    print(json.dumps(build(args.seed), indent=2, sort_keys=True))
