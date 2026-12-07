"""Generate the prospective independent ADR 318 packet after the freeze."""
from argparse import ArgumentParser
from itertools import combinations
import json
import random

from native_oracle import active_realization, exact_control, verify_native


def original_case(name, family, rotations, mate, low, high, incumbent, donor, receiver, amount):
    return {
        "id": name, "family": family, "rotations": rotations, "mate": mate,
        "low": low, "high": high, "incumbent": incumbent,
        "donor": donor, "receiver": receiver, "amount": amount,
    }


def realized_case(name, family, incidences, limits, source, sink, amount, rng):
    rotations, mate, anchors = active_realization(incidences, rng)
    total = len(incidences)
    low, high, incumbent = (list(col) + [0] * total for col in zip(*limits))
    return original_case(name, family, rotations, mate, low, high, incumbent,
                         anchors[source], anchors[sink], amount)


def cover_case(name, cover_sets, size, rng):
    # True original graph, constructed by the coordinator's separate radial realization.
    edges = [(0, j, size, True) for j in range(len(cover_sets))]
    edges += [(i+1, j, 1, False)
              for j, covered in enumerate(cover_sets) for i in sorted(covered)]
    collector = len(cover_sets)
    edges += [(i+1, collector, 1, True) for i in range(size)]
    edges += [(size+1, collector, size, False)]
    rng.shuffle(edges)
    result = realized_case(name, "cover", [edge[:2] for edge in edges],
                           [(0, cap, cap if decrease else 0) for _, _, cap, decrease in edges],
                           0, size+1, size, rng)
    result["cover_sets"] = [sorted(row) for row in cover_sets]
    result["universe_size"] = size
    return result


def relabel(case, rng):
    size = len(case["mate"])
    labels = list(range(size))
    rng.shuffle(labels)

    def relabel_array(arr):
        return [arr[i] for i in sorted(range(size), key=labels.__getitem__)]

    labeled_rotations = [[labels[d] for d in row] for row in case["rotations"]]
    rng.shuffle(labeled_rotations)
    labels_for_endpoint = {old: min(labels[d] for d in row)
                           for row in case["rotations"] for old in row}
    return case | {
        "rotations": labeled_rotations,
        "mate": relabel_array([labels[d] for d in case["mate"]]),
        "incumbent": relabel_array(case["incumbent"]),
        "low": relabel_array(case["low"]), "high": relabel_array(case["high"]),
        "donor": labels_for_endpoint[case["donor"]],
        "receiver": labels_for_endpoint[case["receiver"]],
    }


def arbitrary_case(index, rng):
    size = 6 + 2*(index % 3)
    vertices = [[], [], []]
    owners = [0, 1, 1, 2] + [rng.randrange(3) for _ in range(size-4)]
    for dart, owner in enumerate(owners):
        vertices[owner].append(dart)
    for row in vertices:
        rng.shuffle(row)
    mate = [i ^ 1 for i in range(size)]
    low = [0] * size
    high = [lo + rng.randrange(4) for lo in low]
    incumbent = [rng.randint(lo, hi) for lo, hi in zip(low, high)]
    source, sink = rng.sample([min(row) for row in vertices], 2)
    return original_case(f"direct-rotation-{index}", "direct rotation", vertices, mate,
                         low, high, incumbent, source, sink, index % 4)


def cover_optimum(cover_sets, size):
    for k in range(1, len(cover_sets)+1):
        for chosen in combinations(cover_sets, k):
            if len(set().union(*chosen)) == size:
                return k
    return None


def build(seed):
    rng = random.Random(seed)
    cases = [arbitrary_case(i, rng) for i in range(12)]
    fork = [(0, 0), (0, 0), (1, 0), (0, 1), (2, 1), (2, 2), (1, 2)]
    capacities = [(0,2,2), (0,3,2), (0,2,0), (0,3,3),
                  (0,3,1), (0,2,2), (0,3,0)]
    shared = realized_case("parallel", "parallel residual", fork, capacities, 0, 1, 0, rng)
    shared["group"] = "one fixed labeled fork and incumbent"
    donor, receiver = shared["donor"], shared["receiver"]
    for index, (source, sink, amount) in enumerate(
        [(donor,receiver,0), (donor,receiver,1), (donor,receiver,2),
         (donor,receiver,4), (donor,receiver,5), (receiver,donor,1)]
    ):
        cases.append(shared | {"id": f"parallel-{index}", "donor": source,
                               "receiver": sink, "amount": amount})
    for index in range(8):
        size = 2 + index % 3
        cover_sets = [set(rng.sample(range(size), rng.randint(1, 2))) for _ in range(3)]
        uncovered = set(range(size)) - set().union(*cover_sets)
        cover_sets.extend({i} for i in sorted(uncovered))
        cases.append(cover_case(f"layered-cover-{index}", cover_sets, size, rng))

    group_relabel_seed = rng.randrange(2**32)
    for index, case in enumerate(cases):
        labels = random.Random(group_relabel_seed) if "group" in case else rng
        case = relabel(case, labels)
        witness, checks = exact_control(case)
        case["expected"] = None if witness is None else len(verify_native(case, witness))
        case["ordinary_queries"] = checks
        case["ordinary_witness"] = witness
        if case["family"] == "cover":
            size = case["universe_size"]
            cover = cover_optimum(case["cover_sets"], size)
            assert case["expected"] == 2*size + 1 + cover
            case["minimum_cover_size"] = cover
        cases[index] = case
    return {"seed": seed, "configurations": cases}


if __name__ == "__main__":
    args = ArgumentParser()
    args.add_argument("--seed", required=True, type=int)
    args = args.parse_args()
    print(json.dumps(build(args.seed), sort_keys=True, indent=2))
