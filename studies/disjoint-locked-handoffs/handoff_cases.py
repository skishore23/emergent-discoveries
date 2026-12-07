"""Registered native topology families for the disjoint handoff audit."""

from random import Random


def abstract_cases(seed):
    rng = Random(seed)
    cases = []

    def circuit(length, capacity, counts, ordinary="native"):
        assert len(counts) == length
        return {"capacity": capacity, "counts": counts, "ordinary": ordinary}

    def add(name, group, checkpoints, *circuits):
        assert all(len(item["counts"]) % checkpoints == 0 for item in circuits)
        cases.append({"name": name, "group": group, "checkpoints": checkpoints, "circuits": list(circuits)})

    add("pentagon-one-pair", "odd-positive-deficit", 5, circuit(5, 2, [1] * 5))
    add("partly-short-pentagon", "odd-positive-deficit", 5, circuit(5, 4, [2, 2, 2, 2, 1]))
    add("three-pairs-heptagon", "odd-positive-deficit", 7, circuit(7, 6, [3] * 7, "density"))
    add("seven-capacity-three", "odd-positive-deficit", 7, circuit(7, 3, [1, 2, 1, 2, 1, 2, 1]))
    add("tight-but-unobstructed", "odd-tiny-or-zero-excess", 7, circuit(7, 4, [2, 2, 2, 2, 2, 1, 1]))
    add("missing-edge-odd", "path-coloring", 5, circuit(5, 5, [3, 2, 0, 4, 1]))
    add("even-depth-six", "even-with-monodromy", 3, circuit(6, 5, [1, 4, 1, 4, 1, 4]))
    add("even-unbalanced", "even-with-monodromy", 4, circuit(8, 4, [3, 0, 1, 2, 2, 1, 1, 1]))
    add("three-state-circuit", "odd-with-monodromy", 3, circuit(9, 3, [1, 2, 1, 2, 1, 2, 1, 2, 1]))
    add("five-state-unobstructed", "odd-with-monodromy", 3, circuit(15, 3, [1] * 15))
    add("mixed-native-deadlines", "multiple-original-deadlines", 3,
        circuit(3, 3, [1, 1, 1]), circuit(6, 4, [2] * 6), circuit(9, 3, [1, 2, 1, 2, 1, 2, 1, 2, 1]))
    add("empty-names-live-states", "empty-native-states", 4, circuit(4, 0, [0] * 4),
        circuit(8, 1, [1, 0, 1, 0, 1, 0, 1, 0]))
    add("twelve-wide", "symbolic-size-boundary", 5, circuit(15, 12, [6] * 15, "density"))
    add("long-even", "symbolic-size-boundary", 4, circuit(24, 8, [4] * 24, "density"))
    for index in range(16):
        checkpoints = 3 + index % 7
        capacity = 1 + index % 5
        counts = [0] * checkpoints
        for _ in range(rng.randint(1, 3 * checkpoints * capacity)):
            edge = rng.randrange(checkpoints)
            if counts[edge - 1] + counts[edge] < capacity and counts[edge] + counts[(edge + 1) % checkpoints] < capacity:
                counts[edge] += 1
        add(f"independent-locks-{index:02d}", "sampled-original-lock-counts", checkpoints,
            circuit(checkpoints, capacity, counts))
    replay = cases[1]
    add("relabeled-partly-short", "original-name-gauge-replay", replay["checkpoints"], *replay["circuits"])
    return cases


def boundary_cases():
    return [
        {"name": "even-conflict-pentagon", "positions": 10, "capacity": 2,
         "locks": [(i, 0, i % 2) for i in range(10)], "expected_short": 0},
        {"name": "positive-long-replay", "positions": 8, "capacity": 2,
         "locks": [(0, 0, 0), (1, 0, 0), (4, 1, 1), (5, 1, 1)], "expected_short": 2},
    ]


def encode(name, checkpoints, circuits, rng):
    groups, positions, locked = [], [], []
    for circuit_index, ring in enumerate(circuits):
        capacity = ring["capacity"]
        edges = ring["locks"]
        length = ring["length"]
        labels = list(range(length))
        rng.shuffle(labels)
        pos = [f"{name}-c{circuit_index}-s{label}" for label in labels]
        rows = []
        for index in range(length):
            names = [f"{pos[index]}-slot{slot}" for slot in range(capacity)]
            rng.shuffle(names)
            rows.append(names)
            positions.append({"id": pos[index], "checkpoint": index % checkpoints,
                              "next": pos[(index + 1) % length], "names": names})
        locked.extend([rows[edge][source], rows[(edge + 1) % length][destination]]
                      for edge, source, destination in edges)
        groups.append({"names": rows, "locks": edges, "ordinary": ring["ordinary"],
                       "state_period": length // checkpoints, "capacity": capacity})
    rng.shuffle(positions)
    rng.shuffle(locked)
    return {"name": name, "id": name, "checkpoints": checkpoints, "positions": positions,
            "locks": locked}, groups


def emit(seed, independent, worker):
    import json
    from pathlib import Path

    rng = Random(seed ^ 99911)
    seen = []
    for case in abstract_cases(seed):
        circuits = []
        for circuit in case["circuits"]:
            count = circuit["counts"]
            width = circuit["capacity"]
            # Incoming and outgoing original slot roles are disjoint by construction.
            edges = [(position, slot, width - 1 - slot)
                     for position, multiplicity in enumerate(count) for slot in range(multiplicity)]
            circuits.append({"length": len(count), "capacity": width, "locks": edges,
                             "ordinary": circuit["ordinary"]})
        fixture, groups = encode(case["name"], case["checkpoints"], circuits, rng)
        fixture["group"] = case["group"]
        seen.append({"kind": "theorem", "fixture": fixture, "circuits": groups})
    for case in boundary_cases():
        circuit = {"length": case["positions"], "capacity": case["capacity"], "locks": case["locks"],
                   "ordinary": "native"}
        fixture, groups = encode(case["name"], case["positions"], [circuit], rng)
        fixture["group"] = "outside-disjoint-lock-guard"
        fixture["outside_guard"] = True
        fixture["expected_native_score"] = case["expected_short"]
        seen.append({"kind": "boundary", "fixture": fixture, "circuits": groups,
                     "expected_short": case["expected_short"]})
    Path(independent).write_text(json.dumps(seen, sort_keys=True, indent=2) + "\n")
    groups = {
        "odd-positive-deficit": "odd-excess",
        "odd-tiny-or-zero-excess": "odd-subcritical",
        "path-coloring": "odd-subcritical",
        "even-with-monodromy": "even",
        "odd-with-monodromy": "odd-subcritical",
        "multiple-original-deadlines": "multiple",
        "empty-native-states": "empty",
        "symbolic-size-boundary": "expanded",
        "sampled-original-lock-counts": "odd-subcritical",
        "original-name-gauge-replay": "relabel-seam",
        "outside-disjoint-lock-guard": "outside-guard",
    }
    run_cases = [{**row["fixture"], "group": groups[row["fixture"]["group"]]} for row in seen]
    Path(worker).write_text(json.dumps(run_cases, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    import sys

    emit(int(sys.argv[1]), *sys.argv[2:])
