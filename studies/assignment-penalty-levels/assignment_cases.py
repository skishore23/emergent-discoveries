"""Grouped immutable workloads registered before generation."""

from random import Random


def network_cases():
    spokes = [(i, 4, 1) for i in range(4)] + [(5, i, 1) for i in range(4)]
    return [
        {"name": "joint-cut-tight", "size": 6, "terminals": list(range(4)), "budget": 2,
         "arcs": spokes + [(4, 5, 1)]},
        {"name": "joint-cut-ample", "size": 6, "terminals": list(range(4)), "budget": 2,
         "arcs": spokes + [(4, 5, 2)]},
        {"name": "joint-cut-subdivided", "size": 7, "terminals": list(range(4)), "budget": 2,
         "arcs": spokes + [(4, 6, 3), (6, 5, 2)]},
        {"name": "joint-cut-parallel", "size": 6, "terminals": list(range(4)), "budget": 2,
         "arcs": spokes + [(4, 5, 1), (4, 5, 1)]},
        {"name": "saturated-asymmetric", "size": 3, "terminals": [2, 0], "budget": 3,
         "arcs": [(2, 1, 6), (1, 0, 8), (0, 2, 1), (2, 2, 7)]},
        {"name": "capped-asymmetric", "size": 2, "terminals": [1, 0], "budget": 3,
         "arcs": [(1, 0, 3), (0, 1, 1)]},
        {"name": "missing-return", "size": 3, "terminals": [0, 1, 2], "budget": 2,
         "arcs": [(0, 1, 2), (1, 2, 2)]},
        {"name": "full-contraction-guard", "size": 3, "terminals": [0, 1, 2], "budget": 3,
         "arcs": [(0, 1, 3), (1, 2, 3), (2, 0, 3)]},
        {"name": "zero-budget", "size": 2, "terminals": [0, 1], "budget": 0, "arcs": []},
        {"name": "hidden-disconnected", "size": 4, "terminals": [0, 2], "budget": 2,
         "arcs": [(0, 2, 2), (2, 0, 2), (1, 3, 2), (3, 1, 2)]},
        {"name": "single-terminal", "size": 2, "terminals": [1], "budget": 2,
         "arcs": [(0, 1, 1)]},
        {"name": "no-terminals", "size": 2, "terminals": [], "budget": 2,
         "arcs": [(0, 1, 1)]},
    ]


def assignment_cases(seed):
    rng = Random(seed)

    def case(name, group, size, edges, budget):
        rows = list(range(size))
        columns = list(range(size))
        rng.shuffle(rows)
        rng.shuffle(columns)
        records = [(f"{name}-r{index}", rows[row], columns[column], cost)
                   for index, (row, column, cost) in enumerate(edges)]
        rng.shuffle(records)
        return {"name": name, "group": group, "size": size, "records": records, "budget": budget}

    diagonal = lambda size: [(i, i, 0) for i in range(size)]
    cases = []
    for count in (2, 3, 5):
        size = count + 3
        # Conflicting low-cost switches share one original assignment record. The
        # two extra roles furnish an independent gap, never a candidate oracle.
        common = diagonal(size)
        switches = [(0, i, 1) for i in range(1, count + 1)]
        returns = [(i, 0, 0) for i in range(1, count + 1)]
        extra = [(size - 2, size - 1, 4), (size - 1, size - 2, 0)]
        cases.append(case(f"shared-{count}", "shared-cut-conflict", size, common + switches + returns + extra, 6))
        # Same paid prices with genuinely independent original one-unit edits.
        independent_size = 2 * count
        disjoint = diagonal(independent_size)
        for i in range(0, independent_size, 2):
            disjoint.extend([(i, i + 1, 1), (i + 1, i, 0)])
        cases.append(case(f"spare-{count}", "ample-tight-capacity", independent_size, disjoint, 5))
    amounts = [0, 1, 1, 3, 6, 9]
    records = [(i, i, price - 3 * i - 2) for i, price in enumerate(amounts) for _ in range(2)]
    records.extend((i, i, base + amounts[(i + 2) % len(amounts)]) for i, _, base in records[::2])
    cases.append(case("parallel-signed-prices", "parallel-signed-anchor", 6, records, 8))
    cases.extend([
        case("parallel-tied", "parallel-signed-anchor", 2,
             [(0, 0, -8), (0, 0, -8), (0, 0, -7), (1, 1, 3), (0, 1, -1), (1, 0, -4)], 5),
        case("zero", "guarded-edge", 3, diagonal(3) + [(0, 1, 1), (1, 0, 0)], 0),
        case("separate-infeasible", "guarded-edge", 3, [(0, 0, -3), (1, 0, 1), (2, 1, 0), (2, 2, 4)], 4),
        case("missing-role", "guarded-edge", 2, [(0, 0, 0), (0, 1, 1)], 2),
    ])
    for instance in range(8):
        size = 4 + instance % 2
        edges = [(row, column, rng.randint(-4, 8))
                 for row in range(size) for column in range(size)
                 if row == column or rng.random() < 0.62]
        cases.append(case(f"signed-random-{instance}", "original-signed-prices", size, edges, 6))
    return cases


def guard_cases():
    parallel = [(f"w{vertex}-{price}", vertex, vertex, price)
                for vertex in range(7) for price in (0, 1)]
    return [
        {"kind": "assignment", "name": "too-many-paid-terminals", "n": 7,
         "records": parallel, "levels": [1]},
        {"kind": "assignment", "name": "duplicate-native-record", "n": 1,
         "records": [("a", 0, 0, 0), ("a", 0, 0, 1)], "levels": [1]},
        {"kind": "assignment", "name": "out-of-scope-excess", "n": 1,
         "records": [("a", 0, 0, 0)], "levels": [9]},
        {"kind": "network", "name": "out-of-scope-capacity", "n": 2,
         "arcs": [(0, 1, 33)], "terminals": [0, 1], "K": 2},
    ]


def emit(seed, destination, researcher_destination):
    from pathlib import Path
    import json

    packet = {"networks": network_cases(), "assignments": assignment_cases(seed), "guards": guard_cases()}
    destination = Path(destination)
    Path(researcher_destination)
    destination.write_text(json.dumps(packet, sort_keys=True, indent=2) + "\n")
    cases = [{"name": value["name"], "group": "directed-network", "kind": "network",
              "n": value["size"], "arcs": value["arcs"], "terminals": value["terminals"], "K": value["budget"]}
             for value in packet["networks"]]
    cases.extend({"name": value["name"], "group": value["group"], "kind": "assignment",
                  "n": value["size"], "records": value["records"], "levels": list(range(value["budget"] + 1))}
                 for value in packet["assignments"])
    Path(researcher_destination).write_text(json.dumps(cases, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    import sys

    emit(int(sys.argv[1]), *sys.argv[2:])
