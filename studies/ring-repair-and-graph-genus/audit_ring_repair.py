"""Bounded development tests against original endpoint and operation oracles."""

from collections import Counter, deque
from itertools import combinations, permutations, product
import json
import random

from ring_repair import project, solve


def native_endpoint(successor, names):
    for name in set(names):
        stations = {x for x, r in enumerate(names) if r == name}
        start = min(stations)
        at = start
        while at in stations:
            stations.remove(at)
            at = successor[at]
        if stations or at != start:
            return False
    return True


def distance(original, target):
    """Independent sorting oracle for unrestricted transposition distance."""
    state = list(original)
    steps = 0
    for i, value in enumerate(target):
        if state[i] != value:
            j = state.index(value, i + 1)
            state[i], state[j] = state[j], state[i]
            steps += 1
    return steps


def hamming(first, second):
    return sum(x != y for x, y in zip(first, second))


def original_endpoints(instance):
    original, names, flags = (instance[key] for key in ("successor", "ring", "editable"))
    editable = [x for x, yes in enumerate(flags) if yes]
    for values in permutations(original[x] for x in editable):
        endpoint = list(original)
        for x, y in zip(editable, values):
            endpoint[x] = y
        if native_endpoint(endpoint, names):
            yield endpoint


def ring_order_endpoints(instance):
    """Independent alternative for larger inputs with many small rings."""
    original, names, flags = (instance[key] for key in ("successor", "ring", "editable"))
    groups = [[x for x, label in enumerate(names) if label == name] for name in sorted(set(names))]
    for choices in product(*(permutations(group[1:]) for group in groups)):
        endpoint = [-1] * len(original)
        for group, choice in zip(groups, choices):
            order = (group[0],) + choice
            for x, y in zip(order, order[1:] + order[:1]):
                endpoint[x] = y
        if all(flags[x] or y == original[x] for x, y in enumerate(endpoint)):
            yield endpoint


def bfs(instance):
    original, names, flags = (instance[key] for key in ("successor", "ring", "editable"))
    start = tuple(original)
    distances = {start: 0}
    queue = deque([start])
    legal_swaps = list(combinations((x for x, yes in enumerate(flags) if yes), 2))
    first = None
    min_hamming = None
    while queue:
        state = queue.popleft()
        steps = distances[state]
        if native_endpoint(state, names):
            first = steps if first is None else first
            changes = hamming(start, state)
            min_hamming = changes if min_hamming is None else min(min_hamming, changes)
        for x, y in legal_swaps:
            after = list(state)
            after[x], after[y] = after[y], after[x]
            after = tuple(after)
            if after not in distances:
                distances[after] = steps + 1
                queue.append(after)
    return (first, min_hamming), len(distances)


def check_witness(instance, answer, optimum=None):
    original, labels, flags = (instance[key] for key in ("successor", "ring", "editable"))
    assert answer["status"] == "optimal", (instance, answer)
    final = list(original)
    touched = set()
    for x, y in answer["swaps"]:
        assert x != y and flags[x] and flags[y]
        final[x], final[y] = final[y], final[x]
        touched.update((x, y))
    assert final == answer["successor"] and native_endpoint(final, labels)
    changed = [x for x, y in enumerate(final) if y != original[x]]
    assert changed == answer["changed_slots"] and set(changed) == touched
    counts = (len(answer["swaps"]), len(changed))
    assert counts == (answer["swap_count"], answer["changed_count"])
    assert counts[0] == distance(original, final)
    if optimum is not None:
        assert counts == optimum, (instance, answer, optimum)
    return counts


def original_cycles(successor):
    pending = set(range(len(successor)))
    while pending:
        x = min(pending)
        orbit = []
        while x in pending:
            pending.remove(x)
            orbit.append(x)
            x = successor[x]
        yield orbit


def forest_certificate(instance, answer):
    original, names, flags = (instance[key] for key in ("successor", "ring", "editable"))
    certificate = answer["certificate"]
    boundaries = {x for x, y in enumerate(original) if names[x] != names[y]}
    pairs = certificate["opposite_tails"]
    assert sorted(boundaries) == certificate["boundary_slots"]
    assert len(boundaries) == 2 * len(pairs) and boundaries == {x for pair in pairs for x in pair}
    provisional = list(original)
    color_components = {name: {name} for name in names}
    for x, y in pairs:
        assert names[x] == names[original[y]] and names[y] == names[original[x]]
        left, right = color_components[names[x]], color_components[names[y]]
        assert left != right
        merged = left | right
        for name in merged:
            color_components[name] = merged
        provisional[x], provisional[y] = provisional[y], provisional[x]
    claimed = [frozenset(orbit) for group in certificate["provisional_orbits"] for orbit in group]
    assert set(claimed) == {frozenset(orbit) for orbit in original_cycles(provisional)}
    assert len(claimed) == len(set(claimed))
    assert len(pairs) + len(claimed) - len(set(names)) == certificate["lower_swaps"] == answer["swap_count"]
    proper = proper_mono(original, names)
    assert {frozenset(x) for x in proper} == {frozenset(x) for x in certificate["proper_cycles"]}
    anchors = set(certificate["anchors"])
    assert len(anchors) == len(proper)
    assert all(len(anchors.intersection(orbit)) == 1 for orbit in proper)
    assert all(flags[x] for x in anchors | boundaries)
    assert answer["changed_count"] == len(boundaries) + len(proper)


def proper_mono(original, names):
    return [orbit for orbit in original_cycles(original)
            if len({names[x] for x in orbit}) == 1 and len(orbit) < names.count(names[orbit[0]])]


def check_euler(instance, target):
    """Count handles by adding ribbon edges, using explicit boundary walks."""
    original, names = instance["successor"], instance["ring"]
    directed = [(names[x], names[y], x) for x, y in enumerate(original) if names[x] != names[y]]
    if len({(u, v) for u, v, _ in directed}) != len(directed):
        return None
    turns = {(u, v): x for u, v, x in directed}
    if any((v, u) not in turns for u, v in turns):
        return None
    pairs = [(x, turns[v, u]) for (u, v), x in turns.items() if x < turns[v, u]]
    provisional = list(original)
    for x, y in pairs:
        provisional[x], provisional[y] = provisional[y], provisional[x]
    beta = [provisional.index(y) for y in target]
    vertices = list(original_cycles(beta))
    connected = {x: set(orbit) for orbit in vertices for x in orbit}
    boundary = list(beta)
    handles = 0
    for x, y in pairs:
        left, right = connected[x], connected[y]
        if left != right:
            joined = left | right
            for dart in joined:
                connected[dart] = joined
        elif not any(x in orbit and y in orbit for orbit in original_cycles(boundary)):
            handles += 1
        # Left multiplication by the new edge mate splices boundary walks.
        a, b = boundary.index(x), boundary.index(y)
        boundary[a], boundary[b] = y, x
    components = len({frozenset(orbit) for orbit in connected.values()})
    nullity = len(pairs) - len(vertices) + components
    boundary_count = sum(1 for _ in original_cycles(boundary))
    assert boundary == [original.index(y) for y in target]
    assert boundary_count == len(vertices) - len(pairs) + 2 * (nullity - handles)
    assert distance(original, target) == len(pairs) + distance(provisional, target) - 2 * (nullity - handles)
    return {"edges": len(pairs), "split_vertices": len(vertices), "components": components,
            "nullity": nullity, "genus": handles, "relative_cycles": boundary_count}


def check(instance, stats, endpoint_oracle=original_endpoints, all_anchors=False, literal=False):
    original, names, flags = (instance[key] for key in ("successor", "ring", "editable"))
    endpoints = list(endpoint_oracle(instance))
    optimum = (min((distance(original, p) for p in endpoints), default=None),
               min((hamming(original, p) for p in endpoints), default=None))
    if literal:
        bfs_optimum, states = bfs(instance)
        assert bfs_optimum == optimum
        stats["literal_bfs_cases"] += 1
        stats["literal_bfs_states"] += states
    output = solve(instance)
    stats["instances"] += 1
    stats["original_feasible_endpoints"] += len(endpoints)
    if not endpoints:
        assert output["status"] == "infeasible", (instance, output)
        if output["obstruction"] == "protected_boundary":
            x = output["slot"]
            assert not flags[x] and names[x] != names[original[x]]
        else:
            assert output["obstruction"] == "protected_proper_cycle"
            assert output["cycle"] in proper_mono(original, names) and not any(flags[x] for x in output["cycle"])
        stats["infeasible"] += 1
        return optimum
    check_witness(instance, output, optimum)
    method = output["certificate"]["method"]
    stats[method] += 1
    if method == "forest":
        forest_certificate(instance, output)
    for endpoint in endpoints:
        if check_euler(instance, endpoint) is not None:
            stats["specified_euler_checks"] += 1
    if all_anchors:
        boundaries = {x for x, y in enumerate(original) if names[x] != names[y]}
        for anchors in product(*([x for x in orbit if flags[x]] for orbit in proper_mono(original, names))):
            expected = boundaries | set(anchors)
            for endpoint in endpoints:
                projected = project(original, names, flags, endpoint, anchors)
                assert native_endpoint(projected, names)
                assert {x for x, y in enumerate(projected) if y != original[x]} == expected
                assert distance(original, projected) <= distance(original, endpoint)
                stats["projection_checks"] += 1
    return optimum


def integer_partitions(n, minimum=1):
    if n == 0:
        yield ()
    for part in range(minimum, n + 1):
        for tail in integer_partitions(n - part, part):
            yield (part,) + tail


def ring_partitions(n):
    if not n:
        yield ()
    else:
        for tail in ring_partitions(n - 1):
            for value in range(max(tail, default=-1) + 2):
                yield tail + (value,)


def native_instance(successor, ring, editable=None):
    return dict(successor=list(successor), ring=list(ring),
                editable=list(editable) if editable is not None else [True] * len(successor))


def paired_graph(edges):
    return native_instance([x ^ 1 for x in range(2 * len(edges))], [v for edge in edges for v in edge])


def forest_seed(rng):
    # Build a named forest, then choose any local provisional permutation.
    labels = [0]
    edges = []
    for node in range(1, rng.randrange(3, 13)):
        if rng.randrange(4):
            edges.append((rng.choice(labels), node))
        labels.append(node)
    darts = paired_graph(edges)["ring"]
    rng.shuffle(darts)
    for label in labels:
        darts.extend([label] * rng.randrange(1, 3))
    groups = {name: [i for i, v in enumerate(darts) if v == name] for name in labels}
    pair_slots = {v: iter(group) for v, group in groups.items()}
    pairs = [(next(pair_slots[a]), next(pair_slots[b])) for a, b in edges]
    provisional = list(range(len(darts)))
    for group in groups.values():
        values = list(group)
        rng.shuffle(values)
        for i, y in zip(group, values):
            provisional[i] = y
    for x, y in pairs:
        provisional[x], provisional[y] = provisional[y], provisional[x]
    editable = [True] * len(darts)
    for i, j in enumerate(provisional):
        if darts[i] == darts[j] and rng.randrange(3) == 0:
            editable[i] = False
    return native_instance(provisional, darts, editable)


def main():
    exhaustive = Counter()
    for n in range(6):
        for lengths in integer_partitions(n):
            original = []
            for size in lengths:
                start = len(original)
                original.extend(range(start + 1, start + size))
                original.append(start)
            for names in ring_partitions(n):
                for flags in product((False, True), repeat=n):
                    check(native_instance(original, names, flags), exhaustive,
                          all_anchors=True, literal=n <= 4)

    falsification = []
    specimens = {
        "star_boundary_and_parity": paired_graph([(0, 1), (0, 2), (0, 3)]),
        "paired_triangle_forest_formula": paired_graph([(0, 1), (1, 2), (0, 2)]),
        "single_cycle_triangle_1": native_instance([1, 2, 3, 4, 5, 0], [0, 1, 2, 0, 2, 1]),
        "single_cycle_triangle_2": native_instance([1, 2, 3, 4, 5, 0], [0, 1, 0, 2, 1, 2]),
        "single_cycle_triangle_3": native_instance([1, 2, 3, 4, 5, 0], [0, 1, 2, 1, 0, 2]),
    }
    special = Counter()
    for name, instance in specimens.items():
        optimum = check(instance, special, all_anchors=True, literal=True)
        answer = solve(instance)
        original, names = instance["successor"], instance["ring"]
        provisional = list(original)
        turns = {(names[x], names[y]): x for x, y in enumerate(original)}
        for (u, v), x in turns.items():
            if u < v:
                y = turns[v, u]
                provisional[x], provisional[y] = provisional[y], provisional[x]
        e = len(turns) // 2
        parity = (sum(1 for _ in original_cycles(original)) - len(set(names))) % 2
        falsification.append({"name": name, "instance": instance, "optimum": optimum,
                              "parity_corrected_bound": e + (parity - e) % 2,
                              "uncorrected_forest_expression": e + sum(1 for _ in original_cycles(provisional)) - len(set(names)),
                              "split_rotation": check_euler(instance, answer["successor"]),
                              "witness": answer})
    assert [item["optimum"] for item in falsification] == [(5, 6)] + [(4, 6)] * 4
    assert falsification[0]["parity_corrected_bound"] == 3
    assert [item["uncorrected_forest_expression"] for item in falsification] == [5, 6, 4, 4, 4]

    rng = random.Random(2026120701)
    seeded = Counter()
    for i in range(300):
        n = rng.randrange(6, 10)
        original = list(range(n))
        rng.shuffle(original)
        names = [rng.randrange(rng.randrange(2, 5)) for _ in original]
        flags = [rng.random() < 0.82 for _ in original]
        check(native_instance(original, names, flags), seeded, ring_order_endpoints,
              all_anchors=True, literal=(i < 20 and sum(flags) <= 7))

    large = Counter()
    for _ in range(300):
        instance = forest_seed(rng)
        answer = solve(instance)
        if answer["status"] == "infeasible":
            assert answer["obstruction"] == "protected_proper_cycle"
            assert answer["cycle"] in proper_mono(instance["successor"], instance["ring"])
            assert not any(instance["editable"][x] for x in answer["cycle"])
            large["infeasible"] += 1
        else:
            check_witness(instance, answer)
            forest_certificate(instance, answer)
            large["certificates_and_replays"] += 1
        large["instances"] += 1

    for name, graph, expected in (
        ("K5", list(combinations(range(5), 2)), (15, 20)),
        ("K3,3", list(product(range(3), range(3, 6))), (15, 18)),
    ):
        optimum = check(paired_graph(graph), special, ring_order_endpoints)
        assert optimum == expected, (name, optimum)
        special[name] = list(optimum)

    limit_instance = paired_graph(list(combinations(range(5), 2)))
    limited = solve(limit_instance, endpoint_limit=10)
    assert limited["status"] == "limit"
    assert limited["certificate"]["endpoints_checked"] == 1
    assert native_endpoint(limited["successor"], limit_instance["ring"])
    print(json.dumps({"exhaustive_through_five": exhaustive, "seeded": seeded,
                      "larger_forest_reconstruction": large, "special": special,
                      "falsification": falsification, "limit_checked": True}, indent=2))


if __name__ == "__main__":
    main()
