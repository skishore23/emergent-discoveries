"""Deterministic development controls in the original station domain."""
from collections import deque
from itertools import combinations, permutations
import json
import random

from two_ring import full_cycle_factors, solve


def ring_mask_if_target(successor):
    n = len(successor)
    first = {0}
    station = successor[0]
    while station != 0:
        first.add(station)
        station = successor[station]
    if len(first) == n:
        return None
    other = next(station for station in range(n) if station not in first)
    visited = 1
    station = successor[other]
    while station != other:
        visited += 1
        station = successor[station]
    if len(first) + visited != n:
        return None
    return sum(1 << station for station in first)


def bfs(initial, slots):
    edge_choices = list(combinations(slots, 2))
    queue = deque([(initial, 0)])
    seen = {initial}
    minima = {}
    while queue:
        successor, depth = queue.popleft()
        name = ring_mask_if_target(successor)
        if name is not None:
            changes = sum(a != b for a, b in zip(initial, successor))
            first, smallest = minima.get(name, (depth, changes))
            minima[name] = (first, min(smallest, changes))
        for a, b in edge_choices:
            edited = list(successor)
            edited[a], edited[b] = edited[b], edited[a]
            neighbor = tuple(edited)
            if neighbor not in seen:
                seen.add(neighbor)
                queue.append((neighbor, depth + 1))
    return minima, len(seen)


def endpoint_enumeration(initial, slots):
    minima = {}
    original_source = {value: source for source, value in enumerate(initial)}
    free_successors = [initial[slot] for slot in slots]
    for order in permutations(free_successors):
        endpoint = list(initial)
        for slot, successor in zip(slots, order):
            endpoint[slot] = successor
        name = ring_mask_if_target(endpoint)
        if name is None:
            continue
        unseen = set(slots)
        distance = len(unseen)
        while unseen:
            start = next(iter(unseen))
            station = start
            distance -= 1
            while station in unseen:
                unseen.remove(station)
                station = original_source[endpoint[station]]
        changes = sum(initial[slot] != endpoint[slot] for slot in slots)
        previous = minima.get(name, (distance, changes))
        minima[name] = (min(previous[0], distance), min(previous[1], changes))
    return minima


def check_result(initial, ring, editable, result, optimum):
    if optimum is None:
        assert result["status"] == "infeasible", (initial, ring, editable, result)
        station = result["station"]
        if result["obstruction"] == "protected_boundary":
            assert not editable[station] and ring[initial[station]] != ring[station]
        else:
            assert result["obstruction"] == "protected_monochromatic_cycle"
            component = {station}
            following = initial[station]
            while following != station:
                component.add(following)
                following = initial[following]
            assert all(not editable[i] and ring[i] == ring[station] for i in component)
            assert len(component) < ring.count(ring[station])
        return
    assert result["status"] == "optimal", (initial, ring, editable, result, optimum)
    endpoint = list(initial)
    touched = set()
    for a, b in result["swaps"]:
        assert 0 <= a < len(initial) and 0 <= b < len(initial) and a != b
        assert editable[a] and editable[b]
        endpoint[a], endpoint[b] = endpoint[b], endpoint[a]
        touched.update((a, b))
    changes = [i for i, value in enumerate(endpoint) if value != initial[i]]
    assert result["successor"] == endpoint and result["changed"] == changes
    assert touched == set(changes)
    mask = sum(1 << station for station, name in enumerate(ring) if name == ring[0])
    assert ring_mask_if_target(endpoint) == mask
    found = (len(result["swaps"]), len(changes))
    assert (result["swap_count"], result["changed_count"]) == found
    assert found == optimum, (initial, ring, editable, result, optimum)


def partitions(n, smallest=1):
    if n == 0:
        yield ()
    for part in range(smallest, n + 1):
        for suffix in partitions(n - part, part):
            yield (part,) + suffix


def canonical_initial(shape):
    result = []
    for length in shape:
        start = len(result)
        result.extend(range(start + 1, start + length))
        result.append(start)
    return tuple(result)


def factor_checks():
    count = 0
    for n in range(1, 8):
        for permutation in permutations(range(n)):
            inversions = sum(a > b for i, a in enumerate(permutation) for b in permutation[i + 1:])
            if inversions % 2:
                continue
            left, right = full_cycle_factors(permutation)
            assert tuple(left[right[i]] for i in range(n)) == permutation
            for factor in (left, right):
                spot = factor[0]
                hops = 1
                while spot != 0 and hops <= n:
                    spot = factor[spot]
                    hops += 1
                assert spot == 0 and hops == n
            count += 1
    return count


def main():
    report = {
        "factorizations": factor_checks(),
        "exhaustive_station_limit": 7,
        "exhaustive_native_instances": 0,
        "seeded_native_instances": 0,
        "seeded_lift_instances": 0,
        "literal_bfs_states": 0,
        "direct_enumeration_instances": 0,
        "malformed_instances": 0,
    }
    for n in range(2, 8):
        for shape in partitions(n):
            initial = canonical_initial(shape)
            for editable_mask in range(1 << n):
                editable = [bool(editable_mask & (1 << i)) for i in range(n)]
                slots = [i for i, flag in enumerate(editable) if flag]
                minima, state_count = bfs(initial, slots)
                report["literal_bfs_states"] += state_count
                if n <= 6:
                    assert endpoint_enumeration(initial, slots) == minima
                    report["direct_enumeration_instances"] += 1
                # Ring swaps are a symmetry, and putting station zero in ring zero
                # chooses one representative of each pair of named assignments.
                for mask in range(1, (1 << n) - 1, 2):
                    ring = [int(not (mask & (1 << i))) for i in range(n)]
                    instance = {"successor": list(initial), "ring": ring, "editable": editable}
                    result = solve(instance)
                    check_result(initial, ring, editable, result, minima.get(mask))
                    report["exhaustive_native_instances"] += 1

    randomizer = random.Random(1301)
    for trial in range(90):
        n = 8 + trial % 4
        initial = list(range(n))
        randomizer.shuffle(initial)
        ring = [0, 1] + [randomizer.randrange(2) for _ in range(n - 2)]
        randomizer.shuffle(ring)
        slots = randomizer.sample(range(n), n if trial % 15 == 0 and n == 8 else trial % 8)
        editable = [i in slots for i in range(n)]
        minima, state_count = bfs(tuple(initial), slots)
        assert endpoint_enumeration(initial, slots) == minima
        report["direct_enumeration_instances"] += 1
        report["literal_bfs_states"] += state_count
        mask = sum(1 << i for i, label in enumerate(ring) if label == ring[0])
        result = solve({"successor": initial, "ring": ring, "editable": editable})
        check_result(initial, ring, editable, result, minima.get(mask))
        report["seeded_native_instances"] += 1

    for trial in range(96):
        n = randomizer.randint(12, 1500)
        initial = list(range(n))
        randomizer.shuffle(initial)
        ring = [0, 1] + [randomizer.randrange(2) for _ in range(n - 2)]
        randomizer.shuffle(ring)
        editable = [True] * n
        boundary_count = sum(ring[i] != ring[initial[i]] for i in range(n))
        monochromatic_count = [0, 0]
        mixed_count = 0
        remaining = set(range(n))
        while remaining:
            start = next(iter(remaining))
            seen_rings = set()
            current = start
            while current in remaining:
                remaining.remove(current)
                seen_rings.add(ring[current])
                current = initial[current]
            if len(seen_rings) == 1:
                monochromatic_count[seen_rings.pop()] += 1
            else:
                mixed_count += 1
        if mixed_count:
            pairs = boundary_count // 2
            mono = sum(monochromatic_count)
            expected = (pairs + mono + (pairs - mixed_count) % 2, boundary_count + mono)
        else:
            expected = tuple(sum(k - cost for k in monochromatic_count if k > 1) for cost in (1, 0))
        result = solve({"successor": initial, "ring": ring, "editable": editable})
        check_result(initial, ring, editable, result, expected)
        report["seeded_lift_instances"] += 1

    good = {"successor": [1, 0], "ring": [0, 1], "editable": [True, True]}
    malformed = [
        None, {}, {**good, "successor": [1, 1]}, {**good, "successor": [1, -1]},
        {**good, "successor": [1, False]}, {**good, "ring": [0, 0]},
        {**good, "ring": [0, True]}, {**good, "editable": [1, 1]},
        {**good, "editable": []},
    ]
    for instance in malformed:
        try:
            solve(instance)
        except ValueError:
            report["malformed_instances"] += 1
        else:
            raise AssertionError(instance)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
