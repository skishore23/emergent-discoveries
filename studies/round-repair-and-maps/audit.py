"""Exposed development audit. Reads no held-out inputs."""

from collections import Counter
from copy import deepcopy
from functools import cache
from itertools import product
import json
import random
import time

from controls import (check_map, check_native, class_product, gap_enumeration,
                      hall_feasible, native_exhaustive, native_permutation,
                      partitions, period_two, profile)
from one_round import (map_kernel, realize_map, repair, repair_kernel,
                       skeletons, transportation)


@cache
def warm_skeletons(clipped, edges, faces):
    return tuple(skeletons(clipped, edges, faces, True))


def warm_map(degrees, perimeters, edges, method):
    clipped = tuple(min(length, 2 * edges) for length in degrees)
    for _, _, incidence, counts, faces in warm_skeletons(clipped, edges, len(perimeters)):
        rows = [a-b for a, b in zip(degrees, counts)]
        columns = [a-b for a, b in zip(perimeters, faces)]
        if method(rows, columns, incidence):
            return True
    return False


def reference_maps(n, edges):
    """Enumerate full fixed-label maps with a single canonical involution."""
    from itertools import permutations
    pairing = [i ^ 1 if i < 2 * edges else i for i in range(n)]
    result = set()
    for rotation in permutations(range(n)):
        visited, queue = {0}, [0]
        for dart in queue:
            for adjacent in (pairing[dart], rotation[dart]):
                if adjacent not in visited:
                    visited.add(adjacent)
                    queue.append(adjacent)
        if len(visited) == n:
            result.add((profile(rotation), profile([rotation[i] for i in pairing])))
    return result


def timed(function, *args):
    start = time.process_time_ns()
    result = function(*args)
    return result, time.process_time_ns() - start


def run():
    randomizer = random.Random(20261206)
    counts = Counter()
    cpu = Counter()
    examples = {}
    for n in range(2, 11):
        for lengths in partitions(n, n):
            if min(lengths) < 2:
                continue
            original = native_permutation(lengths)
            a = [f"obs-{i}" for i in range(n)]
            randomizer.shuffle(a)
            b = [a[i] for i in original]
            for period in range(2, n + 1):
                if n % period:
                    continue
                target = (period,) * (n // period)
                (expected, visited), elapsed = timed(native_exhaustive, original, target, n//2)
                counts["native_leaves"] += visited
                cpu["native_exhaustive"] += elapsed
                if period == 2:
                    assert period_two(lengths) == expected
                    counts["period_two_controls"] += 1
                char_min = next((j for j in range(n//2 + 1)
                                 if class_product(lengths, target, j)), None)
                assert char_min == expected
                counts["class_product_controls"] += 1
                for budget in range(n//2 + 1):
                    result, elapsed = timed(repair, a, b, period, budget)
                    cpu["native_lift_included"] += elapsed
                    assert (result is not None) == (expected is not None and expected <= budget)
                    if result is not None:
                        check_native(a, b, period, budget, result)
                        assert len(result["swaps"]) == expected
                    counts["native_budget_decisions"] += 1
                counts["native_profiles"] += 1
    for n in range(2, 7):
        for edges in range(1, n//2 + 1):
            expected = reference_maps(n, edges)
            for degrees, perimeters in product(partitions(n, n), repeat=2):
                result, elapsed = timed(realize_map, degrees, perimeters, edges)
                cpu["map_lift_included"] += elapsed
                assert (result is not None) == ((degrees, perimeters) in expected)
                if result is not None:
                    check_map(degrees, perimeters, edges, result)
                    assert realize_map(degrees, perimeters, edges, result["genus"] + 1) is None
                counts["map_decisions"] += 1
    for _ in range(600):
        u, v = randomizer.randrange(1, 5), randomizer.randrange(1, 5)
        rows = [randomizer.randrange(5) for _ in range(u)]
        columns = [0] * v
        for _ in range(sum(rows)):
            columns[randomizer.randrange(v)] += 1
        incidence = [(i, j) for i in range(u) for j in range(v) if randomizer.randrange(2)]
        assert (transportation(rows, columns, incidence) is not None
                ) == hall_feasible(rows, columns, incidence) == gap_enumeration(rows, columns, incidence)
        counts["flow_decisions"] += 1
    for lengths, period in [((3, 5), 2), ((3, 3), 2), ((2, 2, 3, 5), 6)]:
        a = list(range(sum(lengths)))
        b = native_permutation(lengths)
        answer = repair(a, b, period, len(a)//2)
        examples[str((lengths, period))] = answer
        if answer is not None:
            for field, broken in (("swaps", [(0, 0)]), ("offsets", [0, 0]),
                                  ("repaired", []), ("station_coordinates", [0]*len(a))):
                mutation = deepcopy(answer)
                mutation[field] = broken
                try:
                    check_native(a, b, period, len(a)//2, mutation)
                except AssertionError:
                    counts["native_mutations_rejected"] += 1
                else:
                    raise AssertionError(field)
            # Exact summary reuse across a simultaneous permutation of station IDs.
            order = list(range(len(a)))
            randomizer.shuffle(order)
            back = {old: new for new, old in enumerate(order)}
            cached = deepcopy(answer)
            cached["swaps"] = [(back[u], back[v]) for u, v in answer["swaps"]]
            for key in ("repaired", "station_coordinates"):
                cached[key] = [answer[key][i] for i in order]
            check_native([a[i] for i in order], [b[i] for i in order], period, len(a)//2, cached)
            counts["native_cache_remaps"] += 1
    example_map = realize_map((3, 5), (4, 4), 2, 0)
    check_map((3, 5), (4, 4), 2, example_map)
    for field, broken in (("rotation", [0]*8), ("pairing", list(range(8))), ("genus", 1)):
        try:
            check_map((3, 5), (4, 4), 2, {**example_map, field: broken})
        except AssertionError:
            counts["map_mutations_rejected"] += 1
        else:
            raise AssertionError(field)
    for magnitude in (4, 8, 16, 64, 10**9, 10**100):
        degrees, perimeters = (magnitude-1, magnitude+1), (magnitude, magnitude)
        result, elapsed = timed(map_kernel, degrees, perimeters, 2)
        assert result is not None
        cpu["succinct_map_kernel"] += elapsed
        result, elapsed = timed(repair_kernel, Counter(degrees), magnitude, 2)
        assert result is not None
        cpu["succinct_repair_kernel"] += elapsed
        result, elapsed = timed(warm_map, degrees, perimeters, 2, hall_feasible)
        assert result
        cpu["warm_hall_decisions"] += elapsed
        if magnitude <= 64:
            result, elapsed = timed(warm_map, degrees, perimeters, 2, gap_enumeration)
            assert result
            cpu["warm_gap_decisions"] += elapsed
        counts["succinct_cases"] += 1
    print(json.dumps({"counts": counts, "process_cpu_ns": cpu, "examples": examples,
                      "map_example": example_map, "warm_cache": str(warm_skeletons.cache_info())},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
