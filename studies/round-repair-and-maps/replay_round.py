"""Independent original-semantics oracle and native witness checker."""

from collections import Counter, deque
from math import gcd

from named_matchings import matchings, profile


def orbit(start, successor):
    recovered = []
    current = start
    while not recovered or current != start:
        recovered.append(current)
        current = successor[current]
    return recovered


def orbits(successor):
    unused = set(range(len(successor)))
    recovered = []
    while unused:
        current = orbit(min(unused), successor)
        unused.difference_update(current)
        recovered.append(current)
    return recovered


def canonical_rotation(degrees):
    successor = []
    for degree in degrees:
        start = len(successor)
        successor.extend(range(start + 1, start + degree))
        successor.append(start)
    return successor


def paired_permutation(size, swaps):
    partner = list(range(size))
    for x, y in swaps:
        partner[x], partner[y] = y, x
    return partner


def original_permutation(a, b):
    station_of_reading = {reading: station for station, reading in enumerate(a)}
    return [station_of_reading[reading] for reading in b]


def min_round(a, b, period):
    original = original_permutation(a, b)
    target = (period,) * (len(a) // period)
    best = None
    tested = 0
    for plan in matchings(list(range(len(a)))):
        if best is not None and len(plan) >= best:
            continue
        repaired = [original[i] for i in paired_permutation(len(a), plan)]
        tested += 1
        if profile(repaired) == target:
            best = len(plan)
    return best, tested


def traversable(rotation, pairing):
    neighbors = [[] for _ in rotation]
    for dart, after in enumerate(rotation):
        neighbors[dart].append(after)
        neighbors[after].append(dart)
        neighbors[dart].append(pairing[dart])
    found = set()
    pending = deque([0])
    while pending:
        dart = pending.popleft()
        if dart not in found:
            found.add(dart)
            pending.extend(neighbors[dart])
    return len(found) == len(rotation)


def actual_faces(rotation, pairing):
    # Each step crosses an edge when paired, then turns around its endpoint.
    successors = [rotation[mate] for mate in pairing]
    return profile(successors)


def map_exists(degrees, perimeters, edges, genus=None):
    if sum(degrees) != sum(perimeters) or sum(degrees) < 2 * edges:
        return False, 0
    surface_chi = len(degrees) - edges + len(perimeters)
    if surface_chi > 2 or surface_chi % 2:
        return False, 0
    if genus is not None and surface_chi != 2 - 2 * genus:
        return False, 0
    rotation = canonical_rotation(degrees)
    target = tuple(sorted(perimeters))
    tested = 0
    for plan in matchings(list(range(len(rotation)))):
        if len(plan) != edges:
            continue
        paired = paired_permutation(len(rotation), plan)
        tested += 1
        if actual_faces(rotation, paired) == target and traversable(rotation, paired):
            return True, tested
    return False, tested


def check_native(a, b, period, budget, result):
    n = len(a)
    swaps = result["swaps"]
    assert len(swaps) <= budget
    endpoints = [station for pair in swaps for station in pair]
    assert all(len(pair) == 2 for pair in swaps)
    assert all(type(i) is int and 0 <= i < n for i in endpoints)
    assert len(endpoints) == len(set(endpoints))
    permutation = paired_permutation(n, swaps)
    fixed = [b[i] for i in permutation]
    assert fixed == result["repaired"]
    assert profile(original_permutation(a, fixed)) == (period,) * (n // period)
    modulus = result["modulus"]
    assert type(modulus) is int and modulus >= n
    offsets = result["offsets"]
    stations = result["station_coordinates"]
    observations = dict(result["observation_coordinates"])
    assert len(offsets) == 2 and len(stations) == len(observations) == n
    assert len(result["observation_coordinates"]) == n and set(observations) == set(a)
    assert len(set(stations)) == len(set(observations.values())) == n
    assert all(type(x) is int and 0 <= x < modulus for x in (*offsets, *stations, *observations.values()))
    assert modulus // gcd(offsets[1] - offsets[0], modulus) == period
    for readings, offset in zip((a, fixed), offsets, strict=True):
        assert all((stations[index] + offset) % modulus == observations[value]
                   for index, value in enumerate(readings))


def check_map(degrees, perimeters, edges, genus, result):
    size = sum(degrees)
    rotation, pairing = result["rotation"], result["pairing"]
    assert len(rotation) == len(pairing) == size
    for permutation in (rotation, pairing):
        assert all(type(x) is int for x in permutation)
        assert set(permutation) == set(range(size))
    assert all(pairing[mate] == i for i, mate in enumerate(pairing))
    assert sum(i < mate for i, mate in enumerate(pairing)) == edges
    assert profile(rotation) == tuple(sorted(degrees))
    assert actual_faces(rotation, pairing) == tuple(sorted(perimeters))
    assert traversable(rotation, pairing)
    found_genus = (2 - len(degrees) + edges - len(perimeters)) // 2
    assert result["genus"] == found_genus
    assert genus is None or found_genus == genus


def check_succinct(result, degrees, edges, connected, perimeters=None, period=None):
    rotation, pairing, gaps = (result[key] for key in ("rotation", "pairing", "gaps"))
    assert len(rotation) == len(pairing) == len(gaps) == 2 * edges
    for permutation in (rotation, pairing):
        assert all(type(x) is int for x in permutation)
        assert set(permutation) == set(range(2 * edges))
    assert all(pairing[mate] == i and mate != i for i, mate in enumerate(pairing))
    assert all(type(gap) is int and gap > 0 for gap in gaps)
    assert tuple(sum(gaps[d] for d in vertex) for vertex in orbits(rotation)) == tuple(degrees)
    if connected:
        assert traversable(rotation, pairing)

    # Cross then turn. In this convention the outgoing segment starts
    # at the opposite dart; this assignment is independent of its index.
    face_steps = [rotation[mate] for mate in pairing]
    lengths = [sum(gaps[pairing[d]] for d in face) for face in orbits(face_steps)]
    if period is not None:
        assert all(length == period for length in lengths)
    else:
        assert Counter(lengths) == Counter(perimeters)
