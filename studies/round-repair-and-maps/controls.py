"""Development-only reference decisions and independent witness checks."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd


def profile(permutation):
    pending = set(range(len(permutation)))
    lengths = []
    while pending:
        point = next(iter(pending))
        length = 0
        while point in pending:
            pending.remove(point)
            point = permutation[point]
            length += 1
        lengths.append(length)
    return tuple(sorted(lengths, reverse=True))


def native_permutation(lengths):
    permutation = []
    for length in lengths:
        start = len(permutation)
        permutation.extend(range(start + 1, start + length))
        permutation.append(start)
    return permutation


def native_exhaustive(permutation, target, limit):
    """Station matching search, simultaneously records the first exact budget."""
    count = 0
    best = limit + 1
    target = tuple(sorted(target, reverse=True))
    working = list(permutation)

    def search(available, swaps):
        nonlocal count, best
        if swaps >= best:
            return
        if not available or swaps == limit:
            count += 1
            if profile(working) == target:
                best = swaps
            return
        u, *remaining = available
        search(remaining, swaps)
        for index, v in enumerate(remaining):
            working[u], working[v] = working[v], working[u]
            search(remaining[:index] + remaining[index + 1:], swaps + 1)
            working[u], working[v] = working[v], working[u]

    search(list(range(len(permutation))), 0)
    return (best if best <= limit else None), count


def period_two(lengths):
    counts = Counter(lengths)
    if any(length % 2 and count % 2 for length, count in counts.items()):
        return None
    return sum(count * ((length - 2) // 2) if length % 2 == 0
               else (count // 2) * length for length, count in counts.items())


@cache
def partitions(n, largest):
    if n == 0:
        return ((),)
    return tuple((first,) + tail for first in range(min(n, largest), 0, -1)
                 for tail in partitions(n - first, first))


@cache
def cells(shape):
    return frozenset((r, c) for r, length in enumerate(shape) for c in range(length))


@cache
def character(shape, cycle_type):
    """Murnaghan–Nakayama using explicit connected skew diagrams."""
    if not cycle_type:
        return int(not shape)
    value = 0
    for subshape in partitions(sum(shape) - cycle_type[0], shape[0]):
        if not cells(subshape) <= cells(shape):
            continue
        strip = cells(shape) - cells(subshape)
        if any({(r + 1, c), (r, c + 1), (r + 1, c + 1)} <= strip for r, c in strip):
            continue
        start = next(iter(strip))
        seen, todo = {start}, [start]
        while todo:
            r, c = todo.pop()
            for point in ((r-1,c), (r+1,c), (r,c-1), (r,c+1)):
                if point in strip and point not in seen:
                    seen.add(point)
                    todo.append(point)
        if seen == strip:
            sign = (-1) ** (len({r for r, _ in strip}) - 1)
            value += sign * character(subshape, cycle_type[1:])
    return value


def class_product(lengths, target, edges):
    """Positive iff the corresponding class-multiplication coefficient is positive."""
    n = sum(lengths)
    terms = (tuple(sorted(lengths, reverse=True)), (2,) * edges + (1,) * (n - 2 * edges),
             tuple(sorted(target, reverse=True)))
    score = Fraction(0)
    for shape in partitions(n, n):
        a, b, c = (character(shape, term) for term in terms)
        if a and b and c:
            score += Fraction(a * b * c, character(shape, (1,) * n))
    return score > 0


def check_native(a, b, period, budget, answer):
    n = len(a)
    used = set()
    repaired = list(b)
    assert len(answer["swaps"]) <= budget
    for u, v in answer["swaps"]:
        assert 0 <= u < n and 0 <= v < n and u != v and not {u, v} & used
        used.update((u, v))
        repaired[u], repaired[v] = repaired[v], repaired[u]
    assert repaired == answer["repaired"]
    mod = answer["modulus"]
    offsets = answer["offsets"]
    assert mod > 0 and mod // gcd(mod, offsets[1] - offsets[0]) == period
    coords = answer["station_coordinates"]
    readings = dict(answer["observation_coordinates"])
    assert len(coords) == len(set(coords)) == n
    assert set(readings) == set(a) and len(set(readings.values())) == n
    assert all(0 <= x < mod for x in (*coords, *readings.values()))
    for channel, offset in zip((a, repaired), offsets):
        assert all((x + offset) % mod == readings[label] for x, label in zip(coords, channel))


def check_map(degrees, perimeters, edges, answer):
    rotation, pairing = answer["rotation"], answer["pairing"]
    n = sum(degrees)
    assert sorted(rotation) == sorted(pairing) == list(range(n))
    assert all(pairing[pairing[i]] == i for i in range(n))
    assert sum(i != mate for i, mate in enumerate(pairing)) == 2 * edges
    assert profile(rotation) == tuple(sorted(degrees, reverse=True))
    face = [rotation[pairing[i]] for i in range(n)]  # conjugate to alpha sigma
    assert profile(face) == tuple(sorted(perimeters, reverse=True))
    seen, queue = {0}, [0]
    for i in queue:
        for j in (rotation[i], pairing[i]):
            if j not in seen:
                seen.add(j)
                queue.append(j)
    assert len(seen) == n
    assert len(degrees) - edges + len(perimeters) == 2 - 2 * answer["genus"]


def gap_enumeration(rows, columns, incidence):
    """Same endpoint information, explicit integer allocations instead of flow."""
    rows, columns = list(rows), list(columns)
    if min((*rows, *columns), default=0) < 0 or sum(rows) != sum(columns):
        return False

    def fill(index):
        if index == len(incidence):
            return not any(rows) and not any(columns)
        u, v = incidence[index]
        for value in range(min(rows[u], columns[v]) + 1):
            rows[u] -= value
            columns[v] -= value
            success = fill(index + 1)
            rows[u] += value
            columns[v] += value
            if success:
                return True
        return False

    return fill(0)


def hall_feasible(rows, columns, incidence):
    """Exact small-skeleton control with parallel incidence edges deduplicated."""
    if min((*rows, *columns), default=0) < 0 or sum(rows) != sum(columns):
        return False
    neighbors = [0] * len(rows)
    for u, v in set(incidence):
        neighbors[u] |= 1 << v
    reach = [0] * (1 << len(rows))
    supply = [0] * len(reach)
    demand = [0] * (1 << len(columns))
    for mask in range(1, len(demand)):
        bit = mask & -mask
        demand[mask] = demand[mask ^ bit] + columns[bit.bit_length() - 1]
    for mask in range(1, len(reach)):
        bit = mask & -mask
        at = bit.bit_length() - 1
        reach[mask] = reach[mask ^ bit] | neighbors[at]
        supply[mask] = supply[mask ^ bit] + rows[at]
        if supply[mask] > demand[reach[mask]]:
            return False
    return True
