"""Exact single-round repair and connected map realization (JSON CLI)."""

from collections import Counter, deque
from itertools import permutations
import json
import sys


def cycles(permutation):
    seen = set()
    result = []
    for start in range(len(permutation)):
        if start in seen:
            continue
        orbit = []
        while start not in seen:
            orbit.append(start)
            seen.add(start)
            start = permutation[start]
        result.append(orbit)
    return result


def compositions(total, ceilings, prefix=()):
    if not ceilings:
        if total == 0:
            yield prefix
        return
    lower = max(1, total - sum(ceilings[1:]))
    upper = min(ceilings[0], total - len(ceilings) + 1)
    for count in range(lower, upper + 1):
        yield from compositions(total - count, ceilings[1:], prefix + (count,))


def matchings(darts):
    if not darts:
        yield ()
        return
    first, *rest = darts
    for index, second in enumerate(rest):
        for tail in matchings(rest[:index] + rest[index + 1:]):
            yield ((first, second),) + tail


def transportation(rows, columns, incidence):
    """Integral Edmonds–Karp, with a separate edge for each segment."""
    if min((*rows, *columns), default=0) < 0 or sum(rows) != sum(columns):
        return None
    source, sink = len(rows) + len(columns), len(rows) + len(columns) + 1
    graph = [[] for _ in range(sink + 1)]

    def add(u, v, capacity):
        forward = [v, capacity, len(graph[v])]
        graph[u].append(forward)
        graph[v].append([u, 0, len(graph[u]) - 1])
        return forward

    total = sum(rows)
    for u, supply in enumerate(rows):
        add(source, u, supply)
    for v, demand in enumerate(columns, len(rows)):
        add(v, sink, demand)
    segment_edges = [add(u, len(rows) + v, total) for u, v in incidence]
    remaining = total
    while remaining:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for edge in graph[u]:
                v, capacity, _ = edge
                if capacity and v not in parent:
                    parent[v] = (u, edge)
                    queue.append(v)
        if sink not in parent:
            return None
        path = []
        v = sink
        while v != source:
            u, edge = parent[v]
            path.append(edge)
            v = u
        amount = min(edge[1] for edge in path)
        for edge in path:
            v, _, reverse = edge
            edge[1] -= amount
            graph[v][reverse][1] += amount
        remaining -= amount
    return tuple(1 + total - edge[1] for edge in segment_edges)


def connected(rotation, pairing):
    seen, pending = {0}, [0]
    while pending:
        dart = pending.pop()
        for neighbor in (rotation[dart], pairing[dart]):
            if neighbor not in seen:
                seen.add(neighbor)
                pending.append(neighbor)
    return len(seen) == len(rotation)


def skeletons(degrees, edges, face_count, require_connected=False):
    for counts in compositions(2 * edges, degrees):
        vertices, rotation = [], []
        for vertex, count in enumerate(counts):
            start = len(rotation)
            vertices.extend([vertex] * count)
            rotation.extend(range(start + 1, start + count))
            rotation.append(start)
        for pairs in matchings(list(range(2 * edges))):
            pairing = list(range(2 * edges))
            for a, b in pairs:
                pairing[a], pairing[b] = b, a
            faces = cycles([pairing[next_dart] for next_dart in rotation])
            if len(faces) != face_count:
                continue
            if require_connected and not connected(rotation, pairing):
                continue
            face_of = [None] * (2 * edges)
            for face, darts in enumerate(faces):
                for dart in darts:
                    face_of[dart] = face
            yield rotation, pairing, tuple(zip(vertices, face_of)), counts, tuple(map(len, faces))


def realize(skeleton, degrees, perimeters):
    rotation, pairing, incidence, counts, face_sizes = skeleton
    rows = [a - b for a, b in zip(degrees, counts)]
    columns = [a - b for a, b in zip(perimeters, face_sizes)]
    gaps = transportation(rows, columns, incidence)
    if gaps is None:
        return None
    return {"rotation": rotation, "pairing": pairing, "gaps": gaps}


def repair_kernel(histogram, period, budget):
    """Integer length/count mapping. No iteration over stations."""
    n = sum(length * count for length, count in histogram.items())
    budget = min(budget, n // 2)
    required = sum(count for length, count in histogram.items() if length != period)
    if not required:
        return {"active_lengths": (), "rotation": [], "pairing": [], "gaps": ()}
    if required > 2 * budget:
        return None
    mandatory = tuple(length for length, count in histogram.items()
                      if length != period for _ in range(count))
    mandatory_total = sum(mandatory)
    for edges in range((required + 1) // 2, budget + 1):
        for extra in range(min(histogram.get(period, 0), 2 * edges - required) + 1):
            degrees = mandatory + (period,) * extra
            face_count = mandatory_total // period + extra
            if not 1 <= face_count <= 2 * edges:
                continue
            for skeleton in skeletons(degrees, edges, face_count):
                answer = realize(skeleton, degrees, (period,) * face_count)
                if answer is not None:
                    return {"active_lengths": degrees, **answer}
    return None


def repair_profile(length_counts, period, budget):
    """JSON-friendly succinct entry point with a list of [length, count] pairs."""
    if not isinstance(length_counts, list) or not length_counts:
        raise ValueError("expected a nonempty list of length/count pairs")
    histogram = {}
    for entry in length_counts:
        if (not isinstance(entry, list) or len(entry) != 2
                or not all(map(positive, entry)) or entry[0] < 2 or entry[0] in histogram):
            raise ValueError("expected distinct cycle lengths ≥2 with positive integer counts")
        length, count = entry
        histogram[length] = count
    size = sum(length * count for length, count in histogram.items())
    if not positive(period) or period < 2 or size % period:
        raise ValueError("period must be at least two and divide input size")
    if type(budget) is not int or budget < 0:
        raise ValueError("budget must be a nonnegative integer")
    return repair_kernel(histogram, period, budget)


def positive(value):
    return type(value) is int and value > 0


def native_input(a, b, period, budget):
    if not isinstance(a, list) or not isinstance(b, list):
        raise ValueError("expected station-indexed arrays")
    if any(type(label) not in (int, str) for label in a + b):
        raise ValueError("observations must be integer or string labels")
    n = len(a)
    if len(set(a)) != n or len(b) != n or set(a) != set(b):
        raise ValueError("arrays must be bijections onto one observation set")
    if any(x == y for x, y in zip(a, b)):
        raise ValueError("input channels share a reading at a station")
    if not positive(period) or period < 2 or n < period or n % period:
        raise ValueError("period must be at least two and divide input size")
    if type(budget) is not int or budget < 0:
        raise ValueError("budget must be a nonnegative integer")
    inverse = {label: station for station, label in enumerate(a)}
    return [inverse[label] for label in b]


def repair(a, b, period, budget):
    original = native_input(a, b, period, budget)
    groups = {}
    for orbit in cycles(original):
        groups.setdefault(len(orbit), []).append(orbit)
    answer = repair_kernel({length: len(group) for length, group in groups.items()},
                           period, budget)
    if answer is None:
        return None
    endpoints = [None] * len(answer["pairing"])
    consumed = Counter()
    for length, darts in zip(answer["active_lengths"], cycles(answer["rotation"])):
        orbit = groups[length][consumed[length]]
        consumed[length] += 1
        index = 0
        for dart in darts:
            endpoints[dart] = orbit[index]
            index += answer["gaps"][dart]
    swaps = []
    repaired = b.copy()
    perm = original.copy()
    for dart, mate in enumerate(answer["pairing"]):
        if dart < mate:
            u, v = endpoints[dart], endpoints[mate]
            swaps.append((u, v))
            repaired[u], repaired[v] = repaired[v], repaired[u]
            perm[u], perm[v] = perm[v], perm[u]
    q = len(a) // period
    coordinate = [None] * len(a)
    for j, orbit in enumerate(cycles(perm)):
        for i, station in enumerate(orbit):
            coordinate[station] = j + i * q
    return {"swaps": swaps, "repaired": repaired, "modulus": len(a),
            "offsets": [0, q], "station_coordinates": coordinate,
            "observation_coordinates": list(zip(a, coordinate))}


def map_kernel(degrees, perimeters, edges, genus=None):
    if not degrees or not perimeters or not all(map(positive, (*degrees, *perimeters))):
        raise ValueError("map margins must be nonempty positive integer lists")
    if not positive(edges):
        raise ValueError("connected map requires at least one ordinary edge")
    if genus is not None and (type(genus) is not int or genus < 0):
        raise ValueError("genus must be a nonnegative integer")
    chi = len(degrees) - edges + len(perimeters)
    if (sum(degrees) != sum(perimeters) or sum(degrees) < 2 * edges
            or chi > 2 or chi % 2 or (genus is not None and chi != 2 - 2 * genus)):
        return None
    for skeleton in skeletons(degrees, edges, len(perimeters), True):
        assignments = ([tuple(perimeters)] if len(set(perimeters)) == 1
                       else permutations(perimeters))
        for assignment in assignments:
            answer = realize(skeleton, degrees, assignment)
            if answer is not None:
                return {"genus": (2 - chi) // 2, **answer}
    return None


def realize_map(degrees, perimeters, edges, genus=None):
    answer = map_kernel(degrees, perimeters, edges, genus)
    if answer is None:
        return None
    rotation, pairing = answer["rotation"].copy(), answer["pairing"].copy()
    for dart, gap in enumerate(answer["gaps"]):
        if gap > 1:
            first, next_dart = len(rotation), rotation[dart]
            rotation[dart] = first
            rotation.extend(range(first + 1, first + gap - 1))
            rotation.append(next_dart)
            pairing.extend(range(first, first + gap - 1))
    return {"rotation": rotation, "pairing": pairing, "genus": answer["genus"]}


if __name__ == "__main__":
    operation = {"repair": repair, "repair-profile": repair_profile,
                 "map": realize_map, "map-profile": map_kernel}[sys.argv[1]]
    print(json.dumps(operation(**json.load(sys.stdin))))
