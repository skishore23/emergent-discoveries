"""Exact minimum changed-slot revision for a fixed orientable map."""

import argparse
from collections import deque
from itertools import combinations
import json
import sys


DART_LIMIT = 400
CAP_LIMIT = 10**9
SUPPORT_LIMIT = 150_000


def integer(value, minimum, maximum):
    return type(value) is int and minimum <= value <= maximum


def cycles(permutation):
    index = [-1] * len(permutation)
    count = 0
    for first in range(len(permutation)):
        if index[first] != -1:
            continue
        dart = first
        while index[dart] == -1:
            index[dart] = count
            dart = permutation[dart]
        count += 1
    return index, count


def prepare(case):
    rotation, mate = case["rotation"], case["mate"]
    caps, old = case["caps"], case["old"]
    n = len(rotation)
    if not integer(n, 2, DART_LIMIT) or n % 2 or any(
        type(vector) is not list or len(vector) != n
        for vector in (rotation, mate, caps, old)
    ):
        raise ValueError("invalid dart arrays")
    for permutation in (rotation, mate):
        if not all(integer(dart, 0, n - 1) for dart in permutation) or len(set(permutation)) != n:
            raise ValueError("invalid permutation")
    if any(dart == partner or mate[partner] != dart for dart, partner in enumerate(mate)):
        raise ValueError("ordinary edges must pair distinct darts")
    if not all(integer(cap, 0, CAP_LIMIT) and integer(x, 0, cap) for cap, x in zip(caps, old)):
        raise ValueError("invalid slot bounds or incumbent")
    seen = {0}
    stack = [0]
    while stack:
        dart = stack.pop()
        for other in (rotation[dart], mate[dart]):
            if other not in seen:
                seen.add(other)
                stack.append(other)
    if len(seen) != n:
        raise ValueError("disconnected ordinary map")
    vertices, v = cycles(rotation)
    faces, f = cycles([mate[next_dart] for next_dart in rotation])
    donor, receiver, amount = (case[key] for key in ("donor", "receiver", "amount"))
    if not integer(donor, 0, v - 1) or not integer(receiver, 0, v - 1) or not integer(amount, 0, n * CAP_LIMIT):
        raise ValueError("invalid degree transfer")
    if donor == receiver:
        raise ValueError("donor and receiver must differ")
    arcs = []
    for slot, (vertex, face, cap, count) in enumerate(zip(vertices, faces, caps, old)):
        face += v
        if cap > count:
            arcs.append((vertex, face, cap - count, slot, 1))
        if count:
            arcs.append((face, vertex, count, slot, -1))
    return v + f, receiver, donor, amount, arcs


def breadth_first(adjacency, source):
    distance = [-1] * len(adjacency)
    parent = [None] * len(adjacency)
    distance[source] = 0
    queue = deque([source])
    while queue:
        start = queue.popleft()
        for end, edge in adjacency[start]:
            if distance[end] < 0:
                distance[end] = distance[start] + 1
                parent[end] = (start, edge)
                queue.append(end)
    return distance, parent


def path_to(parent, sink):
    path = []
    while parent[sink] is not None:
        sink, edge = parent[sink]
        path.append(edge)
    return path[::-1]


def max_flow(nodes, source, sink, amount, arcs, selected):
    """Edmonds–Karp, with independent residual pairs for named arcs."""
    adjacency = [[] for _ in range(nodes)]
    capacity = []
    originals = []
    for start, end, limit, slot, sign in arcs:
        if slot not in selected:
            continue
        edge = len(capacity)
        capacity.extend((limit, 0))
        adjacency[start].append((end, edge))
        adjacency[end].append((start, edge + 1))
        originals.append((edge, slot, sign))
    while amount:
        usable = [[(end, edge) for end, edge in row if capacity[edge]] for row in adjacency]
        distance, parent = breadth_first(usable, source)
        if distance[sink] < 0:
            return None, distance
        path = path_to(parent, sink)
        pushed = min(amount, *(capacity[edge] for edge in path))
        for edge in path:
            capacity[edge] -= pushed
            capacity[edge ^ 1] += pushed
        amount -= pushed
    return [(slot, sign * capacity[edge + 1]) for edge, slot, sign in originals], None


def solution(old, changes, **data):
    counts = list(old)
    for slot, change in changes:
        counts[slot] += change
    changed = [slot for slot, (before, after) in enumerate(zip(old, counts)) if before != after]
    return {"status": "optimal", "counts": counts, "changed": changed, "objective": len(changed), **data}


def solve(case, support_limit=SUPPORT_LIMIT):
    nodes, source, sink, amount, arcs = prepare(case)
    old = case["old"]
    if amount == 0:
        return solution(old, [], method="zero", support_queries=0)
    adjacency = [[] for _ in range(nodes)]
    for start, end, _, slot, sign in arcs:
        adjacency[start].append((end, (slot, sign)))
    distance, parent = breadth_first(adjacency, source)
    if amount == 1:
        if distance[sink] < 0:
            return {"status": "infeasible", "method": "unit", "distances": distance, "support_queries": 0}
        return solution(old, path_to(parent, sink), method="unit", distances=distance, support_queries=0)

    slots = sorted({arc[3] for arc in arcs})
    feasible, distance_cut = max_flow(nodes, source, sink, amount, arcs, set(slots))
    if feasible is None:
        return {
            "status": "infeasible", "method": "bulk",
            "reachable": [node for node, d in enumerate(distance_cut) if d >= 0],
            "support_queries": 1,
        }
    best = solution(old, feasible, method="bulk")
    queries = 1
    for size in range(distance[sink], best["objective"]):
        for support in combinations(slots, size):
            if queries >= support_limit:
                return {"status": "limit", "candidate": best["counts"], "bound": size, "support_queries": queries}
            changes, _ = max_flow(nodes, source, sink, amount, arcs, set(support))
            queries += 1
            if changes is not None:
                return solution(old, changes, method="bulk", support_queries=queries)
    best["support_queries"] = queries
    return best


def radial(edges):
    """Return rotation, involution and black-vertex IDs for ordered (black, white) incidences."""
    m = len(edges)
    if not integer(m, 1, DART_LIMIT // 2):
        raise ValueError("incidence size exceeds dart guard")
    groups = [{}, {}]
    for slot, pair in enumerate(edges):
        if type(pair) not in (list, tuple) or len(pair) != 2 or not all(type(label) in (str, int) for label in pair):
            raise ValueError("invalid incidence labels")
        for side, label in enumerate(pair):
            groups[side].setdefault(label, []).append(slot)
    successors = [[0] * m, [0] * m]
    for side, partition in enumerate(groups):
        for members in partition.values():
            for slot, following in zip(members, members[1:] + members[:1]):
                successors[side][slot] = following
    black, white = successors
    rotation = black + [0] * m
    for slot, following in enumerate(black):
        rotation[m + following] = m + white[slot]
    mate = list(range(m, 2 * m)) + list(range(m))
    vertex, _ = cycles(rotation)
    black_ids = {label: vertex[members[0]] for label, members in groups[0].items()}
    return rotation, mate, black_ids


def make_case(edges, old, caps, donor, receiver, amount):
    rotation, mate, black_ids = radial(edges)
    frozen = [0] * len(edges)
    if len(old) != len(edges) or len(caps) != len(edges):
        raise ValueError("incumbent and bound arrays must align with incidences")
    case = {
        "rotation": rotation, "mate": mate, "old": list(old) + frozen, "caps": list(caps) + frozen,
        "donor": black_ids[donor], "receiver": black_ids[receiver], "amount": amount,
    }
    prepare(case)
    return case


def cover_case(sets, elements):
    """Encode a finite set system; its nonempty declared universe is range(elements)."""
    if not integer(elements, 1, DART_LIMIT // 2) or type(sets) is not list or not sets:
        raise ValueError("invalid set system")
    for subset in sets:
        if type(subset) is not list or not all(integer(item, 0, elements - 1) for item in subset):
            raise ValueError("invalid element name")
        if len(set(subset)) != len(subset):
            raise ValueError("duplicate membership")
    edges = []
    old = []
    caps = []

    def add(vertex, face, cap, backward=False):
        edges.append((vertex, face))
        old.append(cap if backward else 0)
        caps.append(cap)

    for index in range(len(sets)):
        add("receiver", index, elements)
    for index, subset in enumerate(sets):
        for item in subset:
            add(item, index, 1, backward=True)
    for item in range(elements):
        add(item, "collector", 1)
    add("donor", "collector", elements, backward=True)
    if set().union(*map(set, sets)) != set(range(elements)):
        # This frozen bridge makes the native map connected without introducing residual arcs.
        add("receiver", "collector", 0)
    return make_case(edges, old, caps, "donor", "receiver", elements)


def decode_cover(sets, elements, counts):
    membership_count = sum(map(len, sets))
    bridge = int(set().union(*map(set, sets)) != set(range(elements)))
    expected_slots = len(sets) + membership_count + elements + 1 + bridge
    if len(counts) != 2 * expected_slots:
        raise ValueError("wrong count length for reduction")
    return [index for index in range(len(sets)) if counts[index] > 0]


def lift_cover(sets, elements, selected):
    case = cover_case(sets, elements)
    counts = list(case["old"])
    offsets = [len(sets)]
    for subset in sets:
        offsets.append(offsets[-1] + len(subset))
    for item in range(elements):
        owner = next((index for index in selected if item in sets[index]), None)
        if owner is None:
            raise ValueError("selected sets do not cover the universe")
        counts[owner] += 1
        counts[offsets[owner] + sets[owner].index(item)] -= 1
        counts[offsets[-1] + item] += 1
    counts[offsets[-1] + elements] -= elements
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("solve", "cover"))
    args = parser.parse_args()
    try:
        raw = sys.stdin.buffer.read(128 * 1024 + 1)
        if len(raw) > 128 * 1024:
            raise ValueError("input size guard")
        data = json.loads(raw)
        if args.mode == "cover":
            result = cover_case(data["sets"], data["elements"])
        else:
            result = solve(data)
    except (KeyError, TypeError, ValueError, IndexError) as error:
        parser.exit(2, f"{error}\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
