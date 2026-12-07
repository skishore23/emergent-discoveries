"""Exact repair of two assigned successor rings. Read one JSON instance on stdin."""
import json
import sys


def cycles(permutation):
    seen = [False] * len(permutation)
    for start in range(len(permutation)):
        if seen[start]:
            continue
        cycle = []
        current = start
        while not seen[current]:
            seen[current] = True
            cycle.append(current)
            current = permutation[current]
        yield cycle


def inverse(permutation):
    result = [0] * len(permutation)
    for source, destination in enumerate(permutation):
        result[destination] = source
    return result


def full_cycle_factors(permutation):
    """Return full cycles left, right whose composition is permutation (even)."""
    left = list(range(len(permutation)))
    right = left.copy()
    blocks = []
    even_cycles = []
    for cycle in cycles(permutation):
        length = len(cycle)
        if length % 2 == 0:
            even_cycles.append(cycle)
            continue
        step = (length + 1) // 2
        for i, label in enumerate(cycle):
            left[label] = right[label] = cycle[(i + step) % length]
        blocks.append(cycle[0])

    if len(even_cycles) % 2:
        raise ValueError("even permutation required")
    for i in range(0, len(even_cycles), 2):
        first, second = even_cycles[i:i + 2]
        base = [first[0], second[0], first[1], second[1]]
        for j, label in enumerate(base):
            left[label] = right[label] = base[(j + 1) % 4]
        for cycle in (first, second):
            for j in range(2, len(cycle), 2):
                a, u, v = cycle[j - 1:j + 2]
                b = right[a]
                # Compose left on the right and right on the left by (b v u).
                left[b], left[v], left[u] = v, u, left[b]
                right[a], right[v], right[u] = v, u, b
        blocks.append(first[0])

    predecessor = inverse(right)
    if blocks:
        anchor = blocks[0]
        for label in blocks[1:]:
            a, b = predecessor[anchor], predecessor[label]
            left[anchor], left[label] = left[label], left[anchor]
            right[a], right[b] = right[b], right[a]
            predecessor[anchor], predecessor[label] = b, a
    return left, right


def validate(instance):
    if not isinstance(instance, dict):
        raise ValueError("expected an object")
    initial = instance.get("successor")
    ring = instance.get("ring")
    editable = instance.get("editable")
    if not all(isinstance(array, list) for array in (initial, ring, editable)):
        raise ValueError("successor, ring and editable must be arrays")
    n = len(initial)
    if len(ring) != n or len(editable) != n:
        raise ValueError("arrays must have equal lengths")
    found = [False] * n
    for label in initial:
        if type(label) is not int or not 0 <= label < n or found[label]:
            raise ValueError("successor must be a permutation of station IDs")
        found[label] = True
    if any(type(label) is not int or label not in (0, 1) for label in ring):
        raise ValueError("ring IDs must be integers 0 and 1")
    if 0 not in ring or 1 not in ring:
        raise ValueError("both rings must be nonempty")
    if any(type(flag) is not bool for flag in editable):
        raise ValueError("editable flags must be booleans")
    return initial, ring, editable


def solve(instance):
    initial, ring, editable = validate(instance)
    mono = [[], []]
    a_tails = []
    b_tails = []
    shift = []
    mixed_count = 0
    for cycle in cycles(initial):
        boundaries = [station for station in cycle if ring[station] != ring[initial[station]]]
        if not boundaries:
            slot = next((station for station in cycle if editable[station]), None)
            mono[ring[cycle[0]]].append((cycle[0], slot))
            continue
        for station in boundaries:
            if not editable[station]:
                return {"status": "infeasible", "obstruction": "protected_boundary", "station": station}
        mixed_count += 1
        # Rotate the boundary list so that the first run ends in ring A.
        start = ring[boundaries[0]]
        offset = len(a_tails)
        pair_count = len(boundaries) // 2
        for i in range(pair_count):
            a_tails.append(boundaries[(start + 2 * i) % len(boundaries)])
            b_tails.append(boundaries[(start + 2 * i + 1) % len(boundaries)])
            shift.append(offset + (i + 1) % pair_count)

    for group in mono:
        if mixed_count or len(group) > 1:
            for representative, slot in group:
                if slot is None:
                    return {
                        "status": "infeasible",
                        "obstruction": "protected_monochromatic_cycle",
                        "station": representative,
                    }

    target = initial.copy()
    swaps = []

    def swap(a, b):
        swaps.append([a, b])
        target[a], target[b] = target[b], target[a]

    if mixed_count:
        r = len(shift)
        correction = (r - mixed_count) % 2
        parity_permutation = list(range(r))
        if correction:
            parity_permutation[0], parity_permutation[1] = 1, 0
        even = [shift[parity_permutation[i]] for i in range(r)]
        x_cycle, v_cycle = full_cycle_factors(even)
        y_cycle = [parity_permutation[v_cycle[parity_permutation[i]]] for i in range(r)]

        reverse_shift = inverse(shift)
        relative = [0] * (2 * r)
        for i in range(r):
            relative[i] = r + reverse_shift[x_cycle[i]]
            relative[r + i] = y_cycle[i]
        tails = a_tails + b_tails
        for cycle in cycles(relative):
            for a, b in zip(cycle, cycle[1:]):
                swap(tails[a], tails[b])
        for tails_for_ring, group in zip((a_tails, b_tails), mono):
            for _, slot in group:
                swap(tails_for_ring[0], slot)
    else:
        for group in mono:
            if len(group) > 1:
                for _, slot in group[1:]:
                    swap(group[0][1], slot)

    changed = [station for station, successor in enumerate(target) if successor != initial[station]]
    return {
        "status": "optimal",
        "swap_count": len(swaps),
        "changed_count": len(changed),
        "swaps": swaps,
        "changed": changed,
        "successor": target,
    }


if __name__ == "__main__":
    try:
        print(json.dumps(solve(json.load(sys.stdin))))
    except ValueError as error:
        print(json.dumps({"status": "invalid", "error": str(error)}))
        sys.exit(2)
