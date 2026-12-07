"""Original successor-slot repair with arbitrary named rings."""

import itertools
import json
import sys


def cycles(permutation):
    seen = [False] * len(permutation)
    result = []
    for start in range(len(permutation)):
        if seen[start]:
            continue
        cycle = []
        current = start
        while not seen[current]:
            seen[current] = True
            cycle.append(current)
            current = permutation[current]
        result.append(cycle)
    return result


def inverse(permutation):
    result = [0] * len(permutation)
    for source, target in enumerate(permutation):
        result[target] = source
    return result


def validate(instance):
    successor, ring, editable = (instance[key] for key in ("successor", "ring", "editable"))
    n = len(successor)
    if not all(isinstance(items, list) and len(items) == n for items in (successor, ring, editable)):
        raise ValueError("successor, ring, and editable must be equal-length arrays")
    if any(type(slot) is not int or not 0 <= slot < n for slot in successor) or len(set(successor)) != n:
        raise ValueError("successor must be a permutation of the station IDs")
    if any(type(name) not in (str, int) for name in ring):
        raise ValueError("ring names must be strings or integers")
    if any(type(flag) is not bool for flag in editable):
        raise ValueError("editable entries must be booleans")
    return successor, ring, editable


def support_plan(successor, ring, editable, preferred=None):
    """Return boundaries and groups (anchor, forced slots), or a named obstruction."""
    sizes = {}
    for name in ring:
        sizes[name] = sizes.get(name, 0) + 1
    boundary = [x for x, y in enumerate(successor) if ring[x] != ring[y]]
    for slot in boundary:
        if not editable[slot]:
            return {"status": "infeasible", "obstruction": "protected_boundary", "slot": slot}

    requested = None if preferred is None else set(preferred)
    if requested is not None and (len(requested) != len(preferred) or
                                  any(type(x) is not int or not 0 <= x < len(ring) for x in requested)):
        raise ValueError("anchors must be distinct original station IDs")
    groups = []
    for orbit in cycles(successor):
        name = ring[orbit[0]]
        if any(ring[x] != name for x in orbit):
            continue
        anchor = None
        if len(orbit) < sizes[name]:
            available = [x for x in orbit if editable[x]]
            if not available:
                return {"status": "infeasible", "obstruction": "protected_proper_cycle", "cycle": orbit}
            if requested is None:
                anchor = available[0]
            else:
                chosen = [x for x in available if x in requested]
                if len(chosen) != 1:
                    raise ValueError("choose exactly one editable anchor in each proper monochromatic cycle")
                anchor = chosen[0]
                requested.remove(anchor)
        groups.append((anchor, orbit))
    if requested:
        raise ValueError("anchors must belong to proper monochromatic cycles")
    return boundary, groups


def project(successor, ring, editable, endpoint, preferred=None):
    """Splice forward along original runs, with O(1) work per forced arc."""
    plan = support_plan(successor, ring, editable, preferred)
    if isinstance(plan, dict):
        return plan
    n = len(successor)
    if (len(endpoint) != n or any(type(x) is not int or not 0 <= x < n for x in endpoint)
            or len(set(endpoint)) != n):
        raise ValueError("endpoint must be a permutation of the original station IDs")
    target = list(endpoint)
    if any((not editable[x] and target[x] != successor[x]) or ring[x] != ring[target[x]]
           for x in range(n)) or len(cycles(target)) != len(set(ring)):
        raise ValueError("endpoint must be a feasible original repair")
    boundary, groups = plan
    predecessor = inverse(target)

    def swap(first, second):
        a, b = target[first], target[second]
        target[first], target[second] = b, a
        predecessor[a], predecessor[b] = second, first

    def restore(source):
        if not editable[source]:
            return
        following = successor[source]
        displaced = predecessor[following]
        if displaced == source:
            return
        # After the split, the part containing following also contains the
        # protected chain from following to the next editable original slot.
        attachment = following
        while not editable[attachment]:
            attachment = successor[attachment]
        swap(source, displaced)
        swap(attachment, displaced)

    # Each boundary points to the head of one original run.
    boundary_set = set(boundary)
    for tail in boundary:
        source = successor[tail]
        while source not in boundary_set:
            restore(source)
            source = successor[source]
    for anchor, orbit in groups:
        if anchor is None:
            # The target has no transitions between this ring and any other ring.
            for source in orbit:
                target[source] = successor[source]
        else:
            source = successor[anchor]
            while source != anchor:
                restore(source)
                source = successor[source]
    return target


def opposite_pairs(successor, ring, boundary):
    directed = {}
    for slot in boundary:
        key = (ring[slot], ring[successor[slot]])
        if key in directed:
            return None
        directed[key] = slot
    pairs = []
    for (source, target), slot in directed.items():
        opposite = directed.get((target, source))
        if opposite is None:
            return None
        if slot < opposite:
            pairs.append((slot, opposite))
    return pairs


def is_forest(ring, pairs):
    neighbors = {}
    for first, second in pairs:
        u, v = ring[first], ring[second]
        neighbors.setdefault(u, []).append(v)
        neighbors.setdefault(v, []).append(u)
    seen = set()
    for root in neighbors:
        if root in seen:
            continue
        stack = [(root, None)]
        seen.add(root)
        while stack:
            node, parent = stack.pop()
            for neighbor in neighbors[node]:
                if neighbor == parent:
                    continue
                if neighbor in seen:
                    return False
                seen.add(neighbor)
                stack.append((neighbor, node))
    return True


def result(successor, target, swaps, certificate, status="optimal"):
    changed = [slot for slot, value in enumerate(target) if value != successor[slot]]
    return {"status": status, "swap_count": len(swaps), "changed_count": len(changed),
            "changed_slots": changed, "swaps": swaps, "successor": target,
            "certificate": certificate}


def relative_cycles(successor_inverse, target):
    return cycles([successor_inverse[value] for value in target])


def solve(instance, endpoint_limit=100_000):
    successor, ring, editable = validate(instance)
    plan = support_plan(successor, ring, editable, instance.get("anchors"))
    if isinstance(plan, dict):
        return plan
    boundary, groups = plan
    anchors = [anchor for anchor, _ in groups if anchor is not None]
    support = set(boundary + anchors)
    certificate = {"boundary_slots": boundary, "anchors": anchors,
                   "proper_cycles": [orbit for anchor, orbit in groups if anchor is not None]}
    pairs = opposite_pairs(successor, ring, boundary)
    if pairs is not None and is_forest(ring, pairs):
        provisional = list(successor)
        for x, y in pairs:
            provisional[x], provisional[y] = provisional[y], provisional[x]
        per_ring = {}
        for orbit in cycles(provisional):
            per_ring.setdefault(ring[orbit[0]], []).append(orbit)
        joins = []
        for orbits in per_ring.values():
            if len(orbits) <= 1:
                continue
            representatives = [next(x for x in orbit if x in support) for orbit in orbits]
            first = representatives[0]
            for other in representatives[1:]:
                joins.append((first, other))
                provisional[first], provisional[other] = provisional[other], provisional[first]
        certificate.update(method="forest", opposite_tails=pairs,
                           provisional_orbits=list(per_ring.values()),
                           lower_swaps=len(pairs) + sum(len(orbits) - 1 for orbits in per_ring.values()))
        return result(successor, provisional, pairs + joins, certificate)

    # Enumerate complete cyclic orders of the retained paths, with a fixed
    # first tail per ring to remove cyclic rotations of the order.
    head_of = {}
    for previous_tail in support:
        head = successor[previous_tail]
        tail = head
        while tail not in support:
            tail = successor[tail]
        head_of[tail] = head
    by_ring = {}
    for tail in range(len(ring)):
        if tail in support:
            by_ring.setdefault(ring[tail], []).append(tail)
    target = list(successor)

    def assign(order):
        for x, y in zip(order, order[1:] + order[:1]):
            target[x] = head_of[y]

    endpoint_limit = min(endpoint_limit, 2_000_000 // max(1, len(successor)))
    count = 1
    for tails in by_ring.values():
        assign(tails)
        for factor in range(2, len(tails)):
            if count <= endpoint_limit:
                count *= factor
    successor_inverse = inverse(successor)
    best_target = list(target)
    best_cycles = relative_cycles(successor_inverse, target)
    if count <= endpoint_limit:
        orders = (itertools.permutations(tails[1:]) for tails in by_ring.values())
        for choices in itertools.product(*orders):
            for tails, choice in zip(by_ring.values(), choices):
                assign((tails[0],) + choice)
            correction = relative_cycles(successor_inverse, target)
            if len(correction) > len(best_cycles):
                best_cycles, best_target = correction, list(target)
    status = "optimal" if count <= endpoint_limit else "limit"
    certificate.update(method="projected_endpoint_enumeration", endpoint_limit=endpoint_limit,
                       endpoints_checked=count if status == "optimal" else 1)
    swaps = [(x, y) for orbit in best_cycles for x, y in zip(orbit, orbit[1:])]
    return result(successor, best_target, swaps, certificate, status)


def main():
    try:
        instance = json.load(sys.stdin)
        if not isinstance(instance, dict):
            raise ValueError("input must be a JSON object")
        if "endpoint" in instance:
            successor, ring, editable = validate(instance)
            preferred = instance.get("anchors")
            target = project(successor, ring, editable, instance["endpoint"], preferred)
            if isinstance(target, dict):
                output = target
            else:
                correction = relative_cycles(inverse(successor), target)
                swaps = [(x, y) for orbit in correction for x, y in zip(orbit, orbit[1:])]
                output = result(successor, target, swaps, {"method": "support_projection"}, "projected")
        else:
            output = solve(instance)
        print(json.dumps(output))
    except (KeyError, TypeError, ValueError) as error:
        print(json.dumps({"status": "invalid", "error": str(error)}))
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
