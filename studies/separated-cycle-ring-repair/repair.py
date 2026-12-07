"""Exact original-slot repair for simple bidirected graphs with separated cycles."""

import json
import sys
from collections import defaultdict


def cycles(permutation):
    seen = set()
    result = []
    for start in range(len(permutation)):
        if start in seen:
            continue
        orbit = []
        station = start
        while station not in seen:
            seen.add(station)
            orbit.append(station)
            station = permutation[station]
        result.append(orbit)
    return result


def cyclic_blocks(adjacency):
    """Return edge sets after removing bridges, or None on a noncycle block."""
    discovery = {}
    low = {}
    bridges = set()
    for root in adjacency:
        if root in discovery:
            continue
        low[root] = discovery[root] = len(discovery)
        stack = [(root, None, iter(adjacency[root]))]
        while stack:
            vertex, parent_edge, neighbors = stack[-1]
            item = next(neighbors, None)
            if item is None:
                stack.pop()
                if stack:
                    parent = stack[-1][0]
                    if low[vertex] > discovery[parent]:
                        bridges.add(parent_edge)
                    low[parent] = min(low[parent], low[vertex])
                continue
            neighbor, edge = item
            if edge == parent_edge:
                continue
            if neighbor in discovery:
                low[vertex] = min(low[vertex], discovery[neighbor])
            else:
                low[neighbor] = discovery[neighbor] = len(discovery)
                stack.append((neighbor, edge, iter(adjacency[neighbor])))

    pending = {
        vertex: [item for item in edges if item[1] not in bridges]
        for vertex, edges in adjacency.items()
    }
    if any(len(edges) not in (0, 2) for edges in pending.values()):
        return None
    blocks = []
    for root in pending:
        if not pending[root]:
            continue
        block = []
        stack = [root]
        while stack:
            vertex = stack.pop()
            if pending[vertex]:
                block.append((vertex, [edge for _, edge in pending[vertex]]))
                stack.extend(neighbor for neighbor, _ in pending[vertex])
                pending[vertex] = []
        blocks.append(block)
    return blocks


def solve(instance):
    original = instance['successor']
    ring = instance['ring']
    editable = instance['editable']
    size = len(original)
    if (len(ring) != size or len(editable) != size or len(set(original)) != size
            or any(type(x) is not int or not 0 <= x < size for x in original)
            or any(type(x) not in (str, int) for x in ring)
            or any(type(x) is not bool for x in editable)):
        return {'status': 'invalid', 'reason': 'station arrays'}

    opposite = {}
    for station, successor in enumerate(original):
        pair = ring[station], ring[successor]
        if pair[0] == pair[1]:
            continue
        if pair in opposite:
            return {'status': 'outside-scope', 'reason': 'repeated direction'}
        opposite[pair] = station
    if any((right, left) not in opposite for left, right in opposite):
        return {'status': 'outside-scope', 'reason': 'missing reverse direction'}

    adjacency = {name: [] for name in ring}
    edges = []
    provisional = original.copy()
    for (left, right), x in opposite.items():
        y = opposite[right, left]
        if x > y:
            continue
        adjacency[left].append((right, len(edges)))
        adjacency[right].append((left, len(edges)))
        edges.append((x, y))
        provisional[x], provisional[y] = provisional[y], provisional[x]
    blocks = cyclic_blocks(adjacency)
    if blocks is None:
        return {'status': 'outside-scope', 'reason': 'cycles share a ring'}

    boundary = set(opposite.values())
    for station in opposite.values():
        if not editable[station]:
            return {'status': 'infeasible', 'protected_boundary': station}

    provisional_cycles = cycles(provisional)
    orbit_at = [None] * size
    by_ring = defaultdict(list)
    for index, orbit in enumerate(provisional_cycles):
        by_ring[ring[orbit[0]]].append(index)
        for station in orbit:
            orbit_at[station] = index

    prescribed = instance.get('anchors')
    anchors = {}
    if prescribed is not None:
        for station in prescribed:
            if type(station) is not int or not 0 <= station < size:
                return {'status': 'invalid', 'reason': 'anchor station'}
            index = orbit_at[station]
            if index in anchors or not editable[station]:
                return {'status': 'invalid', 'reason': 'duplicate or protected anchor'}
            anchors[index] = station
    representatives = {}
    used_anchors = {}
    for name, indices in by_ring.items():
        if len(indices) == 1:
            continue
        for index in indices:
            orbit = provisional_cycles[index]
            tail = next((station for station in orbit if station in boundary), None)
            if tail is None:
                first_editable = next((station for station in orbit if editable[station]), None)
                if first_editable is None:
                    return {'status': 'infeasible', 'protected_cycle': orbit}
                tail = first_editable if prescribed is None else anchors.get(index)
                if tail is None:
                    return {'status': 'invalid', 'reason': 'missing anchor'}
                used_anchors[index] = tail
            representatives[index] = tail
    if prescribed is not None and anchors != used_anchors:
        return {'status': 'invalid', 'reason': 'extraneous anchor'}

    required = {}
    certificate = []
    for block in blocks:
        pairs = []
        for name, incident in block:
            tails = [next(station for station in edges[edge] if ring[station] == name)
                     for edge in incident]
            pairs.append(tuple(tails))
        obstruction = next((pair for pair in pairs if orbit_at[pair[0]] == orbit_at[pair[1]]), None)
        certificate.append({'pairs': pairs, 'same_provisional_cycle': obstruction})
        if obstruction is None:
            required.update((ring[x], (x, y)) for x, y in pairs)

    correction = list(range(size))
    for name, indices in by_ring.items():
        if len(indices) == 1:
            continue
        used = set()
        if name in required:
            root, other = required[name]
            correction[root], correction[other] = correction[other], correction[root]
            used.update((orbit_at[root], orbit_at[other]))
        else:
            root = representatives[indices[0]]
            used.add(indices[0])
        for index in indices:
            if index not in used:
                tail = representatives[index]
                correction[root], correction[tail] = correction[tail], correction[root]

    pairing = list(range(size))
    for x, y in edges:
        pairing[x], pairing[y] = y, x
    relative = [pairing[station] for station in correction]
    swaps = [(x, y) for orbit in cycles(relative) for x, y in zip(orbit, orbit[1:])]
    return {
        'status': 'optimal',
        'minimum_swaps': len(swaps),
        'minimum_changed_support': len(boundary) + len(used_anchors),
        'swaps': swaps,
        'target': [provisional[station] for station in correction],
        'anchors': list(used_anchors.values()),
        'certificate': {
            'base': len(edges) + len(provisional_cycles) - len(by_ring),
            'marked': sum(row['same_provisional_cycle'] is None for row in certificate),
            'cycles': certificate,
            'provisional': provisional,
            'correction': correction,
        },
    }


if __name__ == '__main__':
    json.dump(solve(json.load(sys.stdin)), sys.stdout, indent=2)
    print()
