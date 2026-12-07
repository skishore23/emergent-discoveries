"""Frozen development workloads and independent original-coordinate controls."""

import itertools
import json
import math
import random
from collections import defaultdict, deque

from repair import solve


ORDER_LIMIT = 100_000
BFS_LIMIT = 100_000


def partitions(instance):
    groups = defaultdict(list)
    for x, name in enumerate(instance['ring']):
        groups[name].append(x)
    return groups


def original_goal(target, groups):
    for group in groups.values():
        remaining = set(group)
        x = group[0]
        while x in remaining:
            remaining.remove(x)
            x = target[x]
        if remaining or x != group[0]:
            return False
    return True


def literal_bfs(instance):
    source = tuple(instance['successor'])
    groups = partitions(instance)
    moves = list(itertools.combinations((x for x, ok in enumerate(instance['editable']) if ok), 2))
    queue = deque([(source, 0)])
    seen = {source}
    while queue:
        position, distance = queue.popleft()
        if original_goal(position, groups):
            return {'distance': distance, 'states': len(seen)}
        for x, y in moves:
            moved = list(position)
            moved[x], moved[y] = moved[y], moved[x]
            successor = tuple(moved)
            if successor not in seen:
                if len(seen) == BFS_LIMIT:
                    return {'status': 'limit', 'states': len(seen)}
                seen.add(successor)
                queue.append((successor, distance + 1))
    return {'distance': None, 'states': len(seen)}


def sorting_swaps(source, target):
    position = source.copy()
    inverse = {value: slot for slot, value in enumerate(position)}
    swaps = []
    for x, needed in enumerate(target):
        if position[x] != needed:
            y = inverse[needed]
            displaced = position[x]
            position[x], position[y] = needed, displaced
            inverse[needed], inverse[displaced] = x, y
            swaps.append((x, y))
    return swaps


def original_obligations(instance):
    source, names, editable = (instance[key] for key in ('successor', 'ring', 'editable'))
    groups = partitions(instance)
    boundary = {x for x, y in enumerate(source) if names[x] != names[y]}
    remaining = set(range(len(source)))
    proper = []
    while remaining:
        x = next(iter(remaining))
        orbit = set()
        while x in remaining:
            remaining.remove(x)
            orbit.add(x)
            x = source[x]
        if not orbit & boundary and len(orbit) < len(groups[names[x]]):
            proper.append(orbit)
    possible = all(editable[x] for x in boundary) and all(any(editable[x] for x in orbit) for orbit in proper)
    return boundary, proper, possible


def endpoint_oracle(instance, paths=False):
    source, editable = instance['successor'], instance['editable']
    groups = partitions(instance)
    boundary, proper, possible = original_obligations(instance)
    if paths and not possible:
        return {'distance': None, 'orders': 0}
    if paths:
        anchors = instance.get('anchors', [min(x for x in orbit if editable[x]) for orbit in proper])
        cut = boundary | set(anchors)
        predecessor = {y: x for x, y in enumerate(source)}
        groups = {name: [x for x in group if predecessor[x] in cut]
                  for name, group in groups.items()}
        tails = {}
        for heads in groups.values():
            for head in heads:
                x = head
                while x not in cut:
                    x = source[x]
                tails[head] = x
    else:
        tails = {x: x for x in range(len(source))}
    orders = math.prod(math.factorial(len(group) - 1) for group in groups.values() if group)
    if orders > ORDER_LIMIT or orders * max(len(source), 1) > 2_000_000:
        return {'status': 'limit', 'orders': orders}
    best = None
    endpoints = 0
    for choice in itertools.product(*(itertools.permutations(group[1:]) for group in groups.values() if group)):
        target = source.copy()
        for group, suffix in zip((group for group in groups.values() if group), choice):
            order = (group[0], *suffix)
            for x, y in zip(order, (*order[1:], order[0])):
                target[tails[x]] = y
        if any(x != y and not ok for x, y, ok in zip(source, target, editable)):
            continue
        endpoints += 1
        swaps = sorting_swaps(source, target)
        if best is None or len(swaps) < best['distance']:
            best = {'distance': len(swaps), 'target': target, 'swaps': swaps}
    return {'orders': orders, 'endpoints': endpoints, **(best or {'distance': None})}


def nonbridge_edges(graph, ends):
    surviving = set()
    for i, (u, v) in enumerate(ends):
        seen = {u}
        todo = [u]
        while todo and v not in seen:
            for neighbor, edge in graph[todo.pop()]:
                if edge != i and neighbor not in seen:
                    seen.add(neighbor)
                    todo.append(neighbor)
        if v in seen:
            surviving.add(i)
    return surviving


def bridge_oracle(instance):
    source, names, editable = (instance[key] for key in ('successor', 'ring', 'editable'))
    boundary, _, possible = original_obligations(instance)
    directions = defaultdict(list)
    for x in boundary:
        directions[names[x], names[source[x]]].append(x)
    if any(len(xs) != 1 or len(directions.get((v, u), [])) != 1
           for (u, v), xs in directions.items()):
        return {'status': 'outside-scope'}
    if not possible:
        return {'distance': None}
    graph = defaultdict(list)
    ends, tails = [], []
    for (u, v), (x,) in directions.items():
        y = directions[v, u][0]
        if x < y:
            graph[u].append((v, len(ends)))
            graph[v].append((u, len(ends)))
            ends.append((u, v))
            tails.append((x, y))
    nonbridges = nonbridge_edges(graph, ends)
    cut_source = source.copy()
    for edge in set(range(len(ends))) - nonbridges:
        x, y = tails[edge]
        cut_source[x], cut_source[y] = cut_source[y], cut_source[x]
    groups = partitions(instance)
    pending = set(groups)
    target = source.copy()
    parts = []
    for root in groups:
        if root not in pending:
            continue
        pending.remove(root)
        todo = [root]
        stations = []
        while todo:
            name = todo.pop()
            stations.extend(groups[name])
            for neighbor, edge in graph[name]:
                if edge in nonbridges and neighbor in pending:
                    pending.remove(neighbor)
                    todo.append(neighbor)
        stations.sort()
        local = {x: index for index, x in enumerate(stations)}
        part = {'successor': [local[cut_source[x]] for x in stations],
                'ring': [names[x] for x in stations], 'editable': [editable[x] for x in stations]}
        result = endpoint_oracle(part)
        parts.append(result['orders'])
        if 'distance' not in result:
            return {'status': 'limit', 'part_orders': parts}
        assert result['distance'] is not None
        for x, y in zip(stations, result['target']):
            target[x] = stations[y]
    swaps = sorting_swaps(source, target)
    assert original_goal(target, groups)
    assert all(editable[x] and editable[y] for x, y in swaps)
    return {'distance': len(swaps), 'part_orders': sorted(parts), 'target': target, 'swaps': swaps}


def verify(instance, result):
    """Recompute certificate via edge deletion and literal station walks."""
    source, names, editable = (instance[key] for key in ('successor', 'ring', 'editable'))
    boundary, proper, possible = original_obligations(instance)
    directions = defaultdict(list)
    for x in boundary:
        directions[names[x], names[source[x]]].append(x)
    if any(len(xs) != 1 or len(directions.get((v, u), [])) != 1
           for (u, v), xs in directions.items()):
        assert result['status'] == 'outside-scope'
        return
    pairs = sorted((xs[0], directions[v, u][0]) for (u, v), xs in directions.items()
                   if xs[0] < directions[v, u][0])
    graph = defaultdict(list)
    provisional = source.copy()
    for i, (x, y) in enumerate(pairs):
        graph[names[x]].append((names[y], i))
        graph[names[y]].append((names[x], i))
        provisional[x], provisional[y] = source[y], source[x]

    nonbridge = nonbridge_edges(graph, [(names[x], names[y]) for x, y in pairs])
    if any(sum(edge in nonbridge for _, edge in incident) not in (0, 2) for incident in graph.values()):
        assert result['status'] == 'outside-scope'
        return
    if not possible:
        assert result['status'] == 'infeasible'
        if 'protected_boundary' in result:
            x = result['protected_boundary']
            assert x in boundary and not editable[x]
        else:
            orbit = set(result['protected_cycle'])
            assert orbit in proper and not any(editable[x] for x in orbit)
        return

    assert result['status'] == 'optimal'
    anchors = set(result['anchors'])
    assert len(anchors) == len(proper) and all(len(anchors & orbit) == 1 for orbit in proper)
    if 'anchors' in instance:
        assert anchors == set(instance['anchors'])
    current = source.copy()
    for x, y in result['swaps']:
        assert 0 <= x < len(source) and 0 <= y < len(source) and x != y
        assert editable[x] and editable[y]
        current[x], current[y] = current[y], current[x]
    assert current == result['target'] and original_goal(current, partitions(instance))
    assert {x for x, y in enumerate(current) if y != source[x]} == boundary | anchors
    assert result['minimum_changed_support'] == len(boundary) + len(anchors)

    representative = {}
    for x in range(len(source)):
        if x in representative:
            continue
        y = x
        while y not in representative:
            representative[y] = x
            y = provisional[y]
    expected_blocks = set()
    pending = set(nonbridge)
    while pending:
        x, _ = pairs[next(iter(pending))]
        todo = [names[x]]
        ends = defaultdict(set)
        while todo:
            name = todo.pop()
            for neighbor, edge in graph[name]:
                if edge in pending:
                    pending.remove(edge)
                    todo.append(neighbor)
                    for tail in pairs[edge]:
                        ends[names[tail]].add(tail)
        expected_blocks.add(frozenset(frozenset(tails) for tails in ends.values()))
    cert = result['certificate']
    assert cert['provisional'] == provisional
    correction = cert['correction']
    assert sorted(correction) == list(range(len(source)))
    assert [provisional[x] for x in correction] == current
    assert all(names[x] == names[y] for x, y in enumerate(correction))
    found = set()
    marked = 0
    for block in cert['cycles']:
        block_pairs = [frozenset(pair) for pair in block['pairs']]
        block_key = frozenset(block_pairs)
        assert len(block_pairs) == len(block_key) and block_key not in found
        found.add(block_key)
        bad = {frozenset((x, y)) for x, y in block['pairs'] if representative[x] == representative[y]}
        obstruction = block['same_provisional_cycle']
        if bad:
            assert obstruction is not None and frozenset(obstruction) in bad
        else:
            assert obstruction is None
            marked += 1
    assert found == expected_blocks
    base = len(pairs) + len(set(representative.values())) - len(set(names))
    assert (base, marked) == (cert['base'], cert['marked'])
    assert result['minimum_swaps'] == len(result['swaps']) == base - 2 * marked


def specimen(edges, rotations=(), extra_rings=(), protected=(), anchors=None):
    names = [name for edge in edges for name in edge] + list(extra_rings)
    provisional = list(range(len(names)))
    for orbit in rotations:
        for x, y in zip(orbit, (*orbit[1:], orbit[0])):
            provisional[x] = y
    source = provisional.copy()
    for x in range(0, 2 * len(edges), 2):
        source[x], source[x + 1] = provisional[x + 1], provisional[x]
    instance = {'successor': source, 'ring': names, 'editable': [x not in protected for x in range(len(names))]}
    if anchors is not None:
        instance['anchors'] = anchors
    return instance


def workload():
    triangle = [(0, 1), (1, 2), (2, 0)]
    leaf = triangle + [(0, 3)]
    linked = triangle + [(3, 4), (4, 5), (5, 3), (0, 3)]
    bow = triangle + [(0, 3), (3, 4), (4, 0)]
    yield 'empty', specimen([]), True
    yield 'same-count-good', specimen(leaf, [(5, 6)]), True
    yield 'same-count-bad', specimen(leaf, [(0, 5)]), True
    yield 'protected-boundary', specimen(leaf, [(5, 6)], protected=[0]), True
    yield 'linked-both', specimen(linked, [(5, 12), (6, 13)]), False
    yield 'linked-one', specimen(linked, [(0, 5), (6, 13)]), False
    yield 'linked-neither', specimen(linked, [(0, 5), (6, 11)]), False
    yield 'shared-two-marked', specimen(bow, [(0, 6), (5, 11)]), False
    yield 'shared-interlaced', specimen(bow, [(0, 6, 5, 11)]), False
    yield 'shared-noninterlaced', specimen(bow, [(0, 5, 6, 11)]), False
    yield 'anchored-first', specimen(triangle, [(0, 6, 7), (8, 9, 10), (11, 12)],
                                   [0, 0, 0, 0, 0, 'isolated', 'isolated'], [6, 7, 9, 11, 12], [8]), False
    yield 'anchored-last', specimen(triangle, [(0, 6, 7), (8, 9, 10)], [0] * 5, [6, 7, 9], [10]), False
    yield 'protected-proper', specimen(triangle, [(8, 9, 10)], [0] * 5, [8, 9, 10]), False
    yield 'mixed-isolated', specimen(leaf + [('two', 'three')], [(5, 6)], ['one'], [10]), False
    yield 'unpaired', {'successor': [1, 2, 0], 'ring': [0, 1, 2], 'editable': [True] * 3}, True
    yield 'repeated', {'successor': [2, 3, 0, 1], 'ring': [0, 0, 1, 1], 'editable': [True] * 4}, True
    large = triangle + [(0, x) for x in range(3, 103)]
    yield 'path-guard', specimen(large), False

    rng = random.Random(151216)
    for index in range(144):
        edges = rng.choice((triangle, leaf, linked, [(0, 1), (1, 2), (1, 3)], []))
        names = list(dict.fromkeys(name for edge in edges for name in edge)) or [0]
        extra = [rng.choice(names) for _ in range(rng.randrange(4))]
        groups = defaultdict(list)
        for x, name in enumerate([v for edge in edges for v in edge] + extra):
            groups[name].append(x)
        rotations = []
        for stations in groups.values():
            rng.shuffle(stations)
            start = 0
            while start < len(stations):
                end = rng.randrange(start + 1, len(stations) + 1)
                rotations.append(stations[start:end])
                start = end
        protected = [x for x in range(2 * len(edges) + len(extra)) if rng.randrange(13) == 0]
        instance = specimen(edges, rotations, extra, protected)
        _, proper, possible = original_obligations(instance)
        if possible and index % 2:
            instance['anchors'] = [rng.choice(sorted(x for x in orbit if x not in protected)) for orbit in proper]
        yield f'seeded-{index:03}', instance, index < 22 and len(instance['successor']) <= 8


def run():
    records = []
    for name, instance, bfs_requested in workload():
        result = solve(instance)
        verify(instance, result)
        original = endpoint_oracle(instance)
        paths = endpoint_oracle(instance, paths=True)
        bridge = bridge_oracle(instance)
        bfs = literal_bfs(instance) if bfs_requested else None
        independent = [record['distance'] for record in (original, paths, bridge, bfs)
                       if record and 'distance' in record]
        assert all(distance == independent[0] for distance in independent), name
        if result['status'] in ('infeasible', 'optimal'):
            assert all(distance == result.get('minimum_swaps') for distance in independent), name
        records.append({'id': name, 'instance': instance, 'solver': result,
                        'original': original, 'path_order': paths, 'bridge': bridge, 'bfs': bfs})
    by_id = {record['id']: record for record in records}
    for name, expected in {'same-count-good': 5, 'same-count-bad': 7, 'linked-both': 9,
                           'linked-one': 11, 'linked-neither': 13, 'shared-two-marked': 9,
                           'shared-interlaced': 8, 'shared-noninterlaced': 10}.items():
        assert by_id[name]['original']['distance'] == expected, name
    assert by_id['path-guard']['path_order']['status'] == 'limit'
    return records


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
