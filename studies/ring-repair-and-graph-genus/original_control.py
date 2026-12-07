"""Independent native search for partitions into any named ring cycles."""
from collections import defaultdict, deque
from itertools import combinations, permutations, product


def cycles(permutation):
    seen = set()
    blocks = []
    for start in range(len(permutation)):
        if start in seen:
            continue
        block = []
        here = start
        while here not in seen:
            seen.add(here)
            block.append(here)
            here = permutation[here]
        assert here == start
        blocks.append(block)
    return blocks


def permutation_from_cycles(groups):
    successor = [None] * sum(map(len, groups))
    for group in groups:
        for i, label in enumerate(group):
            successor[label] = group[(i+1)%len(group)]
    assert sorted(successor) == list(range(len(successor)))
    return successor


def active_set(initial, assigned, editable, choose=min):
    boundaries = {i for i, j in enumerate(initial) if assigned[i] != assigned[j]}
    if any(not editable[i] for i in boundaries):
        return None
    for cycle in cycles(initial):
        ring = assigned[cycle[0]]
        if len({assigned[i] for i in cycle}) != 1 or len(cycle) == assigned.count(ring):
            continue
        anchors = [i for i in cycle if editable[i]]
        if not anchors:
            return None
        boundaries.add(choose(anchors))
    return boundaries


def direct_endpoints(initial, assigned, editable):
    groups = defaultdict(list)
    inverse = [0] * len(initial)
    for station, successor in enumerate(initial):
        groups[assigned[station]].append(station)
        inverse[successor] = station
    tails = [permutations(ring[1:]) for ring in groups.values()]
    witnesses = []
    for orders in product(*tails):
        candidate = permutation_from_cycles([(ring[0], *tail)
                                             for ring, tail in zip(groups.values(), orders)])
        changed = {i for i, (start, final) in enumerate(zip(initial, candidate)) if start != final}
        if any(not editable[i] for i in changed):
            continue
        relative = [inverse[successor] for successor in candidate]
        swaps = len(initial) - len(cycles(relative))
        witnesses.append((swaps, len(changed), changed, candidate))
    return witnesses


def direct_swap_bfs(initial, assigned, editable):
    moves = list(combinations((i for i, allowed in enumerate(editable) if allowed), 2))
    goal = {frozenset(i for i, color in enumerate(assigned) if color == ring)
            for ring in set(assigned)}
    visited = {tuple(initial)}
    queue = deque([(tuple(initial),0)])
    while queue:
        candidate, count = queue.popleft()
        if {frozenset(cycle) for cycle in cycles(candidate)} == goal:
            return count, len(visited)
        for a, b in moves:
            update = list(candidate)
            update[a], update[b] = update[b], update[a]
            update = tuple(update)
            if update not in visited:
                visited.add(update)
                queue.append((update, count+1))
    return None, len(visited)
