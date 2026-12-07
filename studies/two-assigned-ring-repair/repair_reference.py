"""Literal original station operations and exact enumerative controls."""
from collections import deque
from itertools import combinations, permutations, product


def cycles_of(successor):
    todo = set(range(len(successor)))
    cycles = []
    while todo:
        root = current = min(todo)
        orbit = []
        while current in todo:
            orbit.append(current)
            todo.remove(current)
            current = successor[current]
        assert current == root
        cycles.append(orbit)
    return cycles


def matched_rings(successor, rings):
    return {frozenset(cycle) for cycle in cycles_of(successor)} == {
        frozenset(i for i, color in enumerate(rings) if color == group) for group in (0, 1)
    }


def native_bfs(successor, rings, editable):
    moves = list(combinations((i for i, allowed in enumerate(editable) if allowed), 2))
    visited = {tuple(successor)}
    queue = deque([(tuple(successor), 0)])
    goal = {frozenset(i for i, color in enumerate(rings) if color == group) for group in (0, 1)}
    while queue:
        state, distance = queue.popleft()
        if {frozenset(c) for c in cycles_of(state)} == goal:
            return distance, len(visited)
        for i, j in moves:
            new = list(state)
            new[i], new[j] = new[j], new[i]
            point = tuple(new)
            if point not in visited:
                visited.add(point)
                queue.append((point, distance + 1))
    return None, len(visited)


def direct_endpoints(successor, rings, editable):
    by_ring = [[i for i, color in enumerate(rings) if color == group] for group in (0, 1)]
    first, second = by_ring
    inverse = [0] * len(successor)
    for i, j in enumerate(successor):
        inverse[j] = i
    exact_swaps, exact_support = None, None
    endpoints = 0
    for first_tail, second_tail in product(permutations(first[1:]), permutations(second[1:])):
        candidate = [0] * len(successor)
        for ring in ((first[0], *first_tail), (second[0], *second_tail)):
            for i, j in zip(ring, ring[1:] + ring[:1]):
                candidate[i] = j
        if any(before != after and not pin
               for before, after, pin in zip(successor, candidate, editable)):
            continue
        endpoints += 1
        transition = [inverse[j] for j in candidate]
        swaps = len(successor) - len(cycles_of(transition))
        support = sum(before != after for before, after in zip(successor, candidate))
        exact_swaps = swaps if exact_swaps is None else min(exact_swaps, swaps)
        exact_support = support if exact_support is None else min(exact_support, support)
    return exact_swaps, exact_support, endpoints


def make_permutation(cycles):
    successor = [None] * sum(len(cycle) for cycle in cycles)
    for cycle in cycles:
        for j, i in enumerate(cycle):
            successor[i] = cycle[(j + 1) % len(cycle)]
    assert sorted(successor) == list(range(len(successor)))
    return successor


def replay(successor, rings, editable, swaps):
    state = list(successor)
    touched = set()
    for i, j in swaps:
        assert type(i) is int and type(j) is int
        assert 0 <= i < len(state) and 0 <= j < len(state) and editable[i] and editable[j] and i != j
        touched.update((i, j))
        state[i], state[j] = state[j], state[i]
    assert matched_rings(state, rings)
    changed = {i for i, (before, after) in enumerate(zip(successor, state)) if before != after}
    return state, changed, touched
