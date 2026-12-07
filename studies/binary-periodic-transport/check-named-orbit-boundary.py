"""Replay two optimal named layouts with the same original transition tables."""

from itertools import permutations

states = (0, 0, 1, 1)
tables = (((2, 0), (0, 2)), ((2, 0), (0, 2)), ((0, 2), (2, 0)))


def replay(wires):
    """Verify native counts and return the composed named cycle lengths."""
    current = list(range(len(states)))
    for edges, expected in zip(wires, tables, strict=True):
        assert set(edges) == set(current)
        counts = [[0, 0], [0, 0]]
        for source, target in enumerate(edges):
            counts[states[source]][states[target]] += 1
        assert tuple(map(tuple, counts)) == expected
        current = [edges[source] for source in current]
    assert all(source != target for source, target in enumerate(current))
    unseen = set(range(len(states)))
    cycles = []
    while unseen:
        node = min(unseen)
        length = 0
        while node in unseen:
            unseen.remove(node)
            length += 1
            node = current[node]
        cycles.append(length)
    return sorted(cycles)


identity = (0, 1, 2, 3)
assert replay((identity, identity, (2, 3, 0, 1))) == [2, 2]
assert replay((identity, identity, (2, 3, 1, 0))) == [4]
assert sorted({tuple(replay((identity, identity, ending)))
               for ending in permutations(range(4))
               if all(states[i] != states[j] for i, j in enumerate(ending))}) == [(2, 2), (4,)]
print("Both native layouts are optimal with zero fixed slots. Cycle lengths are 2+2 and 4.")
