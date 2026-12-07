"""Original edge-component, spanning tree, and ranked-menu references."""

from functools import cache
from itertools import combinations
from math import comb


def connected(vertices, endpoints, selected):
    neighbors = [set() for _ in range(vertices)]
    for edge in selected:
        first, second = endpoints[edge]
        neighbors[first].add(second)
        neighbors[second].add(first)
    found = set()
    pending = [0]
    while pending:
        node = pending.pop()
        if node not in found:
            found.add(node)
            pending.extend(neighbors[node] - found)
    return len(found) == vertices


def trees(vertices, endpoints):
    return [tuple(chosen) for chosen in combinations(range(len(endpoints)), vertices - 1)
            if connected(vertices, endpoints, chosen)]


def reliable_face_counts(vertices, endpoints):
    size = len(endpoints)
    rank = size - vertices + 1
    whole = set(range(size))
    return [
        sum(connected(vertices, endpoints, whole - set(failed))
            for failed in combinations(range(size), width))
        for width in range(rank + 1)
    ]


def h_from_faces(faces):
    rank = len(faces) - 1
    return [
        sum((-1)**(i-j) * comb(rank-j, i-j) * faces[j] for j in range(i+1))
        for i in range(rank + 1)
    ]


def masks_for_failures(whole_trees, edge_count, budget):
    by_mask = {}
    named = [set(tree) for tree in whole_trees]
    for count in range(min(edge_count, budget) + 1):
        for f in combinations(range(edge_count), count):
            fail = set(f)
            can_use = sum(1 << index for index, tree in enumerate(named) if fail.isdisjoint(tree))
            if can_use:
                by_mask.setdefault(can_use, f)
    return by_mask


def exact_native(whole_trees, edge_count, budget):
    masks = masks_for_failures(whole_trees, edge_count, budget)

    @cache
    def best(live):
        if not live:
            return ()
        stops = {live & eligible: failed for eligible, failed in masks.items() if live & eligible}
        best_pairs = ()
        for accepted in sorted(stops, key=int.bit_count):
            rest = live ^ accepted
            if rest.bit_count() + 1 <= len(best_pairs):
                break
            tail = best(rest)
            if len(tail) + 1 > len(best_pairs):
                witness = (accepted & -accepted).bit_length() - 1
                best_pairs = ((stops[accepted], whole_trees[witness]), *tail)
            if len(best_pairs) == live.bit_count():
                break
        return best_pairs

    # This DP orders failed-edge queries and uses distinct newly accepted
    # original trees as witnesses. Reversing those pairs gives a tree menu.
    pairs = best((1 << len(whole_trees)) - 1)
    return pairs, len(masks), best.cache_info().currsize


def review_chain(vertices, endpoints, budget, pairs):
    for i, (failure, tree) in enumerate(pairs):
        assert len(tree) == len(set(tree)) == vertices - 1
        assert connected(vertices, endpoints, tree)
        assert set(failure).isdisjoint(tree) and len(failure) <= budget
        for earlier_failure, _ in pairs[:i]:
            assert set(earlier_failure).intersection(tree)


def examples():
    yield "tetrahedron", 4, list(combinations(range(4), 2))
    yield "parallel-loop-and-bridge", 4, [(0, 1), (0, 1), (1, 2), (0, 2), (2, 3), (0, 0)]
    yield "two-cycles-at-an-articulation", 5, [(0,1),(1,2),(0,2),(2,3),(2,4),(3,4)]
    yield "tree-rank-zero", 3, [(0,1),(1,2)]


if __name__ == "__main__":
    import json
    output = []
    for name, vertices, endpoints in examples():
        whole = trees(vertices, endpoints)
        h = h_from_faces(reliable_face_counts(vertices, endpoints))
        rows = []
        for k in range(len(h) + 1):
            pairs, masks, states = exact_native(whole, len(endpoints), k)
            review_chain(vertices, endpoints, k, pairs)
            assert len(pairs) == sum(h[:k+1])
            rows.append({"budget": k, "capacity": len(pairs), "original_masks": masks, "states": states})
        output.append({"graph": name, "h": h, "native_decisions": rows})
    print(json.dumps(output, indent=2))
