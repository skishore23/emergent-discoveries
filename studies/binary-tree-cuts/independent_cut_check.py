"""Check thresholds using flow on the original graphs, without Fitch states."""

import json
import sys
from collections import deque
from itertools import combinations
from pathlib import Path


def perfect(height):
    if height == 0:
        return None
    child = perfect(height - 1)
    return child, child


def original_graph(branches, resolution):
    edges = [(0, 1)]
    leaves = []
    named_terminals = {}
    internal_order = []
    next_node = 2

    def attach(shape, parent):
        nonlocal next_node
        node = next_node
        next_node += 1
        edges.append((parent, node))
        if shape is None or type(shape) is int:
            leaves.append(node)
            if shape is not None:
                assert shape not in named_terminals
                named_terminals[shape] = node
        else:
            for child in shape:
                attach(child, node)
            internal_order.append(node)

    for branch, endpoint in zip(branches, resolution, strict=True):
        attach(branch, endpoint)
    internal_order.extend((0, 1))
    original_names = named_terminals | {-(i + 1): node for i, node in enumerate(internal_order)}
    return edges, leaves, next_node, original_names


def cut_by_flow(graph, chosen):
    edges, leaves, size, _ = graph
    source, sink = size, size + 1
    residual = [{} for _ in range(size + 2)]

    def connect(left, right, forward, reverse):
        residual[left][right] = forward
        residual[right][left] = reverse

    for left, right in edges:
        connect(left, right, 1, 1)
    capacity = len(edges) + 1
    for index, leaf in enumerate(leaves):
        if index in chosen:
            connect(source, leaf, capacity, 0)
        else:
            connect(leaf, sink, capacity, 0)

    flow = 0
    while True:
        parent = {source: source}
        pending = deque([source])
        while pending and sink not in parent:
            node = pending.popleft()
            for neighbor, available in residual[node].items():
                if available and neighbor not in parent:
                    parent[neighbor] = node
                    pending.append(neighbor)
        if sink not in parent:
            cut = [(u, v) for u, v in edges if (u in parent) != (v in parent)]
            assert flow == len(cut)
            assert all((leaf in parent) == (i in chosen) for i, leaf in enumerate(leaves))
            return flow, cut
        node = sink
        while node != source:
            previous = parent[node]
            residual[previous][node] -= 1
            residual[node][previous] += 1
            node = previous
        flow += 1


def first_difference(branches, expected):
    left = original_graph(branches, (0, 0, 1, 1))
    right = original_graph(branches, (0, 1, 0, 1))
    leaf_count = len(left[1])
    assert leaf_count == len(right[1])
    checked = 0
    for shore_size in range(leaf_count // 2 + 1):
        for shore in combinations(range(leaf_count), shore_size):
            chosen = set(shore)
            left_value, left_cut = cut_by_flow(left, chosen)
            right_value, right_cut = cut_by_flow(right, chosen)
            checked += 1
            if left_value != right_value:
                assert shore_size == expected
                return {
                    "leaves": leaf_count,
                    "smaller_shore_size": shore_size,
                    "witness_leaf_indices": shore,
                    "queries_to_first_witness": checked,
                    "cut_values": [left_value, right_value],
                    "cuts": [left_cut, right_cut],
                }
    raise AssertionError("no distinguishing cut")


def verify_emitted_witnesses(path):
    report = {}
    packets = json.loads(path.read_text())
    for name, packet in packets.items():
        values = []
        for resolution, certificate in zip(
            ((0, 0, 1, 1), (0, 1, 0, 1)), packet["cuts"], strict=True
        ):
            graph = original_graph(packet["branches"], resolution)
            edges, leaves, size, names = graph
            chosen = {names[label] for label in packet["terminal_subset"]}
            cut = {frozenset(names[label] for label in edge) for edge in certificate["edges"]}
            remaining = [set() for _ in range(size)]
            original_edges = {frozenset(edge) for edge in edges}
            assert cut <= original_edges
            assert len(cut) == len(certificate["edges"])
            for left, right in edges:
                if frozenset((left, right)) not in cut:
                    remaining[left].add(right)
                    remaining[right].add(left)

            reachable = set(chosen)
            pending = deque(chosen)
            while pending:
                for neighbor in remaining[pending.popleft()] - reachable:
                    reachable.add(neighbor)
                    pending.append(neighbor)
            assert reachable.intersection(leaves) == chosen
            minimum, _ = cut_by_flow(graph, {i for i, leaf in enumerate(leaves) if leaf in chosen})
            assert len(cut) == minimum == certificate["value"]
            values.append(minimum)
        assert values[0] != values[1]
        report[name] = values
    return report


if __name__ == "__main__":
    cherry = (None, None)
    comb_four = (None, (None, cherry))
    report = {
        "perfect_two_per_branch": first_difference((cherry,) * 4, 4),
        "perfect_four_per_branch": first_difference((perfect(2),) * 4, 6),
        "mixed_four_per_branch": first_difference(
            (perfect(2), comb_four, perfect(2), comb_four), 4
        ),
        "three_per_branch": first_difference(((None, cherry),) * 4, 4),
    }
    if len(sys.argv) > 1:
        report["verified_emitted_witness_values"] = verify_emitted_witnesses(Path(sys.argv[1]))
    print(json.dumps(report, indent=2))
