"""Signed cuts in symmetric, odd-width, zero-supply dispatch."""

import argparse
import json
from pathlib import Path


def named_arcs(edges):
    return [(a, b, 0, width)
            for u, v, width in edges for a, b in ((u, v), (v, u))]


def scoped_edges(n, edges):
    if n < 0:
        raise ValueError("negative order")
    degrees = [0] * n
    seen = set()
    for u, v, width in edges:
        if not (0 <= u < n and 0 <= v < n and u != v and width in (1, 3)):
            raise ValueError("expected loopless support and widths in {1,3}")
        pair = min(u, v), max(u, v)
        if pair in seen:
            raise ValueError("expected simple support")
        seen.add(pair)
        degrees[u] += 1
        degrees[v] += 1
    if any(degree % 2 for degree in degrees):
        raise ValueError("expected even support degrees")


def signed_cut(n, edges, shore):
    scoped_edges(n, edges)
    if not (0 <= shore < 1 << n):
        raise ValueError("cut mask out of range")
    side = [(shore >> v) & 1 for v in range(n)]
    adjacency = [[] for _ in range(n)]
    deficit = [0] * n
    bits = [0] * (2 * len(edges))
    predicted = 0
    for i, (u, v, width) in enumerate(edges):
        if side[u] == side[v]:
            adjacency[u].append((v, 2 * i))
            adjacency[v].append((u, 2 * i))
        else:
            bits[2 * i + side[u]] = 1
            deficit[u] ^= 1
            deficit[v] ^= 1
            predicted += width - 2

    parent = [None] * n
    for root in range(n):
        if parent[root] is not None:
            continue
        parent[root] = (-1, -1)
        order = [root]
        for u in order:
            for v, arc in adjacency[u]:
                if parent[v] is None:
                    parent[v] = (u, arc)
                    order.append(v)
        for v in reversed(order[1:]):
            if deficit[v]:
                u, arc = parent[v]
                bits[arc] = 1
                deficit[u] ^= 1
        if deficit[root]:
            raise AssertionError("off-cut component has odd crossing degree")
    margin = original_margin(n, named_arcs(edges), bits, shore)
    if margin != predicted:
        raise AssertionError("witness failed the original margin")
    return {"cut": shore, "bits": bits, "margin": margin}


def original_margin(n, arcs, bits, shore):
    """Check parity conservation and calculate the original rounded margin."""
    if len(arcs) != len(bits) or not (0 <= shore < 1 << n):
        raise ValueError("invalid certificate dimensions")
    net = [0] * n
    margin = 0
    for (u, v, lower, upper), bit in zip(arcs, bits):
        if bit not in (0, 1):
            raise ValueError("invalid disclosed bit")
        minimum = lower + (bit - lower) % 2
        maximum = upper - (upper - bit) % 2
        if minimum > maximum:
            raise ValueError("empty disclosed interval")
        net[u] += bit
        net[v] -= bit
        direction = ((shore >> u) & 1) - ((shore >> v) & 1)
        if direction == 1:
            margin += maximum
        elif direction == -1:
            margin -= minimum
    if any(x % 2 for x in net):
        raise ValueError("original conservation fails modulo two")
    return margin


def reduce_maxcut(n, edges, threshold):
    """Reduce unweighted simple MAX-CUT, with thresholds 1 through |E|."""
    m = len(edges)
    if n < 1 or not 1 <= threshold <= m:
        raise ValueError("expected a nontrivial MAX-CUT threshold")
    if any(not 0 <= u < v < n for u, v in edges):
        raise ValueError("expected sorted distinct endpoints")
    if len(set(map(tuple, edges))) != m:
        raise ValueError("expected a simple source graph")
    s, t = n, n + 1
    anchor_weight = m + 1
    signed = [(u, v, -1) for u, v in edges]
    signed.extend((v, anchor, anchor_weight)
                  for v in range(n) for anchor in (s, t))
    signed.append((s, t, -(n * anchor_weight - threshold + 1)))
    expanded = []
    paths = []
    next_vertex = n + 2
    for u, v, weight in signed:
        for _ in range(2 * abs(weight)):
            a, b, c = range(next_vertex, next_vertex + 3)
            next_vertex += 3
            paths.append((u, a, b, c, v, weight < 0))
            expanded.extend(((u, a, 3), (a, b, 1 if weight < 0 else 3),
                             (b, c, 3), (c, v, 3)))
    scoped_edges(next_vertex, expanded)
    return {"n": next_vertex, "edges": expanded, "paths": paths,
            "source_order": n, "source_edges": edges, "threshold": threshold}


def extend_cut(instance, core_shore):
    """Extend prescribed core sides to the minimum-weight expanded cut."""
    if not 0 <= core_shore < 1 << (instance["source_order"] + 2):
        raise ValueError("core cut mask out of range")
    shore = core_shore
    for u, a, b, c, v, negative in instance["paths"]:
        first, last = (core_shore >> u) & 1, (core_shore >> v) & 1
        shore |= first << a
        shore |= (last if negative else first) << b
        shore |= (last if negative else first) << c
    return shore


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("reduce", "cut", "extend"))
    parser.add_argument("input", type=Path)
    parser.add_argument("--shore", type=int)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    if args.command == "reduce":
        result = reduce_maxcut(data["n"], data["edges"], data["threshold"])
    else:
        if args.shore is None:
            parser.error("--shore is required")
        shore = args.shore if args.command == "cut" else extend_cut(data, args.shore)
        result = signed_cut(data["n"], data["edges"], shore)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
