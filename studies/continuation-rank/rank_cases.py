"""Coordinator case generator for native component and nullity continuations."""

import json
import sys
from pathlib import Path
from random import Random

from native_rank import check_minima, direct_rank, native_states


SEED = 308206130
PREDICATES = (
    ("odd", [1, 0], [0, 1]),
    ("period-four", [1, 0, 0, 1], [0, 1, 1, 0]),
    ("period-three", [1, 0, 0], [0, 1, 0]),
    ("period-five", [1, 1, 0, 1, 0], [0, 0, 1, 1, 0]),
    ("aliased-period-two", [0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0]),
)


def sample_graph(width, edges, rng):
    edges = list(edges)
    extra = rng.randrange(4)
    for node in range(width, width + extra):
        if edges and rng.randrange(2):
            edge = edges.pop(rng.randrange(len(edges)))
            edges.extend([(edge[0], node), (node, edge[1])])
        else:
            edges.append((node, rng.randrange(node)))
    rng.shuffle(edges)
    return {"internal": extra, "edges": edges}


def sample_binary(rows, rng):
    candidates = list(rows)
    if rows:
        a, b = rng.choice(rows), rng.choice(rows)
        candidates.extend([a, a ^ b, 0])
    rng.shuffle(candidates)
    return candidates


def whole_instance(domain, width, predicate, rng, flags):
    states = native_states(domain, width)
    graph = domain == "graph"
    items = []
    if "empty-candidates" not in flags:
        selected = list(range(len(states))) if "all-states" in flags else rng.sample(
            range(len(states)), min(42, len(states))
        )
        selected.extend(rng.choices(selected, k=12))
        rng.shuffle(selected)
        for index, state_id in enumerate(selected):
            item = states[state_id]
            obj = sample_graph(width, item, rng) if graph else sample_binary(item, rng)
            weight = str(rng.randrange(-12, 24)) + "/" + str(rng.randint(1, 5))
            if index % 4 == 0:
                weight = "11/3"
            items.append({"weight": weight, "object": obj})
    queries = [
        sample_graph(width, item, rng) if graph else sample_binary(item, rng)
        for item in states
    ]
    if "empty-queries" in flags:
        queries = []
    return {"model": "graph" if graph else "binary", "predicate": predicate,
            "n": width, "candidates": items, "queries": queries}


def cases(rng):
    for domain, boundaries in (("graph", (3, 4, 5, 6)), ("span", (0, 2, 4, 5))):
        for width in boundaries:
            block = []
            for name, graph_period, span_period in PREDICATES:
                block.append((name, [0, 1, 1] if name == "period-four" else [],
                              graph_period if domain == "graph" else span_period))
            block.extend((("eventually-constant", [0, 1, 0, 1], [1]), ("none", [], [0])))
            if width <= 2:
                block = block[:2] + block[-2:]
            for i, (name, prefix, period) in enumerate(block):
                predicate = {"prefix": prefix, "period": period}
                if name == "none" and width >= 4:
                    flags = ["empty-candidates"] if width % 2 else []
                elif width <= 4 and i % 2:
                    flags = ["all-states"]
                else:
                    flags = []
                if i == 0 and domain == "span" and width == 0:
                    flags.append("empty-queries")
                instance = whole_instance(domain, width, predicate, rng, flags)
                rank, universe = direct_rank(domain, width, predicate)
                period_len = len(period)
                for shift in range(1, len(period) + 1):
                    if all(value == period[(index + shift) % len(period)]
                           for index, value in enumerate(period)):
                        period_len = shift
                        break
                bounded = (period_len.bit_count() == 1 if domain == "graph" else period_len == 1)
                yield {"id": f"{domain}-{width}-{name}", "domain": domain,
                       "instance": instance, "rank": rank, "universe": universe,
                       "bounded": bounded, "expected": check_minima(instance)}


def main():
    rng = Random(SEED)
    with Path(sys.argv[1]).open("x") as stream:
        json.dump({"seed": SEED, "cases": list(cases(rng))}, stream, separators=(",", ":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
