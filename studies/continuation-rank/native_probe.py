"""Independent exposed audit of the candidate's parity examples."""

import json
from itertools import combinations


def partitions(values):
    if not values:
        yield ()
        return
    head, *tail = values
    for suffix in partitions(tail):
        yield ((head,), *suffix)
        for index, block in enumerate(suffix):
            yield (*suffix[:index], (head, *block), *suffix[index + 1:])


def graph_partition(edges, n):
    remaining = set(range(n))
    adj = [set() for _ in range(n)]
    for left, right in edges:
        adj[left].add(right)
        adj[right].add(left)
    blocks = []
    while remaining:
        start = min(remaining)
        seen = set()
        todo = [start]
        while todo:
            node = todo.pop()
            if node not in seen:
                seen.add(node)
                todo.extend(adj[node] - seen)
        remaining.difference_update(seen)
        blocks.append(frozenset(seen))
    return blocks


def all_spans(n):
    spans = {frozenset([0])}
    pending = list(spans)
    while pending:
        span = pending.pop()
        for vector in range(1, 1 << n):
            if vector in span:
                continue
            enlarged = span | {vector ^ item for item in span}
            if enlarged not in spans:
                spans.add(enlarged)
                pending.append(enlarged)
    return sorted(spans, key=lambda span: (len(span), tuple(sorted(span))))


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            leading = row.bit_length() - 1
            if leading not in pivots:
                pivots[leading] = row
                break
            row ^= pivots[leading]
    return len(pivots)


def odd_rows(items, observation):
    return [
        sum((observation(left, right) % 2) << j for j, right in enumerate(items))
        for left in items
    ]


def partition_audit(n):
    labels = list(range(n))
    states = list(partitions(labels))
    graphs = [tuple(edge for block in state for edge in combinations(block, 2)) for state in states]
    rows = odd_rows(graphs, lambda a, b: len(graph_partition(a + b, n)))
    coarsen = {}
    for state in sorted(states, key=len):
        value = len(state) % 2
        for upper, parity in coarsen.items():
            if all(any(set(block) <= set(target) for target in upper) for block in state):
                value ^= parity
        coarsen[state] = value
    rank = binary_rank(rows)
    assert rank == sum(coarsen.values())
    return {"states": len(states), "rank": rank,
            "discrete_coefficient": coarsen[tuple((label,) for label in labels)]}


def span_audit(n):
    states = all_spans(n)
    rows = odd_rows(states, lambda a, b: n - (len({x ^ y for x in a for y in b}).bit_length() - 1))
    coarsen = {}
    for state in reversed(states):
        value = (n - (len(state).bit_length() - 1)) % 2
        for upper, parity in coarsen.items():
            if state < upper:
                value ^= parity
        coarsen[state] = value
    rank = binary_rank(rows)
    assert rank == sum(coarsen.values())
    return {"states": len(states), "rank": rank, "zero_span_coefficient": coarsen[frozenset([0])]}


if __name__ == "__main__":
    result = [{"boundary": n, "partition": partition_audit(n), "span": span_audit(n)}
              for n in (2, 3, 4)]
    assert result[1]["partition"]["discrete_coefficient"] == 1
    assert result[2]["partition"]["rank"] == 14 and result[2]["span"]["rank"] == 66
    print(json.dumps(result, indent=2))
