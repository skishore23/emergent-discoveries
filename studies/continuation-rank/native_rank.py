"""Direct native rank and witness controls; no candidate feature code."""

from fractions import Fraction
from functools import cache
from itertools import combinations

from native_probe import all_spans, binary_rank, graph_partition, partitions


@cache
def native_states(domain, n):
    if domain == "graph":
        return [
            tuple(edge for block in state for edge in combinations(block, 2))
            for state in partitions(list(range(n)))
        ]
    if domain == "span":
        return [tuple(sorted(state - {0})) for state in all_spans(n)]
    raise ValueError(domain)


def evaluate(predicate, value):
    head, repeat = predicate["prefix"], predicate["period"]
    if value < len(head):
        return head[value]
    return repeat[(value - len(head)) % len(repeat)]


def graph_count(width, first, second):
    size = width + max(
        [0, *[node - width + 1 for edge in first for node in edge]],
    )
    if size < width:
        size = width
    second_size = max([width, *[node + 1 for edge in second for node in edge]])
    second_edges = [
        tuple(node if node < width else size + node - width for node in edge)
        for edge in second
    ]
    return len(graph_partition([*first, *second_edges], size + second_size - width))


def nullity(width, first, second):
    # Native homogeneous semantics via assignments, avoiding row-space reduction.
    constraints = sorted(set(first) | set(second))
    valid = sum(
        all((assignment & row).bit_count() % 2 == 0 for row in constraints)
        for assignment in range(1 << width)
    )
    assert valid > 0 and valid & (valid - 1) == 0
    return valid.bit_length() - 1


def count(domain, width, first, second):
    if domain == "graph":
        return graph_count(width, first, second)
    if domain == "span":
        return nullity(width, first, second)
    raise ValueError(domain)


@cache
def count_grid(domain, width):
    states = native_states(domain, width)
    matrix = [[None] * len(states) for _ in states]
    for i, first in enumerate(states):
        for j in range(i, len(states)):
            observation = count(domain, width, first, states[j])
            matrix[i][j] = matrix[j][i] = observation
    return matrix


def direct_rank(domain, width, predicate):
    matrix = count_grid(domain, width)
    rows = (sum(evaluate(predicate, value - (domain == "graph")) << i for i, value in enumerate(row))
            for row in matrix)
    return binary_rank(rows), len(matrix)


def native_graph_count(width, left, right):
    left_size = width + left["internal"]
    right_size = width + right["internal"]
    shifted = [
        tuple(node if node < width else left_size + node - width for node in edge)
        for edge in right["edges"]
    ]
    return len(graph_partition([*left["edges"], *shifted], left_size + right_size - width))


def check_minima(instance, chosen=None):
    domain, width = instance["model"], instance["n"]
    predicate, candidates = instance["predicate"], instance["candidates"]
    order = sorted(range(len(candidates)), key=lambda i: (Fraction(candidates[i]["weight"]), i))
    wanted = set(order) if chosen is None else set(chosen)
    assert wanted <= set(order)
    answers = []
    for continuation in instance["queries"]:
        for i in order:
            if i not in wanted:
                continue
            candidate = candidates[i]
            measure = native_graph_count if domain == "graph" else nullity
            observed = measure(width, candidate["object"], continuation)
            if evaluate(predicate, observed - (domain == "graph")):
                answers.append({"index": i, "weight": str(Fraction(candidate["weight"]))})
                break
        else:
            answers.append(None)
    return answers
