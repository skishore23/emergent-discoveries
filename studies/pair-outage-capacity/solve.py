#!/opt/homebrew/bin/python3.13
"""Exact capacity and original-ID witnesses for ranked two-resource plans."""

import json
import sys
from functools import cache
from itertools import combinations


def edge_avoiding(outages, blocked):
    for u, v in outages:
        if u not in blocked and v not in blocked:
            return u, v
    return None


def outside_representatives(outages):
    """Retain a disjoint outage for every plan that has one."""
    first = outages[0]
    yield first
    for x in first:
        second = edge_avoiding(outages, (x,))
        if second is None:
            continue
        yield second
        for y in second:
            third = edge_avoiding(outages, (x, y))
            if third is not None:
                yield third


def suffix_score(left, right, center):
    """Capacity of two stars, saturated at five."""
    size = left + right + center
    if size >= 5 and left >= 2 and right >= 2:
        return 5
    if size >= 4 and left and right:
        return 4
    return min(3, size)


def best_first_plan(n, outages, neighbors):
    degrees = [len(row) for row in neighbors]
    buckets = [[] for _ in range(6)]
    for vertex, degree in enumerate(degrees):
        buckets[min(5, degree)].append(vertex)
    by_degree = [vertex for bucket in reversed(buckets) for vertex in bucket]

    best = (0, (n, n + 1), outages[0])
    ceiling = min(5, len(outages) - 1)
    if ceiling == 0:
        return best

    for outside in outside_representatives(outages):
        for x, y in outages:
            if x in outside or y in outside:
                continue
            score = suffix_score(degrees[x] - 1, degrees[y] - 1, 1)
            if score > best[0]:
                best = (score, (x, y), outside)
                if score == ceiling:
                    return best

        marked = [-1] * (n + 2)
        for x in range(n + 2):
            if x in outside:
                continue
            marked[x] = x
            for y in neighbors[x]:
                marked[y] = x
            for y in by_degree:
                if marked[y] != x and y not in outside:
                    score = suffix_score(degrees[x], degrees[y], 0)
                    if score > best[0]:
                        best = (score, (min(x, y), max(x, y)), outside)
                        if score == ceiling:
                            return best
                    break
    return best


def sample_suffix(neighbors, plan):
    """Take up to three edges per arm and keep the center edge."""
    x, y = plan
    edges = []
    for vertex, other_center in ((x, y), (y, x)):
        taken = 0
        for leaf in neighbors[vertex]:
            if leaf != other_center:
                edges.append((min(vertex, leaf), max(vertex, leaf)))
                taken += 1
                if taken == 3:
                    break
    if y in neighbors[x]:
        edges.append(plan)
    return edges


def small_menu(n, outages):
    """Solve the sampled graph directly by first-winner elimination."""
    vertices = sorted({v for edge in outages for v in edge} | {n, n + 1})
    moves = []
    for plan in combinations(vertices, 2):
        x, y = plan
        mask = sum(1 << i for i, edge in enumerate(outages)
                   if x not in edge and y not in edge)
        if mask:
            moves.append((plan, mask))

    @cache
    def best(remaining):
        answer = ()
        for plan, mask in moves:
            won = mask & remaining
            if won:
                suffix = best(remaining ^ won)
                if 1 + len(suffix) > len(answer):
                    index = (won & -won).bit_length() - 1
                    answer = ((plan, outages[index]), *suffix)
        return answer

    return best((1 << len(outages)) - 1)


def solve(n, outages):
    if not outages:
        return {"capacity": 0, "plans": [], "witness_outages": []}
    outages = [tuple(edge) for edge in outages]
    neighbors = [[] for _ in range(n + 2)]
    for x, y in outages:
        neighbors[x].append(y)
        neighbors[y].append(x)

    score, first, outside = best_first_plan(n, outages, neighbors)
    suffix = small_menu(n, sample_suffix(neighbors, first))[:score]
    assert len(suffix) == score
    menu = ((first, outside), *suffix)
    return {
        "capacity": len(menu),
        "plans": [plan for plan, _ in menu],
        "witness_outages": [edge for _, edge in menu],
    }


def main():
    data = json.load(sys.stdin)
    json.dump(solve(data["n"], data["outages"]), sys.stdout)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
