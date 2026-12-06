"""Maintain exact ranked pair-outage menus under legal single-edge edits."""

import json
import sys

from solve import small_menu, suffix_score


class Node:
    __slots__ = ("count", "left", "right", "columns")

    def __init__(self):
        self.count = 0
        self.left = self.right = self.columns = None


def at(node, interval):
    """Find a dyadic interval given its binary heap index."""
    for shift in range(interval.bit_length() - 2, -1, -1):
        if node is None:
            break
        node = node.right if (interval >> shift) & 1 else node.left
    return node


def modify(node, height, x, delta, y=None):
    """Update a unary tree, or one row point in a tree of column trees."""
    if node is None:
        assert delta == 1
        node = Node()
    node.count += delta
    if y is not None:
        column_height, column = y
        node.columns = modify(node.columns, column_height, column, delta)
    if height:
        bit = 1 << (height - 1)
        if x & bit:
            node.right = modify(node.right, height - 1, x, delta, y)
        else:
            node.left = modify(node.left, height - 1, x, delta, y)
    if node.count == 0:
        assert node.left is node.right is node.columns is None
        return None
    return node


def count(node):
    return 0 if node is None else node.count


def occupied_leaves(node, interval, base):
    if node is not None:
        if interval >= base:
            yield interval - base
        else:
            yield from occupied_leaves(node.left, 2 * interval, base)
            yield from occupied_leaves(node.right, 2 * interval + 1, base)


class DynamicOutages:
    def __init__(self, n):
        self.n = n
        self.size = n + 2
        self.height = (self.size - 1).bit_length()
        self.base = 1 << self.height
        self.degrees = [0] * self.size
        self.members = [None] * 7
        self.typed = [[None] * 7 for _ in range(7)]
        self.edges = None

    def color(self, vertex):
        return min(6, self.degrees[vertex])

    def point(self, root, x, y, delta):
        return modify(root, self.height, x, delta, (self.height, y))

    def typed_edge(self, edge, delta):
        x, y = edge
        for u, v in ((x, y), (y, x)):
            a, b = self.color(u), self.color(v)
            self.typed[a][b] = self.point(self.typed[a][b], u, v, delta)

    def row(self, x):
        node = at(self.edges, self.base + x)
        return None if node is None else node.columns

    def edit(self, x, y, delta):
        if not (0 <= x < y < self.n) or delta not in (-1, 1):
            raise ValueError("invalid edit")
        adjacent = count(at(self.row(x), self.base + y))
        if adjacent != (delta == -1):
            raise ValueError("edit must insert an absent edge or delete a present edge")
        edge = (x, y)
        affected = [edge] if delta == -1 else []
        changes = []
        for u in edge:
            old, new = self.color(u), min(6, self.degrees[u] + delta)
            if old != new:
                changes.append((u, old, new))
                for v in occupied_leaves(self.row(u), 1, self.base):
                    incident = (min(u, v), max(u, v))
                    if incident not in affected:
                        affected.append(incident)
        for incident in affected:
            self.typed_edge(incident, -1)
        for u, old, new in changes:
            if old:
                self.members[old] = modify(self.members[old], self.height, u, -1)
            if new:
                self.members[new] = modify(self.members[new], self.height, u, 1)
        self.degrees[x] += delta
        self.degrees[y] += delta
        self.edges = self.point(self.edges, x, y, delta)
        self.edges = self.point(self.edges, y, x, delta)
        if delta == -1:
            affected.remove(edge)
        else:
            affected.append(edge)
        for incident in affected:
            self.typed_edge(incident, 1)

    def contains(self, interval, vertex):
        depth = interval.bit_length() - 1
        return (self.base + vertex) >> (self.height - depth) == interval

    def population(self, color, interval, excluded):
        if color:
            total = count(at(self.members[color], interval))
        else:
            width = self.base >> (interval.bit_length() - 1)
            start = interval * width - self.base
            total = max(0, min(width, self.size - start))
            total -= sum(count(at(root, interval)) for root in self.members[1:])
        return total - sum(self.color(v) == color and self.contains(interval, v)
                           for v in excluded)

    @staticmethod
    def rectangle(root, rows, cols):
        node = at(root, rows)
        return 0 if node is None else count(at(node.columns, cols))

    def eligible_edges(self, root, rows, cols, excluded):
        row_ids = [self.base + v for v in excluded if self.contains(rows, v)]
        col_ids = [self.base + v for v in excluded if self.contains(cols, v)]
        total = self.rectangle(root, rows, cols)
        total -= sum(self.rectangle(root, i, cols) for i in row_ids)
        total -= sum(self.rectangle(root, rows, j) for j in col_ids)
        total += sum(self.rectangle(root, i, j) for i in row_ids for j in col_ids)
        return total

    def select(self, measure):
        if not measure(1, 1):
            return None
        rows = cols = 1
        while rows < self.base:
            rows *= 2
            if not measure(rows, cols):
                rows += 1
        while cols < self.base:
            cols *= 2
            if not measure(rows, cols):
                cols += 1
        return rows - self.base, cols - self.base

    def avoiding(self, excluded):
        edge = self.select(lambda i, j: self.eligible_edges(self.edges, i, j, excluded))
        return None if edge is None else tuple(sorted(edge))

    def representatives(self):
        first = self.avoiding(())
        if first is None:
            return
        yield first
        for x in first:
            second = self.avoiding((x,))
            if second is not None:
                yield second
                for y in second:
                    third = self.avoiding((x, y))
                    if third is not None:
                        yield third

    def pair_measure(self, a, b, center, outside, rows, cols):
        edges = self.eligible_edges(self.typed[a][b], rows, cols, outside)
        if center:
            return edges
        diagonal = 0
        if a == b:
            fine, coarse = max(rows, cols), min(rows, cols)
            shift = fine.bit_length() - coarse.bit_length()
            if fine >> shift == coarse:
                diagonal = self.population(a, fine, outside)
        return (self.population(a, rows, outside) *
                self.population(b, cols, outside) - diagonal - edges)

    def sample(self, plan):
        answer = []
        for x, y in (plan, plan[::-1]):
            taken = 0
            for v in occupied_leaves(self.row(x), 1, self.base):
                if v != y:
                    answer.append((min(x, v), max(x, v)))
                    taken += 1
                    if taken == 3:
                        break
        if count(at(self.row(plan[0]), self.base + plan[1])):
            answer.append(plan)
        return answer

    def menu(self):
        if self.edges is None:
            return {"capacity": 0, "plans": [], "witness_outages": []}
        best = -1
        ceiling = min(5, self.edges.count // 2 - 1)
        for outside in self.representatives():
            for score, a, b, center in PAIR_TYPES:
                if score <= best:
                    break
                if self.pair_measure(a, b, center, outside, 1, 1):
                    best = score
                    choice = (a, b, center, outside)
                    break
            if best == ceiling:
                break
        a, b, center, outside = choice
        first = tuple(sorted(self.select(
            lambda i, j: self.pair_measure(a, b, center, outside, i, j))))
        suffix = small_menu(self.n, self.sample(first))[:best] if best else ()
        assert len(suffix) == best
        menu = ((first, outside), *suffix)
        return {"capacity": best + 1, "plans": [p for p, _ in menu],
                "witness_outages": [e for _, e in menu]}


PAIR_TYPES = sorted(
    ((suffix_score(a - z, b - z, z), a, b, z)
     for a in range(7) for b in range(a, 7) for z in (0, 1) if a >= z),
    reverse=True,
)


def run(n, operations, audit=False):
    graph = DynamicOutages(n)
    for name, x, y in operations:
        delta = {"insert": 1, "delete": -1}[name]
        graph.edit(min(x, y), max(x, y), delta)
        if audit:
            from audit_outages import check_structure
            check_structure(graph)
        yield graph.menu()


def main():
    audit = "--audit" in sys.argv
    if "--jsonl" in sys.argv:
        n = json.loads(sys.stdin.readline())["n"]
        if n < 0:
            raise ValueError("n must be nonnegative")
        operations = map(json.loads, sys.stdin)
        for result in run(n, operations, audit):
            print(json.dumps(result), flush=True)
        return
    data = json.load(sys.stdin)
    if data["n"] < 0:
        raise ValueError("n must be nonnegative")
    json.dump({"results": list(run(data["n"], data["operations"], audit))},
              sys.stdout)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
