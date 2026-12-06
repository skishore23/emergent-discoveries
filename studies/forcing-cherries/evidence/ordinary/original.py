"""Ordinary exact optimization on original unit-edge trees."""
from collections import Counter


def graph(branches, split=None):
    edges = []
    ids = []

    def visit(node):
        if type(node) is int and node >= 0:
            ids.append(node)
            return node
        if not isinstance(node, (tuple, list)) or len(node) != 2:
            raise ValueError("invalid binary node")
        left, right = [visit(child) for child in node]
        parent = -1 - len(edges) // 2
        edges.extend(((parent, left), (parent, right)))
        return parent

    roots = [visit(branch) for branch in branches]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate terminal")
    if split is None and len(roots) == 1:
        return roots[0], edges, set(ids)
    if len(roots) != 4 or type(split) is not int or split not in (0, 1):
        raise ValueError("invalid quartet")
    left = -1 - len(edges) // 2
    right = left - 1
    order = (0, 1, 2, 3) if split == 0 else (0, 2, 1, 3)
    edges.extend(((left, roots[order[0]]), (left, roots[order[1]]),
                  (right, roots[order[2]]), (right, roots[order[3]]), (left, right)))
    return left, edges, set(ids)


class Cut:
    def __init__(self, root, edges, terminals):
        self.root = root
        self.edges = edges
        self.terminals = terminals
        self.children = {}
        adjacent = {}
        for a, b in edges:
            adjacent.setdefault(a, []).append(b)
            adjacent.setdefault(b, []).append(a)
        self.postorder = []

        def orient(node, parent):
            children = [v for v in adjacent.get(node, ()) if v != parent]
            self.children[node] = children
            for child in children:
                orient(child, node)
            self.postorder.append(node)

        orient(root, None)
        self.bits = {leaf: 1 << index for index, leaf in enumerate(sorted(terminals))}

    def mask(self, support):
        ids = list(support)
        if (any(type(leaf) is not int for leaf in ids)
                or len(ids) != len(set(ids)) or not set(ids) <= self.terminals):
            raise ValueError("invalid terminal subset")
        return sum(self.bits[leaf] for leaf in ids)

    def costs(self, mask):
        scores = {}
        for node in self.postorder:
            if node in self.bits:
                bit = int(bool(mask & self.bits[node]))
                scores[node] = (bit * 10**9, (1 - bit) * 10**9)
            else:
                children = [scores[v] for v in self.children[node]]
                scores[node] = (sum(min(z, o + 1) for z, o in children),
                                sum(min(z + 1, o) for z, o in children))
        return scores

    def witness(self, support):
        scores = self.costs(self.mask(support))
        removed = []

        def trace(node, label):
            for child in self.children[node]:
                zero, one = scores[child]
                child_label = int(one + (label == 0) < zero + (label == 1))
                if child_label != label:
                    removed.append(sorted((node, child)))
                trace(child, child_label)

        zero, one = scores[self.root]
        trace(self.root, int(one < zero))
        return {"value": min(zero, one), "edges": sorted(removed)}

    def verify(self, support, certificate):
        mask = self.mask(support)
        claimed = certificate["value"]
        removed = [tuple(edge) for edge in certificate["edges"]]
        original = {tuple(sorted(edge)) for edge in self.edges}
        if (claimed != len(removed) or len(removed) != len(set(removed))
                or not set(removed) <= original
                or claimed != min(self.costs(mask)[self.root])):
            raise ValueError("invalid original cut certificate")
        parent = {}

        def component(node):
            while node in parent:
                node = parent[node]
            return node

        for a, b in original - set(removed):
            ca, cb = component(a), component(b)
            if ca != cb:
                parent[ca] = cb
        labels = {}
        for leaf, bit in self.bits.items():
            root = component(leaf)
            state = bool(mask & bit)
            if labels.setdefault(root, state) != state:
                raise ValueError("cut fails to separate terminals")


def attainable(limit):
    states = {1: Counter({(1, 1): 1})}
    for n in range(2, limit + 1):
        counts = Counter()
        for size in range(1, n // 2 + 1):
            left, right = states[size], states[n - size]
            for (a, b), multiplicity in left.items():
                for (x, y), other in right.items():
                    if size == n - size and (a, b) > (x, y):
                        continue
                    ways = multiplicity * other
                    if size == n - size and (a, b) == (x, y):
                        ways = multiplicity * (multiplicity + 1) // 2
                    counts[min(a + y, x + b), min(a, x, b + y)] += ways
        states[n] = counts
    return states
