"""Inverse forcing thresholds on cherry-contracted skeletons."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evidence" / "ordinary"))
from envelope import forcing
from original import Cut, graph


class Thresholds:
    def __init__(self):
        self.rows = {(1, 1): (1, None), (2, 1): (1, None)}
        self.limit = 1
        self.allocations = 0

    def extend(self):
        self.limit += 1
        p = self.limit
        for q in range(1, p + 1):
            if (p, q) in self.rows:
                continue
            total = max(q, 2)
            best = None
            for x in range(1, p):
                for y in range(1, p):
                    for z in range(1, total):
                        left_b = max(p - y, z)
                        right_b = max(p - x, total - z)
                        left = (max(x, q, left_b), left_b)
                        right = (max(y, q, right_b), right_b)
                        size = self.rows[left][0] + self.rows[right][0]
                        self.allocations += 1
                        if best is None or size < best[0]:
                            best = (size, (left, right))
            self.rows[p, q] = best

    def build(self, state, extra, leaves):
        _, children = self.rows[state]
        if children is None:
            # A padded skeleton terminal becomes a comb of weighted terminals.
            tree = (next(leaves), next(leaves))
            for _ in range(extra):
                tree = (tree, (next(leaves), next(leaves)))
            return tree
        left, right = children
        return (self.build(left, extra, leaves), self.build(right, 0, leaves))

    def shape(self, n):
        if type(n) is not int or n < 1:
            raise ValueError("expected a positive integer leaf count")
        if n == 1:
            return 0, 1
        m = n // 2
        while self.rows[self.limit, 1][0] <= m:
            self.extend()
        p = self.limit - 1
        while self.rows[p, 1][0] > m:
            p -= 1
        tree = self.build((p, 1), m - self.rows[p, 1][0], iter(range(2 * m)))
        if n % 2:
            def expand_leftmost(node):
                if isinstance(node, int):
                    return (node, n - 1)
                return (expand_leftmost(node[0]), node[1])
            tree = expand_leftmost(tree)
        return tree, p


def certificate(tree, strict):
    support, inclusive = forcing(tree)
    cut = Cut(*graph([tree]))
    return dict(tree=tree, maximum=strict, support=sorted(support),
                inclusive_support=sorted(inclusive),
                root_costs=cut.costs(cut.mask(support))[cut.root],
                inclusive_root_costs=cut.costs(cut.mask(inclusive))[cut.root],
                minimum_disagreement=cut.witness(support))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("leaves", type=int)
    args = parser.parse_args()
    print(json.dumps(certificate(*Thresholds().shape(args.leaves)), indent=2))
