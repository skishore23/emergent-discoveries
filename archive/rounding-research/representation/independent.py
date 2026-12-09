"""Original-semantics verifier using raw forbidden tuples only."""

from collections import deque
from fractions import Fraction as F
from itertools import combinations


class PhaseChecker:
    def __init__(self, data):
        self.domains = {v["id"]: set(v["allowed"]) for v in data["variables"]}
        self.prices = {v["id"]: F(v["price"]) for v in data["variables"]}
        self.cap = F(data["cap"])
        self.owners = tuple(sorted(v for v in self.prices if self.prices[v] <= self.cap))
        self.restrictions = {}
        self.adj = {v: [] for v in self.domains}
        for v, w, raw in data["conflicts"]:
            forbidden = {tuple(pair) for pair in raw}
            self.restrictions[v, w] = forbidden
            self.restrictions[w, v] = {(b, a) for a, b in forbidden}
            self.adj[v].append(w)
            self.adj[w].append(v)

    def charge(self, removed):
        assert set(removed) <= set(self.owners)
        return sum((self.prices[v] for v in set(removed)), F(0))

    def validate(self, assignment, removed):
        return (set(assignment) == self.domains.keys() - set(removed)
                and all(h in self.domains[v] for v, h in assignment.items())
                and all((assignment[v], assignment[w]) not in bad
                        for (v, w), bad in self.restrictions.items()
                        if v in assignment and w in assignment))

    def solve(self, removed):
        self.charge(removed)
        domains = {v: vals.copy() for v, vals in self.domains.items() if v not in removed}
        return self._search(domains)

    def _search(self, domains):
        queue = deque((v, w) for v, w in self.restrictions if v in domains and w in domains)
        while queue:
            v, w = queue.popleft()
            domain = {a for a in domains[v]
                      if any((a, b) not in self.restrictions[v, w] for b in domains[w])}
            if not domain:
                return None
            if domain != domains[v]:
                domains[v] = domain
                queue.extend((u, v) for u in self.adj[v] if u != w and u in domains)
        current = {v: min(domain) for v, domain in domains.items()}
        if all((current[v], current[w]) not in bad
               for (v, w), bad in self.restrictions.items() if v in current and w in current):
            return current
        k = min((v for v in domains if len(domains[v]) > 1),
                key=lambda v: (len(domains[v]), -len(self.adj[v]), v))
        for phase in sorted(domains[k]):
            complete = self._search({**domains, k: {phase}})
            if complete is not None:
                return complete
        return None

    def decisions(self, supports):
        optimum, best, calls = None, None, 0
        owners = frozenset(self.owners)
        for size in range(len(owners) + 1):
            for subset in combinations(self.owners, size):
                removed = set(subset)
                predicted = not any(removed.isdisjoint(row) for row in supports)
                actual = self.solve(removed)
                assert (actual is not None) == predicted, subset
                calls += 1
                if actual is None:
                    continue
                assert self.validate(actual, removed)
                cost = self.charge(removed)
                if optimum is None or cost < optimum:
                    optimum, best = cost, subset
        assert best is not None
        return optimum, best, calls
