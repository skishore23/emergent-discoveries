"""Recover exact owner supports and candidate factors from raw phase relations."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product

TOP, BOTTOM = (-1, 0), (-2, 0)
PHASES = tuple(range(3))


def compile_instance(data):
    """Order implications are inferred locally by testing the supplied tables."""
    graph = defaultdict(set)
    variables = {row["id"]: row for row in data["variables"]}
    owners = tuple(sorted(i for i, row in variables.items()
                          if Fraction(row["price"]) <= Fraction(data["cap"])))
    for i, row in variables.items():
        domain = row["allowed"]
        if not domain or set(domain) != set(range(min(domain), max(domain) + 1)):
            raise ValueError(("noninterval unary table", i, domain))
        graph[i, 2].add((i, 1))
        for level in (1, 2):
            if min(domain) >= level:
                graph[TOP].add((i, level))
            if max(domain) < level:
                graph[i, level].add(BOTTOM)
    for i, j, bad in data["conflicts"]:
        allowed = set(product(PHASES, repeat=2)) - {tuple(pair) for pair in bad}
        rules = []
        ids = i, j
        for left, right in ((0, 1), (1, 0)):
            for a, b in product((1, 2), repeat=2):
                if all(pair[left] < a or pair[right] >= b for pair in allowed):
                    rules.append((left, a, right, b))
                    graph[ids[left], a].add((ids[right], b))
        if {pair for pair in product(PHASES, repeat=2)
                if all(pair[l] < a or pair[r] >= b for l, a, r, b in rules)} != allowed:
            raise ValueError(("unsupported binary table", i, j, bad))
    return owners, graph


def project(owners, graph):
    """Contract protected interiors, recording one lift for every projected edge."""
    visible = {TOP, BOTTOM} | {(i, h) for i in owners for h in (1, 2)}
    projected = {v: {} for v in sorted(visible)}
    for s in projected:
        seen = {s}
        queue = deque([(s, (s,))])
        while queue:
            v, path = queue.popleft()
            for w in sorted(graph.get(v, ())):
                if w in seen:
                    continue
                seen.add(w)
                witness = (*path, w)
                if w in visible:
                    projected[s][w] = witness
                else:
                    queue.append((w, witness))
    return projected


def path(graph, deleted, source=TOP, sink=BOTTOM):
    parent = {source: None}
    queue = deque([source])
    while queue:
        v = queue.popleft()
        if v == sink:
            result = []
            while v is not None:
                result.append(v)
                v = parent[v]
            return result[::-1]
        for w in sorted(graph.get(v, ())):
            if w not in parent and w[0] not in deleted:
                parent[w] = v
                queue.append(w)
    return None


def witness(data, full, deleted):
    """Lift to a complete original phase assignment via reachability saturation."""
    phases = {row["id"]: 0 for row in data["variables"] if row["id"] not in deleted}
    seen = {TOP}
    stack = [TOP]
    while stack:
        v = stack.pop()
        for w in full.get(v, ()):
            if w == BOTTOM:
                return None
            if w not in seen and w[0] in phases:
                phases[w[0]] = max(phases[w[0]], w[1])
                seen.add(w)
                stack.append(w)
    return phases


def prime_supports(owners, projected):
    """Exact symbolic path acquisition. A smaller prefix subsumes a larger one."""
    bit = {i: 1 << k for k, i in enumerate(owners)}
    labels = defaultdict(set, {TOP: {0}})
    queue = deque([(TOP, 0)])
    considered = 0
    while queue:
        v, known = queue.popleft()
        if v == BOTTOM or known not in labels[v]:
            continue
        for w in projected[v]:
            considered += 1
            candidate = known | bit.get(w[0], 0)
            current = labels[w]
            if any(old & candidate == old for old in current):
                continue
            current.difference_update([old for old in current if old & candidate == candidate])
            current.add(candidate)
            queue.append((w, candidate))
    rows = {frozenset(i for i in owners if mask & bit[i]) for mask in labels[BOTTOM]}
    return rows, considered


def membership_supports(owners, projected):
    """Ordinary exact monotone acquisition from membership using upward pruning."""
    rows = set()
    calls = 0
    universe = frozenset(owners)
    for size in range(len(owners) + 1):
        for points in combinations(owners, size):
            active = frozenset(points)
            if any(row <= active for row in rows):
                continue
            calls += 1
            if path(projected, universe - active) is not None:
                rows.add(active)
    return rows, calls


def decompose(owners, projected):
    """Infer compatible rectangles from native incidence and threshold order."""
    profiles = {i: (
        max((h for h in (1, 2) if (i, h) in projected[TOP]), default=0),
        min((h for h in (1, 2) if BOTTOM in projected[i, h]), default=3),
    ) for i in owners}
    arcs = {(v, w) for v in projected for w in projected[v]
            if v[0] in profiles and w[0] in profiles and v[0] != w[0]}
    rectangles = []
    for pivot in owners:
        if profiles[pivot] != (0, 3):
            continue
        for incoming, outgoing in product(sorted(set(profiles.values())), repeat=2):
            highest = max((w[1] for v, w in arcs if w[0] == pivot
                           and profiles[v[0]] == incoming and v[1] <= incoming[0]), default=0)
            # Split by intermediate threshold. This avoids attributing a
            # high-level arrival from one endpoint to every endpoint.
            for h in range(1, highest + 1):
                left = sorted({v[0] for v, w in arcs if w[0] == pivot
                               and w[1] >= h and v[1] <= incoming[0]
                               and profiles[v[0]] == incoming})
                right = sorted({w[0] for v, w in arcs if v[0] == pivot
                                and v[1] <= h and w[1] >= outgoing[1]
                                and profiles[w[0]] == outgoing})
                if left and right:
                    entry = (pivot, tuple(left), tuple(right))
                    if entry not in rectangles:
                        rectangles.append(entry)
    return profiles, rectangles


def expanded(rectangles):
    return {frozenset((g, a, b)) for g, left, right in rectangles for a, b in product(left, right)}


def rectangle_obstruction(rows, pivot, left, right):
    """A missing corner cannot occur in any containing Cartesian rectangle."""
    pairs = {(a, b) for a, b in product(left, right)
             if frozenset((pivot, a, b)) in rows}
    if not pairs:
        return None
    for a, b in product(sorted({a for a, _ in pairs}), sorted({b for _, b in pairs})):
        if (a, b) not in pairs:
            return pivot, min(pair for pair in pairs if pair[0] == a), min(
                pair for pair in pairs if pair[1] == b), (a, b)
    return None


def quotient(owners, projected):
    """Deliberately forget thresholds, keeping one reachability vertex per owner."""
    graph = defaultdict(set)
    for v, links in projected.items():
        for w in links:
            graph[v[0], 0].add((w[0], 0))
    return graph


def obstruction(owners, projected):
    """An exact interval certificate for the one-state-per-owner quotient."""
    scalar = quotient(owners, projected)
    constraints, _ = prime_supports(owners, scalar)
    universe = frozenset(owners)
    for kept in sorted(constraints, key=lambda row: (len(row), sorted(row))):
        if path(projected, universe - kept) is not None:
            continue
        larger = kept
        for owner in owners:
            candidate = larger | {owner}
            if path(projected, universe - candidate) is None:
                larger = candidate
        return {
            "required": sorted(kept),
            "allowed": sorted(larger),
            "quotient_path": path(scalar, universe - kept),
        }
    return None


def merge_obstructions(owners, projected, original):
    """Exact obstruction clutter for threshold identifications.

    Label a path by retained owners and optional lower-to-upper transitions.
    The latter represent identifications; original-invalid owner sets are pruned.
    """
    bit = {v: 1 << k for k, v in enumerate(owners)}
    forbidden = [sum(bit[v] for v in row) for row in original]
    labels = defaultdict(set, {TOP: {(0, 0)}})
    queue = deque([(TOP, 0, 0)])
    counts = 0
    while queue:
        v, need, merges = queue.popleft()
        if v == BOTTOM or (need, merges) not in labels[v]:
            continue
        transitions = [(w, 0) for w in projected[v]]
        if v[0] in bit and v[1] == 1:
            transitions.append(((v[0], 2), bit[v[0]]))
        for w, extra in transitions:
            counts += 1
            owners_on_path = need | bit.get(w[0], 0)
            used_merges = merges | extra
            if any(row & owners_on_path == row for row in forbidden):
                continue
            seen = labels[w]
            if any(a & owners_on_path == a and b & used_merges == b for a, b in seen):
                continue
            seen.difference_update([(a, b) for a, b in seen
                                    if a & owners_on_path == owners_on_path and b & used_merges == used_merges])
            seen.add((owners_on_path, used_merges))
            queue.append((w, owners_on_path, used_merges))
    blockers = {}
    for support, merges in sorted(labels[BOTTOM], key=lambda p: (bin(p[1]).count("1"), p)):
        if not any(old & merges == old for old in blockers):
            blockers[merges] = support
    return blockers, counts


def learned_merges(owners, projected, original, mode):
    """Matched point retention, first generalized disagreement, or maximum coverage."""
    bit = {v: 1 << k for k, v in enumerate(owners)}
    universe = frozenset(owners)
    forbidden = [sum(bit[v] for v in row) for row in original]
    feasible = [mask for mask in range(1 << len(owners))
                if not any(mask & row == row for row in forbidden)]
    deleted = {m: {v for v in owners if not bit[v] & m} for m in feasible}
    live = sorted(range(1 << len(owners)), key=lambda m: (-bin(m).count("1"), m))
    cache = {}
    trace = []
    calls = 0

    def explain(candidate, mask):
        nonlocal calls
        if (candidate, mask) not in cache:
            calls += 1
            graph = {v: set(links) for v, links in projected.items()}
            for v in universe - deleted[mask]:
                if bit[v] & candidate:
                    graph[v, 1].add((v, 2))
            proof = path(graph, deleted[mask])
            if proof:
                cache[candidate, mask] = sum(bit[v] for v in {
                    a[0] for a, b in zip(proof, proof[1:])
                    if a[0] == b[0] and (a[1], b[1]) == (1, 2)})
                assert cache[candidate, mask]
            else:
                cache[candidate, mask] = 0
        return cache[candidate, mask]

    while live:
        candidate = live[0]
        reject = None
        for mask in feasible:
            clause = explain(candidate, mask)
            if not clause:
                continue
            if mode == "maximum":
                # Score the exact reachability disagreement, with the same
                # candidate bank and generalized explanation as the first policy.
                rejected = [other for other in live if explain(other, mask)]
            elif mode == "point":
                rejected = [other for other in live if explain(other, mask)]
            elif mode == "first":
                rejected = [other for other in live if other & clause == clause]
            else:
                raise ValueError(mode)
            if reject is None or len(rejected) > len(reject[2]):
                reject = mask, clause, rejected
            if mode != "maximum":
                break
        if reject is None:
            return candidate, calls, trace
        mask, clause, rejected = reject
        if mode == "maximum":
            # Turn the selected action into path generalizations, one per
            # distinct explanation. Supersets are removed without verification.
            clauses = {explain(other, mask) for other in rejected}
            # The first policy also retains its complete disagreement, for parity.
        elif mode == "first":
            rejected = [other for other in live if explain(other, mask)]
            clauses = {explain(other, mask) for other in rejected}
        else:
            clauses = set()
        if clauses:
            rejected = [other for other in live
                        if any(other & clause == clause for clause in clauses)]
        rejected = set(rejected)
        trace.append({"retained": mask, "candidate": candidate, "explanation": clause,
                      "generalized": sorted(clauses), "pruned": len(rejected)})
        live = [other for other in live if other not in rejected]
    raise AssertionError("the exact unmerged representation must survive")
