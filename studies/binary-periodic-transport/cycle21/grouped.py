"""Batched cycle exchanges for exact, integral periodic return."""

from collections import Counter

from model import encode, peel, validate


def parity_value(tables, total):
    """Reduce odd parity minimization to an unconstrained choice and one flip."""
    costs = [(t[0][1] + t[1][0], t[0][0] + t[1][1]) for t in tables]
    word = [int(c1 < c0) for c0, c1 in costs]
    value = sum(cost[bit] for cost, bit in zip(costs, word))
    if sum(word) % 2 == 0:
        i = min(range(len(costs)), key=lambda j: abs(costs[j][0] - costs[j][1]))
        value += abs(costs[i][0] - costs[i][1])
        word[i] ^= 1
    return min(total, value), word


def walk(word, start, steps):
    state = start
    route = []
    for j in range(steps):
        route.append(state)
        state ^= word[j % len(word)]
    return tuple(route)


def mismatch_walk(word, start, mismatches):
    state = start
    route = []
    for j, bit in enumerate(word):
        route.append(state)
        state ^= bit ^ (j in mismatches)
    assert state == start
    return tuple(route)


def normalize(k, decomposition):
    routes = Counter()
    odd = Counter()
    stats = {"peeled_cycles": 0, "odd_pair_batches": 0, "mixed_batches": 0}
    for route, copies in decomposition:
        stats["peeled_cycles"] += 1
        if len(route) == k:
            routes[route] += copies
        else:
            word = tuple(route[j] ^ route[j + 1] for j in range(k))
            odd[word] += copies
    odd_words = sorted(odd)
    active = None
    for word in odd_words:
        if active is None:
            active = word
            continue
        copies = min(odd[active], odd[word])
        j = next(j for j in range(k) if active[j] != word[j])
        for source in (active, word):
            even = list(source)
            even[j] ^= 1
            for state in (0, 1):
                routes[walk(even, state, k)] += copies
            odd[source] -= copies
        stats["odd_pair_batches"] += 1
        if not odd[active]:
            active = word if odd[word] else None
    if active is not None:
        remaining = odd[active]
        singles = Counter()
        final_routes = Counter()
        for route, copies in sorted(routes.items()):
            word = tuple(route[j] ^ route[(j + 1) % k] for j in range(k))
            mismatch = [j for j in range(k) if word[j] != active[j]]
            assert len(mismatch) % 2 == 1
            index = 0
            while remaining and index + 2 < len(mismatch):
                exchanged = min(remaining, copies)
                remaining -= exchanged
                stats["mixed_batches"] += 1
                singles[route[0], mismatch[index]] += exchanged
                singles[1 ^ route[0], mismatch[index + 1]] += exchanged
                if exchanged < copies:
                    current = mismatch_walk(active, route[0], set(mismatch[index:]))
                    final_routes[current] += copies - exchanged
                    copies = exchanged
                index += 2
            if index + 1 == len(mismatch):
                singles[route[0], mismatch[index]] += copies
            else:
                final_routes[mismatch_walk(active, route[0], set(mismatch[index:]))] += copies
        for (start, layer), copies in singles.items():
            final_routes[mismatch_walk(active, start, {layer})] += copies
        if remaining:
            final_routes[walk(active, 0, 2 * k)] += remaining
        routes = final_routes
    return routes, stats


def solve(tables):
    total = validate(tables)
    expected, certificate = parity_value(tables, total)
    routes, stats = normalize(len(tables), peel(tables))
    result = encode(tables, routes, certificate if expected < total else None)
    assert result["fixed"] == expected
    return result, stats
