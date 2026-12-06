"""Exact minimum observation swaps for a prescribed offset order."""
from collections import Counter
from functools import cache
from residue_optimum import optimum
from math import gcd
from calibration import periods


def replay(channels, order, swaps):
    a, b = channels
    out = b.copy()
    for x, y in swaps:
        if not 0 <= x < len(a) or not 0 <= y < len(a) or x == y:
            raise ValueError("invalid swap")
        out[x], out[y] = out[y], out[x]
    if any(len(cycle) != order for cycle in periods([a, out])):
        raise ValueError("repair does not attain the order")
    return out


def lift(cycles, groups, order):
    swaps = []
    for group in groups:
        first, *rest = group
        current = cycles[first].copy()
        for index in rest:
            extra = cycles[index]
            swaps.append((current[-1], extra[-1]))
            current.extend(extra)
        for end in range(len(current)-order, 0, -order):
            swaps.append((current[end-1], current[-1]))
            del current[end:]
    return swaps


def character_bound(lengths, order):
    counts = Counter(length % order for length in lengths)
    return min(
        (sum(((t*r % order) or order)*n for r,n in counts.items()) // order, t)
        for t in range(1, order) if gcd(t, order) == 1
    )


def greedy_partition(lengths, order, multiplier, budget=None):
    free = [i for i, x in enumerate(lengths) if x % order]
    groups = [[i] for i, x in enumerate(lengths) if x % order == 0]
    prices = [multiplier*x % order for x in lengths]
    work = 0
    while free:
        # One subset-sum pass to obtain a unit-price witness.
        previous = {0: None}
        for index in free:
            price = prices[index]
            for value in tuple(previous):
                work += 1
                if budget is not None and work > budget:
                    return None, work
                target = value + price
                if target <= order and target not in previous:
                    previous[target] = (value, index)
            if order in previous:
                break
        if order not in previous:
            return None, work
        group = []
        value = order
        while value:
            value, index = previous[value]
            group.append(index)
        removed = set(group)
        free = [i for i in free if i not in removed]
        groups.append(group)
    return groups, work


def order_dp(lengths, order):
    """Ordinary exact residual DP over indistinguishable residue counts."""
    hist = {}
    for i, x in enumerate(lengths):
        hist.setdefault(x % order, []).append(i)
    neutral = [[i] for i in hist.pop(0, ())]
    residues = sorted(hist)
    full = tuple(len(hist[x]) for x in residues)

    @cache
    def dp(counts):
        if not any(counts):
            return 0, None
        closes = sum(r*c for r,c in zip(residues, counts)) % order == 0
        best = max((dp(counts[:i]+(c-1,)+counts[i+1:])[0], i)
                   for i,c in enumerate(counts) if c)
        return best[0]+closes, best[1]

    _, choice = dp(full)
    counts = full
    sequence = []
    while choice is not None:
        residue = residues[choice]
        sequence.append(hist[residue].pop())
        counts = counts[:choice]+(counts[choice]-1,)+counts[choice+1:]
        _, choice = dp(counts)
    groups = neutral
    current = []
    total = 0
    for i in reversed(sequence):
        current.append(i)
        total += lengths[i]
        if total % order == 0:
            groups.append(current)
            current = []
    assert not current
    return groups, dp.cache_info().misses


def solve(channels, order, character=True):
    cycles = periods(channels)
    if type(order) is not int or order < 2 or sum(map(len, cycles)) % order:
        raise ValueError("order must divide the station count and exceed one")
    lengths = list(map(len, cycles))
    units_budget = (order-1)*len({x % order for x in lengths})
    groups = None
    multiplier = None
    search_work = 0
    branch = "erased"
    if character and units_budget <= 200_000:
        bound, multiplier = character_bound(lengths, order)
        groups, search_work = greedy_partition(lengths, order, multiplier, 250_000)
        branch = "attempted"
        if groups is not None and len(groups) != bound:
            groups = None
    elif character:
        branch = "guarded"
    states = 0
    kind = "character"
    if groups is None:
        groups, states = optimum(lengths, order)
        kind = "residue_dp"
    swaps = lift(cycles, groups, order)
    assert len(swaps) == len(cycles) + sum(lengths)//order - 2*len(groups)
    return {"swaps": swaps, "groups": groups, "kind": kind,
            "multiplier": multiplier, "branch": branch,
            "price_scan_upper": units_budget if branch == "attempted" else 0,
            "search_work": search_work, "dp_states": states}
