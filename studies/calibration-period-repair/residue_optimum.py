"""Residue multiplicity optimization, shared by each exact fallback."""
from collections import defaultdict
from itertools import product


def separate(lengths, order):
    buckets = defaultdict(list)
    for index, length in enumerate(lengths):
        buckets[length % order].append(index)
    fixed = [[i] for i in buckets.pop(0, [])]
    for residue in sorted(buckets):
        opposite = order-residue
        if residue > opposite:
            continue
        left, right = buckets[residue], buckets.get(opposite, [])
        pairs = len(left)//2 if residue == opposite else min(len(left), len(right))
        for _ in range(pairs):
            fixed.append([left.pop(), right.pop()])
    return fixed, {r: items for r, items in buckets.items() if items}


def optimum(lengths, order):
    fixed, buckets = separate(lengths, order)
    residues = tuple(sorted(buckets))
    capacities = tuple(len(buckets[r]) for r in residues)
    decisions = {}
    for counts in product(*(range(cap+1) for cap in capacities)):
        balance = sum(r*c for r,c in zip(residues, counts)) % order
        options = (
            (decisions[counts[:i]+(c-1,)+counts[i+1:]][0], i)
            for i,c in enumerate(counts) if c
        )
        previous, chosen = max(options, default=(0, None))
        decisions[counts] = (previous + (chosen is not None and balance == 0), chosen)
    counts = capacities
    open_block = []
    while (chosen := decisions[counts][1]) is not None:
        index = buckets[residues[chosen]].pop()
        open_block.append(index)
        counts = counts[:chosen]+(counts[chosen]-1,)+counts[chosen+1:]
        if sum(r*c for r,c in zip(residues, counts)) % order == 0:
            fixed.append(open_block)
            open_block = []
    assert not open_block
    return fixed, len(decisions)
