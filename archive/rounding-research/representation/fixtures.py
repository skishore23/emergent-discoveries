"""Coordinator-only instance generator. Discovery receives only the emitted JSON."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import json

HERE = Path(__file__).resolve().parent
GRID = HERE.parent / "structural-laws-boundary/native-grid-minimal.json"


def literal(arcs, prices, seed, marked=()):
    tags = ["s", "a", "b", "t", "u", "z", *sorted(prices)]
    lookup = {v: i for i, v in enumerate(tags)}
    axis = [0, 3, 3, 5, 0, 6] + [0] * len(prices)
    contacts = {(4, 1), (2, 5)}
    for source, target in sorted(set(map(tuple, arcs)) | {("s", "u"), ("z", "t")}):
        x, y = lookup[source], lookup[target]
        mark = int((source, target) in marked)
        length = 2 + (4 * ((axis[y] - axis[x] - mark) % 7) + 5) % 7
        track = [x, *range(len(axis), len(axis) + length - 1), y]
        axis.extend((axis[x] + 2 * k + mark) % 7 for k in range(1, length))
        contacts.update(zip(track, track[1:]))
    n = len(axis)
    positive, zero = [1] * n, [0] * n
    positive[0] = positive[3] = 0
    for i, j in combinations(range(n), 2):
        if (i, j) not in contacts and (j, i) not in contacts:
            bit = 1 << (1 + i * n + j)
            zero[i] |= bit
            positive[j] |= bit
    assert all(not (a & b) for a, b in zip(zero, positive))
    opaque = list(range(n))
    Random(seed).shuffle(opaque)
    cap = sum(prices.values())
    variables, tables = [], []
    for i in range(n):
        price = prices.get(tags[i], cap + 1) if i < len(tags) else cap + 1
        allowed = [h for h in range(3) if positive[i] & 1 or (axis[i] + h) % 7 in (2, 3, 4, 5)]
        variables.append({"id": opaque[i], "price": str(price), "allowed": allowed})
    for i, j in combinations(range(n), 2):
        separate = (zero[i] & positive[j]) or (zero[j] & positive[i])
        if separate:
            continue
        u, v = sorted((i, j), key=lambda k: opaque[k])
        assert (i, j) in contacts or (j, i) in contacts
        forbidden = [[p, q] for p, q in product(range(3), repeat=2)
                     if (axis[u] + p - axis[v] - q) % 7 not in (2, 3, 4, 5)]
        tables.append([opaque[u], opaque[v], forbidden])
    assert len(tables) == len(contacts)
    return {"variables": sorted(variables, key=lambda r: r["id"]),
            "conflicts": sorted(tables), "cap": str(cap)}, {v: opaque[i] for v, i in lookup.items()}


def shapes(index, seed):
    rng = Random(seed)
    left, right, shared, pivots = (["l", "ll"], ["r", "rr"], ["h", "hh"], ["p", "pp"])
    chosen = [left, right, shared, pivots]
    for k, group in enumerate(chosen):
        if index in ((1, 5), (0, 4), (1, 3, 6), (2, 4, 5, 7))[k]:
            group.pop()
    vertices = sum(chosen, [])
    arcs = {("s", l) for l in left} | {(r, "t") for r in right}
    arcs |= {("a", h) for h in shared} | {(h, "b") for h in shared}
    for p in pivots:
        arcs.add((rng.choice(left), p))
        arcs.add((p, rng.choice(right)))
        for group, outgoing in ((left, False), (right, True), (shared, False), (shared, True)):
            for v in group:
                if rng.randrange(4) != 0:
                    arcs.add((p, v) if outgoing else (v, p))
    if index in (2, 3):
        arcs |= {(shared[0], p) for p in pivots} | {(p, shared[0]) for p in pivots}
    if index == 4:
        # Isolated unmarked owner and a half-hinge. Both test non-uniqueness/abstention.
        arcs.remove((shared[0], "b"))
        arcs = {edge for edge in arcs if shared[0] not in edge or edge == ("a", shared[0])}
    if index == 5:
        arcs = {edge for edge in arcs if left[-1] not in edge or edge == ("s", left[-1])}
    if index == 6:
        arcs.add((left[0], right[0]))
    marked = set()
    if index == 7:
        # The three present corners have ternary prime supports. The fourth
        # needs two extra phase drops and is absent in the original tables.
        pivot = pivots[0]
        arcs = ({("s", l) for l in left} | {(l, pivot) for l in left}
                | {(pivot, r) for r in right} | {(r, "t") for r in right})
        marked = {(left[1], pivot), (pivot, right[1])}
    price = {v: F(rng.randrange(2, 8), rng.randrange(2, 5)) for v in vertices}
    return literal(arcs, price, seed, marked)[0]


def development():
    vertices = ["l", "h", "r", "p", "q"]
    arcs = {("s", "l"), ("a", "h"), ("h", "b"), ("r", "t")}
    arcs |= {edge for p in ("p", "q") for edge in (("l", p), (p, "r"), ("h", p), (p, "h"))}
    return literal(arcs, dict.fromkeys(vertices, F(1)), 4282)[0]


def boundary():
    grid = json.loads(GRID.read_text())
    return literal(grid["arcs"], {k: F(v) for k, v in grid["weights"].items()}, 15011)


def random_energy(seed, high_order, variant):
    rng = Random(seed)
    n = 7 + (variant % 3)
    ids = rng.sample(range(9, 400), n)
    terms = [[[x], [rng.randrange(4), rng.randrange(4)]] for x in ids]
    if high_order:
        for k in range(4):
            scope = rng.sample(ids, 3 + (k % 3))
            size = len(scope)
            values = [rng.randrange(1, 5) * min(m, size - m) for m in range(size + 1)]
            # Use a single strength and retain possible ties between slopes.
            strength = values[1]
            values = [strength * min(m, size - m) for m in range(size + 1)]
            if k == 0 and variant == 2:
                values = [int(m not in (0, size)) * (1 if m == 1 else 8) for m in range(size + 1)]
            table = [values[sum(bits)] for bits in product(range(2), repeat=size)]
            if k == 0 and variant == 3:
                table[1] += 1
            terms.append([scope, table])
    else:
        # An arbitrary pairwise binary energy in the original label orientation.
        flips = [rng.randrange(2) for _ in ids]
        if variant == 0:
            flips = [0] * n
        edges = {(k, (k + 1) % n) for k in range(n)}
        edges |= {(k, k + 2) for k in range(0, n - 2, 2)}
        for i, j in sorted(edges):
            weight = rng.randrange(1, 6)
            a, b = rng.randrange(3), rng.randrange(3)
            table = [a * x + b * y + weight * ((x ^ flips[i]) != (y ^ flips[j]))
                     for x, y in product(range(2), repeat=2)]
            if variant in (2, 3) and (i, j) == (0, 1):
                # Flip only the interaction, keeping the original unary offsets.
                table = [a * x + b * y + weight * ((x ^ flips[i]) == (y ^ flips[j]))
                         for x, y in product(range(2), repeat=2)]
            terms.append([[ids[i], ids[j]], table])
    rng.shuffle(terms)
    return {"variables": sorted(ids), "terms": terms}


def emit(output):
    output.mkdir(parents=True, exist_ok=False)
    seeds = (19477, 40343, 56291, 80363, 89113, 96043, 107429, 173543)
    for k, seed in enumerate(seeds):
        (output / f"repair-{k + 1}.json").write_text(json.dumps(shapes(k, seed), separators=(",", ":")) + "\n")
    (output / "repair-9.json").write_text(json.dumps(boundary()[0], separators=(",", ":")) + "\n")
    for prefix, higher, seeds in (("pair", False, (277, 713, 3209, 19373)),
                                   ("hyper", True, (139, 401, 3889, 33317))):
        for k, seed in enumerate(seeds):
            (output / f"{prefix}-{k + 1}.json").write_text(
                json.dumps(random_energy(seed, higher, k), separators=(",", ":")) + "\n")


if __name__ == "__main__":
    import sys
    emit(Path(sys.argv[1]))
