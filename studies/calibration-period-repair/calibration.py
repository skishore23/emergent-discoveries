from collections import Counter
from itertools import combinations
from math import comb
import json
import sys


def instance(lengths):
    p = []
    for length in lengths:
        start = len(p)
        p.extend(start + (i + 1) % length for i in range(length))
    return [list(range(len(p))), p]


def periods(channels):
    if type(channels) is not list or len(channels) != 2 or any(type(row) is not list for row in channels):
        raise ValueError("expected two bijective channels")
    a, b = channels
    n = len(a)
    domain = set(range(n))
    if (n < 2 or len(b) != n or any(type(x) is not int for row in channels for x in row)
            or set(a) != domain or set(b) != domain):
        raise ValueError("expected two bijective channels")
    if any(x == y for x, y in zip(a, b)):
        raise ValueError("channels must differ at every station")
    inverse = {s: i for i, s in enumerate(a)}
    seen = set()
    cycles = []
    for c in range(n):
        if c in seen:
            continue
        cycle = []
        while c not in seen:
            seen.add(c)
            cycle.append(c)
            c = inverse[b[c]]
        cycles.append(cycle)
    return cycles


def solve(channels):
    cycles = periods(channels)
    short = min(cycles, key=len)
    long = max(cycles, key=len)
    m = len(short)
    if len(long) > m:
        terms = [[h, c, 2*h-1] for c in short for h in (0, 1)]
        for current, following in zip(long[:m], long[1:m+1]):
            terms.extend([[1, current, -1], [0, following, 1]])
        return {"kind": "collapse", "columns": [long[m], long[0]], "terms": terms}
    columns = [None] * len(channels[0])
    symbols = columns.copy()
    stride = len(cycles)
    for j, cycle in enumerate(cycles):
        for i, c in enumerate(cycle):
            columns[c] = j + i * stride
            symbols[channels[0][c]] = columns[c]
    return {"kind": "calibration", "modulus": len(columns),
            "offsets": [0, stride], "columns": columns, "symbols": symbols}


def events(channels):
    return [(h, i, s) for h, row in enumerate(channels) for i, s in enumerate(row)]


def signature(records):
    adj = {}
    for h, c, s in records:
        u, v = (0, c), (1, s)
        adj.setdefault(u, []).append((h, v))
        adj.setdefault(v, []).append((h, u))
    visited = set()
    result = []
    for start in sorted(adj, key=lambda v: (len(adj[v]), v)):
        if start in visited:
            continue
        current = start
        previous = None
        colors = []
        closed = len(adj[start]) == 2
        while current not in visited:
            visited.add(current)
            options = [(h, nxt) for h, nxt in adj[current] if nxt != previous]
            if not options:
                break
            h, nxt = options[0]
            colors.append(h)
            previous, current = current, nxt
        if closed:
            assert current == start
            result.append(("cycle", len(colors)))
        else:
            result.append(("path", min((start[0], tuple(colors)),
                                       (current[0], tuple(reversed(colors))))))
    return tuple(sorted(result))


def deck(records, size):
    return Counter(signature(subset) for subset in combinations(records, size))


def probe():
    from verify_calibration import verify
    from importlib.util import module_from_spec, spec_from_file_location
    spec = spec_from_file_location("retained", "evidence/ordinary/verify.py")
    retained = module_from_spec(spec)
    spec.loader.exec_module(retained)
    for m in (2, 3, 4):
        n = 2*m+1
        yes, no = instance([n]), instance([m, m+1])
        for channels in (yes, no):
            verify(channels, solve(channels))
            active = channels + [[None]*n for _ in range(n-2)]
            assert not retained.cross_pattern_exists(active)
        left, right = events(yes), events(no)
        for size in range(2*m):
            assert deck(left, size) == deck(right, size)
        assert deck(left, 2*m) != deck(right, 2*m)
        print(json.dumps({"m": m, "events_per_input": 2*n,
                          "matching_deck_up_to": 2*m-1,
                          "largest_equal_deck_subsets_each": comb(2*n, 2*m-1),
                          "first_differing_deck": 2*m,
                          "no_certificate_terms": len(solve(no)["terms"])}))


if __name__ == "__main__":
    if sys.argv[1:] == ["probe"]:
        probe()
    else:
        print(json.dumps(solve(json.load(sys.stdin))))
