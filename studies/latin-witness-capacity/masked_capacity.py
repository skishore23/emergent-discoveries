#!/opt/homebrew/bin/python3.13
"""Exact ordered capacity for a sparsely erased Latin square."""

import json
import sys


def read_instance(instance):
    table, holes = instance["table"], instance["holes"]
    n = len(table)
    labels = set(range(n))
    if (type(table) is not list or n < 6 or type(holes) is not list
            or len(holes) > n):
        raise ValueError("invalid table or hole list")
    for row in table:
        if (type(row) is not list or len(row) != n
                or any(type(value) is not int for value in row) or set(row) != labels):
            raise ValueError("invalid Latin row")
    if any(set(column) != labels for column in zip(*table)):
        raise ValueError("invalid Latin column")
    erased = set()
    for cell in holes:
        if (type(cell) is not list or len(cell) != 2
                or any(type(value) is not int or value not in labels for value in cell)
                or tuple(cell) in erased):
            raise ValueError("invalid or duplicate hole")
        erased.add(tuple(cell))
    return table, erased


def result(queries, witnesses, kind, data=None):
    return {"capacity": len(queries), "queries": queries, "witnesses": witnesses,
            "upper_certificate": {"kind": kind, "data": data}}


def seven(table, erased):
    n = len(table)
    row_holes, col_holes, sym_holes = ([0] * n for _ in range(3))
    for r, c in erased:
        row_holes[r] += 1
        col_holes[c] += 1
        sym_holes[table[r][c]] += 1
    r, c, t = next((r, c, t) for r, row in enumerate(table) for c, t in enumerate(row)
                   if (r, c) not in erased and row_holes[r] + col_holes[c] + sym_holes[t] <= 3)
    cols = {s: j for j, s in enumerate(table[r]) if j != c and (r, j) not in erased}
    rows = {row[c]: i for i, row in enumerate(table) if i != r and (i, c) not in erased}
    a, b = [s for s in cols if s in rows][:2]
    on_symbol = next((i, j, t) for i, row in enumerate(table) if i != r
                     for j, s in enumerate(row) if s == t and (i, j) not in erased)
    outside = next((i, j, s) for i, row in enumerate(table) if i != r
                   for j, s in enumerate(row) if j != c and s != t and (i, j) not in erased)
    queries = [(r,c,t), (r,c,n), (r,cols[a],a), (r,n,t),
               (rows[a],c,a), (n,c,t), (rows[a],cols[a],n)]
    witnesses = [outside, on_symbol, (rows[b],c,b), (rows[a],c,a),
                 (r,cols[b],b), (r,cols[a],a), (r,c,t)]
    return queries, witnesses


def compose(left, right):
    return tuple(left[value] for value in right)


def extend(translations, generators, g, identity):
    """Adjoin a commuting permutation and check its first returning power."""
    if any(compose(g, old) != compose(old, g) for old, _ in generators):
        return None
    expanded = dict(translations)
    power = g
    exponent = 1
    while power[identity] not in translations:
        for row in translations.values():
            new_row = compose(power, row)
            label = new_row[identity]
            if label in expanded:
                return None
            expanded[label] = new_row
        power = compose(g, power)
        exponent += 1
    if exponent == 1 or power != translations[power[identity]]:
        return None
    return expanded, [*generators, (g, exponent)]


def abelian_completion(table, erased):
    """Find a surviving abelian completion, if one exists."""
    n = len(table)
    row_count, col_count = [0] * n, [0] * n
    for r, c in erased:
        row_count[r] += 1
        col_count[c] += 1
    unknown = {(r, c) for r, c in erased if row_count[r] >= 2 and col_count[c] >= 2}
    dirty_rows = {r for r, _ in unknown}
    dirty_cols = {c for _, c in unknown}
    r0 = next(r for r in range(n) if r not in dirty_rows)
    c0 = next(c for c in range(n) if c not in dirty_cols)
    row_labels = [row[c0] for row in table]
    col_order = [0] * n
    for c, label in enumerate(table[r0]):
        col_order[label] = c
    identity = table[r0][c0]
    translations = {identity: tuple(range(n))}
    generators = []
    for r, label in enumerate(row_labels):
        if r in dirty_rows or label in translations:
            continue
        g = tuple(table[r][c] for c in col_order)
        step = extend(translations, generators, g, identity)
        if step is None:
            return None
        translations, generators = step

    def certificate(rows, gens):
        if len(rows) != n:
            return None
        for r, label in enumerate(row_labels):
            for normalized_col, c in enumerate(col_order):
                if (r, c) not in unknown and table[r][c] != rows[label][normalized_col]:
                    return None
        return {"pivot": [r0, c0], "generators": gens}

    if len(translations) == n:
        return certificate(translations, generators)
    if 2 * len(translations) != n:
        return None
    r = next(r for r, label in enumerate(row_labels) if label not in translations)
    missing = [j for j, c in enumerate(col_order) if (r, c) in unknown]
    g = [table[r][c] for c in col_order]
    attempts = [tuple(g)]
    if len(missing) == 2:
        a, b = missing
        g[a], g[b] = g[b], g[a]
        attempts.append(tuple(g))
    for attempt in attempts:
        step = extend(translations, generators, attempt, identity)
        if step is not None:
            answer = certificate(*step)
            if answer is not None:
                return answer
    return None


def eight(table, erased):
    n = len(table)
    active = [(r, c, value) for r, row in enumerate(table)
              for c, value in enumerate(row) if (r, c) not in erased]
    # The third mapped axis is the axis where the opposite pair differs.
    for x, y, z in ((0,1,2), (1,2,0), (2,0,1)):
        value = [[-1] * n for _ in range(n)]
        position = [[-1] * n for _ in range(n)]
        columns = [[] for _ in range(n)]
        for point in active:
            r, c, s = point[x], point[y], point[z]
            value[r][c] = s
            position[r][s] = c
            columns[c].append((r, s))
        for mid_column, entries in enumerate(columns):
            for i, (r, high) in enumerate(entries):
                for j in range(i):
                    R, low = entries[j]
                    for mid_row, positions in enumerate(position):
                        c, C = positions[high], positions[low]
                        if c < 0 or C < 0 or mid_row == r or mid_row == R:
                            continue
                        u, v = value[r][C], value[R][c]
                        if u < 0 or v < 0 or u == v:
                            continue
                        queries = [(r,c,low), (R,C,high), (mid_row,mid_column,u),
                                   (r,C,low), (r,C,high), (r,c,high),
                                   (R,c,high), (R,c,low)]
                        tail = [(R,c,v), (mid_row,c,high), (R,mid_column,low),
                                (mid_row,C,low), (r,C,u), (r,mid_column,high)]
                        original_order = [(x, y, z).index(axis) for axis in range(3)]
                        def lift(point):
                            return tuple(point[axis] for axis in original_order)

                        queries = [lift(q) for q in queries]
                        first, second = queries[:2]
                        w1 = next(p for p in active if all(a != b for a,b in zip(p, first)))
                        w2 = next(p for p in active if all(a != b for a,b in zip(p, second))
                                  and any(a == b for a,b in zip(p, first)))
                        return queries, [w1, w2, *map(lift, tail)]
    return None


def solve(instance):
    table, erased = read_instance(instance)
    completion = abelian_completion(table, erased)
    if completion is not None:
        return result(*seven(table, erased), "abelian_completion", completion)
    chain = eight(table, erased)
    if chain is not None:
        return result(*chain, "rank8")
    return result(*seven(table, erased), "cross_exhaustion")


if __name__ == "__main__":
    try:
        print(json.dumps(solve(json.load(sys.stdin))))
    except (ValueError, TypeError, KeyError, AttributeError, IndexError) as error:
        sys.exit(str(error))
