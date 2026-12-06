"""Optimal ordered avoidant queries for a Latin square of order at least six."""
import json
import sys


def normalize(table):
    n = len(table)
    if n < 6 or any(len(row) != n for row in table):
        raise ValueError("expected a square matrix of order at least six")
    rows = [0] * n
    columns = [0] * n
    column_seen = [[False] * n for _ in range(n)]
    for i, row in enumerate(table):
        row_seen = [False] * n
        for j, value in enumerate(row):
            if (type(value) is not int or not 0 <= value < n
                    or row_seen[value] or column_seen[j][value]):
                raise ValueError("expected a Latin square with IDs 0 through n-1")
            row_seen[value] = column_seen[j][value] = True
        rows[row[0]] = i
        columns[table[0][i]] = i
    loop = [[table[i][j] for j in columns] for i in rows]
    return loop, table[0][0], rows, columns


def find_failure(loop, identity):
    """Return an original loop noncommutation or a translation disagreement."""
    n = len(loop)
    for a in range(n):
        for b in range(a):
            if loop[a][b] != loop[b][a]:
                return "noncommutation", (a, b)

    generators = []
    orbit = [identity]
    seen = [False] * n
    seen[identity] = True
    tree = []
    while len(orbit) < n:
        g = seen.index(False)
        for h in generators:
            for y in range(n):
                if loop[g][loop[h][y]] != loop[h][loop[g][y]]:
                    return "translations", (y, g, h)
        generators.append(g)
        orbit = [identity]
        seen = [False] * n
        seen[identity] = True
        tree = []
        for y in orbit:
            for h in generators:
                z = loop[h][y]
                if not seen[z]:
                    seen[z] = True
                    orbit.append(z)
                    tree.append((y, h, z))

    for b in range(n):
        for y, g, z in tree:
            if loop[b][z] != loop[g][loop[b][y]]:
                return "translations", (y, b, g)
    return "abelian", ()


def seven(loop, e, fresh):
    a, b = [x for x in range(len(loop)) if x != e][:2]
    inverse = loop[a].index(e)
    y = next(x for x in range(len(loop)) if x not in (e, inverse))
    return [
        ((e, e, e), (a, y)),
        ((e, e, fresh), (a, inverse)),
        ((e, a, a), (b, e)),
        ((e, fresh, e), (a, e)),
        ((a, e, a), (e, b)),
        ((fresh, e, e), (e, a)),
        ((a, a, fresh), (e, e)),
    ]


def eight(loop, e, a, b, fresh):
    if loop[a][b] == e:
        a, b = b, a
    t = loop[a][b]
    c = loop[b].index(t)
    d = next(r for r in range(len(loop))
             if r not in (e, a, b, t) and loop[r][a] != t)
    v = loop[d].index(t)
    return [
        ((e, e, t), (a, a)),
        ((b, b, a), (d, v)),
        ((a, a, b), (b, c)),
        ((e, e, b), (a, b)),
        ((e, b, b), (a, e)),
        ((e, b, a), (b, e)),
        ((fresh, b, b), (e, a)),
        ((fresh, fresh, fresh), (e, b)),
    ]


def solve(table):
    n = len(table)
    loop, e, rows, columns = normalize(table)
    kind, evidence = find_failure(loop, e)
    if kind == "abelian":
        certificate = seven(loop, e, n)
    else:
        if kind == "translations":
            y, b, g = evidence
            a, b = loop[y][b], loop[y][g]
            inverse = [0] * n
            for j, symbol in enumerate(loop[y]):
                inverse[symbol] = j
            loop = [[row[j] for j in inverse] for row in loop]
            columns = [columns[j] for j in inverse]
            e = y
        else:
            a, b = evidence
        certificate = eight(loop, e, a, b, n)
    rows.append(n)
    columns.append(n)
    return {
        "capacity": len(certificate),
        "queries": [[rows[r], columns[c], s] for (r, c, s), _ in certificate],
        "witnesses": [[rows[r], columns[c], loop[r][c]] for _, (r, c) in certificate],
        "structural_certificate": {"kind": kind, "data": list(evidence)},
    }


if __name__ == "__main__":
    print(json.dumps(solve(json.load(sys.stdin)["table"])))
