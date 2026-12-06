"""Coordinator-only generation and original-coordinate verification for ADR-304."""

import json
import subprocess
import sys
from itertools import combinations, product
from pathlib import Path
from random import Random

from group_oracle import abelian, check_chain, dihedral, exact, symmetric


def bose_loop(base_order):
    points = list(product(range(base_order), range(3)))
    index = {point: i for i, point in enumerate(points, 1)}
    n = len(points) + 1
    table = [[None] * n for _ in range(n)]
    for i in range(n):
        table[i][i] = 0
        table[i][0] = table[0][i] = i

    def block(xs):
        x, y, z = (index[point] for point in xs)
        for i, j, k in ((x, y, z), (y, z, x), (z, x, y)):
            assert table[i][j] is None
            table[i][j] = table[j][i] = k

    for x in range(base_order):
        block([(x, i) for i in range(3)])
    inv_two = pow(2, -1, base_order)
    for x, y in combinations(range(base_order), 2):
        midpoint = ((x + y) * inv_two) % base_order
        for i in range(3):
            block([(x, i), (y, i), (midpoint, (i + 1) % 3)])
    return table


def traded_cyclic(n, trades):
    table = abelian(n)
    for r, c in trades:
        s, d = r + n // 2, c + n // 2
        assert table[r][c] == table[s][d] and table[r][d] == table[s][c]
        for row in (r, s):
            table[row][c], table[row][d] = table[row][d], table[row][c]
    return table


def generate():
    seed = 30420612
    rng = Random(seed)
    designs = [
        ("cyclic-six", "abelian-isotopes", abelian(6), True),
        ("two-by-four", "abelian-isotopes", abelian(2, 4), False),
        ("three-by-nine", "abelian-isotopes", abelian(3, 9), False),
        ("cyclic-thirty-one", "abelian-isotopes", abelian(31), False),
        ("symmetric-three", "nonabelian-isotopes", symmetric(3), True),
        ("dihedral-ten", "nonabelian-isotopes", dihedral(5), False),
        ("symmetric-four", "nonabelian-isotopes", symmetric(4), False),
        ("bose-sixteen", "commutative-nonassociative-seeds", bose_loop(5), False),
        ("bose-twenty-two", "commutative-nonassociative-seeds", bose_loop(7), False),
        ("bose-twenty-eight", "commutative-nonassociative-seeds", bose_loop(9), False),
        ("trade-six", "latin-trades", traded_cyclic(6, [(0, 0)]), True),
        ("trade-eighteen", "latin-trades", traded_cyclic(18, [(0, 1), (2, 3)]), False),
        ("trade-fourteen", "latin-trades", traded_cyclic(14, [(1, 3), (3, 2), (5, 5)]), False),
    ]
    cases = []
    for name, group, table, direct_exact in designs:
        n = len(table)
        rows, columns, symbols = [rng.sample(range(n), n) for _ in range(3)]
        if name == "bose-sixteen":
            rows = columns = symbols = list(range(n))
        cases.append(
            {
                "id": name,
                "group": group,
                "direct_exact": direct_exact,
                "table": [[symbols[table[x][y]] for y in columns] for x in rows],
            }
        )
    return {"seed": seed, "cases": cases}


def inspect_latin(table):
    n = len(table)
    labels = set(range(n))
    assert n >= 6
    assert all(len(row) == n and set(row) == labels for row in table)
    assert all(set(column) == labels for column in zip(*table, strict=True))
    # Index rows by first-column symbols and columns by first-row symbols.
    rows = {table[r][0]: r for r in labels}
    columns = {table[0][c]: c for c in labels}
    loop = [[table[rows[x]][columns[y]] for y in range(n)] for x in range(n)]
    comm = next(((x, y) for x, y in product(range(n), repeat=2) if loop[x][y] != loop[y][x]), None)
    assoc = next(
        (
            (x, y, z)
            for x, y, z in product(range(n), repeat=3)
            if loop[loop[x][y]][z] != loop[x][loop[y][z]]
        ),
        None,
    )
    return loop, comm, assoc


def verify(packet, run_candidate):
    results = []
    for case in packet["cases"]:
        table = case["table"]
        n = len(table)
        loop, comm, assoc = inspect_latin(table)
        is_abelian = comm is None and assoc is None
        if case["group"] == "abelian-isotopes":
            assert is_abelian
        elif case["group"] != "latin-trades":
            assert not is_abelian
        reference = 7 if is_abelian else 8
        if case["direct_exact"]:
            assert n == 6
            search = subprocess.run(
                [sys.executable, "-B", str(Path(__file__).resolve()), "exact"],
                input=json.dumps(table),
                text=True,
                capture_output=True,
                check=True,
                timeout=30,
            )
            native = json.loads(search.stdout)
            check_chain(table, native, reference)
        raw = run_candidate(table)
        assert type(raw["capacity"]) is int and raw["capacity"] == reference, (case["id"], raw)
        witnesses = raw["witnesses"]
        queries = raw["queries"]
        evidence = raw["structural_certificate"]
        kind, labels = evidence["kind"], evidence["data"]
        assert all(type(label) is int and 0 <= label < n for label in labels)
        if kind == "abelian":
            assert not labels and is_abelian
        elif kind == "noncommutation":
            x, y = labels
            assert loop[x][y] != loop[y][x]
        else:
            assert kind == "translations"
            y, b, g = labels
            assert loop[b][loop[g][y]] != loop[g][loop[b][y]]
        check_chain(table, list(zip(queries, witnesses, strict=True)), reference)
        winners = [0] * reference
        for x, y in product(range(n), repeat=2):
            record = x, y, table[x][y]
            first = next(
                (
                    j
                    for j, q in enumerate(queries)
                    if all(a != b for a, b in zip(q, record, strict=True))
                ),
                None,
            )
            if first is not None:
                winners[first] += 1
        assert all(winners)
        results.append(
            {
                "id": case["id"],
                "group": case["group"],
                "order": n,
                "direct_exact": case["direct_exact"],
                "capacity": reference,
                "noncommuting_pair": comm,
                "nonassociativity_triple": assoc,
                "original_records_checked": n * n,
                "winner_counts": winners,
                "answer": raw,
            }
        )
    return {"results": results}


def main():
    if sys.argv[1:] == ["exact"]:
        print(json.dumps(exact(json.load(sys.stdin))))
        return
    action, path, *candidate = sys.argv[1:]
    output = Path(path)
    if action == "generate":
        with output.open("x") as stream:
            json.dump(generate(), stream, indent=2)
            stream.write("\n")
        return

    def run(table, *, reject=False):
        result = subprocess.run(
            candidate,
            input=json.dumps({"table": table}),
            text=True,
            capture_output=True,
            timeout=10,
        )
        if reject:
            assert result.returncode != 0 and "ValueError" in result.stderr
            assert not result.stdout.strip()
            return
        result.check_returncode()
        return json.loads(result.stdout)

    assert action == "verify" and candidate
    report = verify(json.loads(output.read_bytes()), run)
    malformed = abelian(6)
    malformed[0][0] = malformed[0][1]
    run(abelian(5), reject=True)
    run(malformed, reject=True)
    report["guard_refusals"] = ["order-five", "duplicate-Latin-entry"]
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
