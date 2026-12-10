"""Verify the two-row symmetry cover and the original five-symbol witness."""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path


def verify_prefix_count(n):
    palette = tuple(permutations(range(n)))
    all_signatures = combinations_with_replacement(range(n*n), n)
    covered = set()
    representatives = []
    for multiset in all_signatures:
        if multiset in covered:
            continue
        orbit = set()
        for rename in palette:
            for reverse in (False, True):
                mapped = []
                for signature in multiset:
                    a, b = divmod(signature, n)
                    if reverse:
                        a, b = b, a
                    mapped.append(rename[a]*n + rename[b])
                orbit.add(tuple(sorted(mapped)))
        representatives.append(min(
            tuple(signature // n for signature in block) +
            tuple(signature % n for signature in block)
            for block in orbit
        ))
        assert not orbit.intersection(covered)
        covered.update(orbit)
    return len(representatives), len(covered)


def witness_counts(rows):
    n = len(rows)
    inputs = product(range(n), repeat=4)
    fibers = Counter(
        (rows[x][y], rows[x][w], rows[z][y], rows[z][w])
        for x, z, y, w in inputs
    )
    marked = sum((a, b) == (c, d) or (a, c) == (b, d) for a, b, c, d in fibers)
    unmarked = Counter()
    for a, b, c, d in fibers:
        if (a, b) != (c, d) and (a, c) != (b, d):
            unmarked[sum((a == b, c == d, a == c, b == d))] += 1
    assert unmarked == {0: 152, 1: 160, 2: 44}
    assert all(
        not ((a == c and b == d) or (a == b and c == d))
        for x, z in permutations(range(n), 2)
        for y, w in permutations(range(n), 2)
        for a, b, c, d in [(rows[x][y], rows[x][w], rows[z][y], rows[z][w])]
    )
    return len(fibers), marked, sum(size == 1 for size in fibers.values()), max(fibers.values())


def main():
    directory = Path(__file__).resolve().parent
    assert verify_prefix_count(4) == (124, 3876)
    assert verify_prefix_count(5) == (720, 118755)
    receipt = (directory / "relay-final.txt").read_text().splitlines()
    assert receipt[0].startswith("5 403 exact infeasible 720/720 ")
    assert receipt[1].startswith("5 402 exact infeasible 720/720 ")
    answer = receipt[2].split()
    assert answer[:4] == ["5", "401", "exact", "survived"]
    assert answer[7] == "401"
    stats = witness_counts(answer[8:])
    assert stats == (401, 45, 316, 14)
    slow = (directory / "relay-extension.txt").read_text().splitlines()
    assert any(line.startswith("5 403 relaxed infeasible 720/720 ") for line in slow)
    print("Two-row orbit cover: 124/3876 at four symbols and 720/118755 at five.")
    print("401 witness: 401 images, 45 marked images, 316 singletons, largest fiber 14.")
    print("Distinct-index images: 152 with no equal adjacent entries, 160 with one equality, 44 with three equal entries.")


if __name__ == "__main__":
    main()
