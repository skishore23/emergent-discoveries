"""Check the subsets, translation and known binary witness without dependencies."""

from itertools import combinations


WORDS = range(16)
GENERATORS = (1, 2, 4, 8, 15)
ALL = (1 << 16) - 1


def bit(v):
    return 1 << v


def neighborhood(v):
    return sum(bit(v ^ generator) for generator in GENERATORS)


def recover(mask, sequence):
    for v in sequence:
        assert not mask & bit(v)
        assert neighborhood(v) & mask == neighborhood(v)
        mask |= bit(v)
    return mask


def closure(mask):
    while True:
        old = mask
        for v in WORDS:
            if neighborhood(v) & mask == neighborhood(v):
                mask |= bit(v)
        if mask == old:
            return mask


def binary_rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def main():
    a, b, k, u = 7918, 40952, 7912, 40958
    assert a & b == k and a | b == u
    assert bin(7910).count("1") == 9 and recover(7910, (3,)) == a
    translated = sum(bit(v ^ 15) for v in WORDS if b & bit(v))
    assert translated == recover(k | bit(0), (4, 8)) == 8185
    assert recover(u, (13, 14, 0)) == ALL
    rank = binary_rank(neighborhood(v) | bit(v) for v in WORDS)
    assert rank == 6
    covering_ten = sum(closure(sum(map(bit, vertices))) == ALL
                       for vertices in combinations(WORDS, 10))
    assert covering_ten == 0
    print("Verified two-set certificate and rank-six binary parity check.")
    print("None of the 8008 ten-vertex sets recovers the graph by local insertion.")


if __name__ == "__main__":
    main()
