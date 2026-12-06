"""Binary Fitch forcing witnesses and exact Fibonacci interpolation."""
from fractions import Fraction

SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)))


def fibonacci(index):
    previous, current = 0, 1
    for _ in range(index):
        previous, current = current, previous + current
    return previous


def bounds(n):
    lower = 1 << (n.bit_length() - 1)
    k = lower.bit_length() - 1
    t = Fraction(n - lower, lower)
    return tuple((1 - t) * fibonacci(i) + t * fibonacci(i + 1)
                 for i in (k + 2, k + 1))


def forcing(tree):
    """Return strict and inclusive minimum support sets on named leaves."""
    seen = set()

    def visit(node):
        if type(node) is int and node >= 0 and node not in seen:
            seen.add(node)
            leaf = frozenset({node})
            return leaf, leaf
        if not isinstance(node, (tuple, list)) or len(node) != 2:
            raise ValueError("expected a full binary tree with unique nonnegative leaf IDs")
        a, b = visit(node[0])
        x, y = visit(node[1])
        return min((a | y, x | b), key=len), min((a, x, b | y), key=len)

    return visit(tree)


def quartet_support(branches):
    if len(branches) != 4:
        raise ValueError("expected four branches")
    states = [forcing(branch) for branch in branches]

    def leaves(node):
        if type(node) is int:
            return [node]
        return leaves(node[0]) + leaves(node[1])

    ids = [leaf for branch in branches for leaf in leaves(branch)]
    if len(ids) != len(set(ids)):
        raise ValueError("overlapping branches")
    return min((states[i][0] | states[j][0]
                for split in SPLITS for i, j in split), key=len)
