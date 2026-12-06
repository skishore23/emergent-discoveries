"""Native reference semantics for frozen independent observability fixtures."""

from itertools import combinations
from math import inf


def terminals(tree):
    if type(tree) is int:
        return (tree,)
    left, right = tree
    return terminals(left) + terminals(right)


def terminal_cut(tree, selected):
    """Solve the original cut via two exact conditional costs per vertex."""

    def costs(node):
        if type(node) is int:
            return (inf, 0) if node in selected else (0, inf)
        left, right = node
        a, b = costs(left)
        c, d = costs(right)
        return min(a, b + 1) + min(c, d + 1), min(a + 1, b) + min(c + 1, d)

    return min(costs(tree))


def circuit_output(selected, labels, coefficients, modulus, accept):
    return int(
        sum(coef for label, coef in zip(labels, coefficients, strict=True) if label in selected)
        % modulus
        in accept
    )


def native_problem(group, row):
    if group == "tree_base_change":
        left, right = row["left"], row["right"]
        ids = tuple(sorted(terminals(left)))
        assert ids == tuple(sorted(terminals(right)))

        def observe(query):
            return terminal_cut(left, query), terminal_cut(right, query)

    else:
        assert group == "circuit_transfer"
        ids, modulus = row["ids"], row["modulus"]

        def observe(query):
            return tuple(
                circuit_output(query, ids, row[f"{side}_coeff"], modulus, row[f"{side}_accept"])
                for side in ("left", "right")
            )

    assert len(ids) == len(set(ids))
    return ids, observe


def minimum_by_native_enumeration(ids, observe):
    checked = 0
    for size in range(len(ids) + 1):
        for labels in combinations(ids, size):
            first, second = observe(set(labels))
            checked += 1
            if first != second:
                return {
                    "cost": size,
                    "witness": list(labels),
                    "values": [first, second],
                    "native_queries": checked,
                }
    return {"cost": None, "witness": None, "values": None, "native_queries": checked}
