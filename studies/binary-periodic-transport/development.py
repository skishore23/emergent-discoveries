"""Enumerate original named bijections, without cycle decomposition."""

from itertools import permutations, product
import json


def explicit_tables(word_counts, periods):
    tables = [[[0, 0], [0, 0]] for _ in range(periods)]
    for word, count in word_counts:
        for index, source in enumerate(word):
            tables[index % periods][source][word[(index + 1) % len(word)]] += count
    return tables


def exact_named(tables):
    states = [tuple(state for state, row in enumerate(table) for _ in range(sum(row)))
              for table in tables]
    total = len(states[0])
    if total > 6:
        raise ValueError("named exhaustive bound")
    all_permutations = list(permutations(range(total)))
    current = {tuple(range(total)): []}
    pair_checks = 0
    for index, table in enumerate(tables):
        source, target = states[index], states[(index + 1) % len(states)]
        admitted = []
        for wiring in all_permutations:
            induced = [[0, 0], [0, 0]]
            for left, right in enumerate(wiring):
                induced[source[left]][target[right]] += 1
            if induced == table:
                admitted.append(wiring)
        pair_checks += len(current) * len(admitted)
        if pair_checks > 2_000_000:
            raise ValueError("composition work bound")
        following = {}
        for permutation, ancestry in current.items():
            for wiring in admitted:
                image = tuple(wiring[slot] for slot in permutation)
                if image not in following:
                    following[image] = [*ancestry, wiring]
        current = following
    witness = max(current, key=lambda perm: sum(slot == target for slot, target in enumerate(perm)))
    return {"optimal_fixed": sum(slot == target for slot, target in enumerate(witness)),
            "witness": current[witness], "return_permutation": witness,
            "distinct_reachable_returns": len(current), "composition_steps": pair_checks}


def direct_odd_obstructions(tables):
    count = len(tables)
    bounds = [(sum(tables[index][s][s ^ bit ^ 1] for index, bit in enumerate(word) for s in (0, 1)), word)
              for word in product((0, 1), repeat=count) if sum(word) % 2]
    return min(bounds)


if __name__ == "__main__":
    examples = [
        ("visible-quantity-six", [[[3, 0], [0, 3]], [[3, 0], [0, 3]], [[1, 2], [2, 1]]], 2),
        ("two-distinct-odd-words", explicit_tables([((0, 1, 1, 1, 0, 0), 1), ((0, 0, 1, 1, 1, 0), 1)], 3), 4),
        ("three-mismatch-exchange", explicit_tables([((0, 1, 0, 1, 0, 1), 2), ((0, 0, 0), 1)], 3), 3),
        ("asymmetric-zero-route", explicit_tables([((0, 0, 0, 0), 2), ((1, 1, 1, 1), 1)], 4), 3),
        ("empty", [[[0, 0], [0, 0]]] * 3, 0),
    ]
    checked = []
    for name, tables, expected in examples:
        native = exact_named(tables)
        bound, word = direct_odd_obstructions(tables)
        total = sum(sum(row) for row in tables[0])
        assert native["optimal_fixed"] == min(total, bound) == expected
        checked.append({"name": name, "tables": tables, "odd_bound": bound, "odd_word": word, **native})
    print(json.dumps(checked, indent=2))
