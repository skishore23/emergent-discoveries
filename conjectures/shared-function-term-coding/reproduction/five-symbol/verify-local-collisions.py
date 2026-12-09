"""Replay fixed shared-relay tables and decompose off-mark collisions."""

from collections import Counter, defaultdict
from itertools import combinations, product
import json
from pathlib import Path


def output_pattern(word):
    a, b, c, d = word
    if (a, b) == (c, d) or (a, c) == (b, d):
        return "marked"
    walls = sum((a == b, c == d, a == c, b == d))
    return ("no_wall", "one_wall", "two_walls")[walls]


def components(edges):
    neighbors = defaultdict(set)
    for rows, columns in edges:
        neighbors[rows].add(columns)
        neighbors[columns].add(rows)
    count = 0
    while neighbors:
        count += 1
        pending = [next(iter(neighbors))]
        while pending:
            pending.extend(neighbors.pop(pending.pop(), ()))
    return count


def reversal_counts(table):
    reversals = 0
    intercalates = 0
    for y, w in combinations(range(len(table)), 2):
        signatures = {(row[y], row[w]) for row in table}
        overlap = {(a, b) for a, b in signatures if (b, a) in signatures}
        nonfixed = sum(a != b for a, b in overlap)
        assert nonfixed % 2 == 0
        intercalates += nonfixed // 2
        reversals += len(overlap) * (len(overlap) - 1)
    return reversals, intercalates


def relay_fibers(table):
    fibers = defaultdict(list)
    for x, z, y, w in product(range(len(table)), repeat=4):
        word = (table[x][y], table[x][w], table[z][y], table[z][w])
        fibers[word].append((x, z, y, w))
    return fibers


def account(table):
    n = len(table)
    labels = range(n)
    fibers = relay_fibers(table)

    row_pairs = combinations(table, 2)
    column_pairs = combinations(zip(*table), 2)
    mark_free_by_agreement = all(
        sum(a == b for a, b in zip(first, second)) < 2
        for pairs in (row_pairs, column_pairs) for first, second in pairs
    )

    counts = {name: Counter() for name in ("marked", "no_wall", "one_wall", "two_walls")}
    single_wall_directions = Counter()
    graph = Counter()
    marked_wall_incidences = 0
    for word, inputs in fibers.items():
        pattern = output_pattern(word)
        counts[pattern].update(images=1, inputs=len(inputs), singletons=int(len(inputs) == 1))
        if pattern == "marked":
            interior = sum(x != z and y != w for x, z, y, w in inputs)
            counts[pattern]["distinct_index_inputs"] += interior
            a, b, c, d = word
            marked_wall_incidences += interior * sum((a == b, c == d, a == c, b == d))
            continue
        if pattern == "one_wall":
            a, b, c, d = word
            direction = "horizontal" if a == b or c == d else "vertical"
            single_wall_directions[direction] += 1

        edges = [
            (("r", min(x, z), max(x, z)), ("c", min(y, w), max(y, w)))
            for x, z, y, w in inputs
        ]
        row_degrees = Counter(rows for rows, _ in edges)
        column_degrees = Counter(columns for _, columns in edges)
        row_excess = len(edges) - len(row_degrees)
        column_excess = len(edges) - len(column_degrees)
        component_count = components(edges)
        cycle_rank = row_excess + column_excess - len(edges) + component_count
        assert cycle_rank >= 0
        assert len(inputs) - 1 == row_excess + column_excess - cycle_rank + component_count - 1
        graph.update(row_pair_clashes=row_excess, column_pair_clashes=column_excess,
                     cycle_rank=cycle_rank, disconnected_excess=component_count - 1,
                     parallel_pairs=sum(count == 2 for count in Counter(edges).values()))
        if mark_free_by_agreement:
            assert max(row_degrees.values()) <= 2 and max(column_degrees.values()) <= 2

    mark_free = counts["marked"]["distinct_index_inputs"] == 0
    assert mark_free_by_agreement == mark_free
    # Count the rectangles with three equal entries by starting at their common corner.
    corner_completions = Counter(
        (table[x][y], table[z][w])
        for x, y, z, w in product(labels, repeat=4)
        if x != z and y != w and table[x][y] == table[x][w] == table[z][y] != table[z][w]
    )
    assert counts["two_walls"]["images"] == 4 * len(corner_completions)
    assert counts["two_walls"]["inputs"] == 4 * sum(corner_completions.values())
    repeats = 2 * sum(
        first == second for orientation in (table, zip(*table))
        for line in orientation for first, second in combinations(line, 2)
    )
    corner_count = sum(corner_completions.values())
    assert counts["one_wall"]["inputs"] == 2 * (n - 1) * repeats - 8 * corner_count - marked_wall_incidences
    terms = {
        "wall_capacity_deficit": 4 * n * (n - 1) ** 2,
        "single_wall_incidence_credit": -2 * (n - 1) * repeats,
        "corner_wall_incidence_cost": 8 * corner_count,
        "corner_image_credit": -4 * len(corner_completions),
        "marked_wall_incidence_cost": marked_wall_incidences,
        "single_wall_excess": counts["one_wall"]["inputs"] - counts["one_wall"]["images"],
        "marked_holes": 2 * n**2 - n - counts["marked"]["images"],
        "no_wall_holes": n * (n - 1) * (n**2 - 3 * n + 3) - counts["no_wall"]["images"],
    }
    assert n**4 - len(fibers) == sum(terms.values())
    if mark_free:
        column_clashes, intercalates = reversal_counts(table)
        row_clashes, transpose_intercalates = reversal_counts(tuple(zip(*table)))
        assert intercalates == transpose_intercalates
        assert row_clashes == graph["row_pair_clashes"]
        assert column_clashes == graph["column_pair_clashes"]
        assert 2 * intercalates == graph["parallel_pairs"]
        excess = sum(count["inputs"] - count["images"] for name, count in counts.items() if name != "marked")
        assert 4 * excess >= 3 * (row_clashes + column_clashes) - 4 * intercalates
        graph["intercalates"] = intercalates

    return {"image": len(fibers), "largest_fiber": max(map(len, fibers.values())),
            "mark_free": mark_free, "pattern_counts": counts, "collision_graph": graph,
            "single_wall_directions": single_wall_directions, "ordered_local_repeats": repeats,
            "deficit_terms": terms,
            "corner_completions": [list(pair) + [count] for pair, count in sorted(corner_completions.items())]}


def one_cell_edits(table):
    n = len(table)
    original = set(relay_fibers(table))
    scores = []
    best = None
    for row, column in product(range(n), repeat=2):
        cell = []
        old_color = table[row][column]
        for color in range(n):
            if color == old_color:
                continue
            edited = [list(line) for line in table]
            edited[row][column] = color
            # The other copy of the new color in this row remains in the table.
            assert edited[row].count(color) == 2
            new_image = set(relay_fibers(edited))
            transposed_image = set(relay_fibers(tuple(zip(*edited))))
            assert transposed_image == {(a, c, b, d) for a, b, c, d in new_image}
            cell.append(len(new_image))
            if best is None or len(new_image) > best["image"]:
                gained, lost = new_image - original, original - new_image
                best = {
                    "image": len(new_image), "row": row, "column": column,
                    "old_color": old_color, "new_color": color,
                    "gained": Counter(map(output_pattern, gained)),
                    "lost": Counter(map(output_pattern, lost)),
                    "table": ["".join(map(str, line)) for line in edited],
                }
        scores.append(" ".join(map(str, cell)))
    assert sum(len(cell.split()) for cell in scores) == n**2 * (n - 1)
    return {"best": best, "scores_by_cell_in_row_major_order": scores}


def main():
    path = Path(__file__).with_name("five-witness.txt")
    results = {}
    tables = {}
    for line in path.read_text().splitlines():
        name, claimed, *fields = line.split()
        table = tuple(tuple(map(int, row)) for row in fields[:5])
        tables[name] = table
        results[name] = account(table)
        assert results[name]["image"] == int(claimed)
    assert results["witness"]["mark_free"]
    assert results["witness"]["image"] - results["permutation-rows"]["image"] == 34
    # These two optimum witnesses are relabelings of one another.
    affine = tables["invertible-affine"]
    colors = (1, 0, 2, 4, 3)
    assert tables["permutation-rows"] == tuple(
        tuple(colors[affine[x][y]] for y in (0, 1, 4, 2, 3)) for x in (2, 3, 0, 1, 4)
    )
    interventions = {name: one_cell_edits(tables[name]) for name in ("invertible-affine", "permutation-rows")}
    assert all(result["best"]["image"] == 367 for result in interventions.values())
    print(json.dumps({"tables": results, "single_cell_edits": interventions}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
