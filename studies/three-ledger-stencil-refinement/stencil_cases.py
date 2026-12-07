"""Prospective sparse stencils from independent recurrence and signed equation groups."""

from random import Random


def dyadic(size):
    rows = [[0] * size for _ in range(size)]
    for index in range(size):
        rows[index][index] = 2
        if index + 1 < size:
            rows[index][index + 1] = -1
    return rows, [0] * (size - 1) + [1]


def digit(value):
    digits = bin(value)[3:]
    n = len(digits) + 1
    rows = [[0] * n for _ in range(n)]
    for i, bit in enumerate(digits):
        rows[i][i] += 2
        rows[i][0] += int(bit)
        rows[i][i + 1] -= 1
    rows[-1][-1] = 1
    return rows, [0] * (n - 1) + [1]


def grouped(seed):
    rng = Random(seed)
    scenarios = []

    def add(name, group, matrix, rhs, scales, factor=None, expected_refusal=False,
            real_feasible=True, unique=True):
        order = list(range(len(matrix)))
        rng.shuffle(order)
        matrix = [matrix[i] for i in order]
        rhs = [rhs[i] for i in order]
        if matrix:
            coordinates = list(range(len(matrix[0])))
            rng.shuffle(coordinates)
            matrix = [[row[i] for i in coordinates] for row in matrix]
        scenarios.append({"id": name, "group": group, "matrix": matrix, "rhs": rhs,
                          "scales": sorted(set(scales)), "factor": factor,
                          "compile_refusal": expected_refusal,
                          "real_feasible": real_feasible, "unique": unique})

    for length in (1, 3, 5, 8, 13):
        matrix, rhs = dyadic(length)
        d = 1 << length
        scales = [1, d - 1, d, d + 1, 2 * d]
        if length == 13:
            scales.extend([(1 << 95), (1 << 95) + 1])
        add(f"dyadic-chain-{length}", "dyadic-refinement", matrix, rhs, scales, factor=d)
    for d in (3, 7, 13, 29, 73, 257, 1021):
        matrix, rhs = digit(d)
        add(f"ordinary-binary-digit-{d}", "arbitrary-ordered-divisors", matrix, rhs,
            [1, d - 1, d, d + 1, 2 * d], factor=d)
    add("all-signs-unoccupied-bin-reserve", "signed-compiler", [[2], [-2]], [1, -1], [1, 2, 3, 4], 2)
    add("three-coordinates-signed-chain", "signed-compiler", [[2, -3, 1], [0, 1, 1]],
        [0, 1], [1, 2, 3, 4, 7], unique=False)
    add("nonunique-even-required", "nonunique-fibers", [[2, 2]], [1], [1, 2, 3, 4, 9], unique=False)
    add("native-inactive-coordinate", "nonunique-fibers", [[1, 0, 0], [0, 0, 0]],
        [1, 0], [1, 2, 6], unique=False)
    add("degenerate-one", "signed-compiler", [[1]], [1], [1, 2, 3], 1)
    add("inside-quota-conflict", "outside-real-feasibility", [[1], [1]], [0, 1], [1, 2, 3, 4],
        real_feasible=False, unique=False)
    add("out-of-range-bin", "refused-impossible-row", [[1, -1]], [2], [1, 2],
        expected_refusal=True, real_feasible=False, unique=False)
    add("contradictory-empty-row", "refused-impossible-row", [[0, 0]], [1], [1, 2],
        expected_refusal=True, real_feasible=False, unique=False)
    return scenarios



def original_stencil(matrix, rhs):
    """Materialize the held-out original cells independently of the candidate compiler."""
    n = len(matrix[0])
    source = {axis: {} for axis in ("rows", "columns", "bins", "cells")}
    groups, mirror = {}, {}
    for variable in range(n):
        pos = sum(max(0, row[variable]) for row in matrix)
        neg = sum(max(0, -row[variable]) for row in matrix)
        width = max(2, pos, neg)
        if (pos, neg) == (width, width):
            width += 1
        for side in ("P", "Q"):
            for index in range(width):
                source["rows"][f"row-{side}-{variable}-{index}"] = 1
                source["columns"][f"col-{side}-{variable}-{index}"] = 1
                for sign, column in ((0, index), (1, (index - 1) % width)):
                    name = f"original-{side}-{variable}-{index}-{sign}"
                    source["cells"][name] = [f"row-{side}-{variable}-{index}", f"col-{side}-{variable}-{column}", None]
                    if side == "P":
                        groups.setdefault((variable, sign), []).append(name)
                        mirror[name] = f"original-Q-{variable}-{index}-{sign}"

    def use(bin_name, quota, elements):
        source["bins"][bin_name] = quota
        for cell in elements:
            source["cells"][cell][2] = bin_name

    for index, (row, value) in enumerate(zip(matrix, rhs)):
        cells = []
        rhs_shift = 0
        for variable, coefficient in enumerate(row):
            if coefficient < 0:
                rhs_shift -= coefficient
            names = groups[variable, int(coefficient < 0)]
            cells.extend(names.pop(0) for _ in range(abs(coefficient)))
        if cells:
            use(f"constraint-{index}", value + rhs_shift, cells)
            use(f"constraint-complement-{index}", len(cells) - value - rhs_shift, [mirror[name] for name in cells])
    for names in groups.values():
        for name in names:
            use(f"pair-{name}", 1, [name, mirror[name]])
    return source


def worker_packet(cases):
    groups = {}
    for case in cases:
        if case["compile_refusal"]:
            continue
        source = original_stencil(case["matrix"], case["rhs"])
        row = {"id": case["id"], "stencil": source, "scales": case["scales"]}
        if case["factor"] is not None:
            row["factor"] = case["factor"]
            row["feasible"] = [q % case["factor"] == 0 for q in case["scales"]]
        if case["real_feasible"]:
            row["pair_feasible"] = [True, True, True]
        groups.setdefault(case["group"], []).append(row)
    groups["degree-guard"] = [{"id": "native-degree-one-guard", "stencil":
          {"rows": {"row": 1}, "columns": {"col": 1}, "bins": {"bin": 1}, "cells": {"only": ["row", "col", "bin"]}},
          "scales": [1, 5], "feasible": [True, True], "factor": 1, "pair_feasible": [True, True, True]}]
    return {"groups": [{"id": label, "cases": rows} for label, rows in groups.items()]}


if __name__ == "__main__":
    from pathlib import Path
    import json
    import sys

    seed, output, researcher = sys.argv[1:]
    cases = grouped(int(seed))
    Path(output).write_text(json.dumps(cases, sort_keys=True, indent=2) + "\n")
    Path(researcher).write_text(json.dumps(worker_packet(cases), sort_keys=True, indent=2) + "\n")
