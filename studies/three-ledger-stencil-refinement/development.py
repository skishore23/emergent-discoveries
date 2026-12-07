"""Exact native checks on a manually named 16-cell development stencil."""

from fractions import Fraction
from math import lcm
from pathlib import Path
import json

import z3


def bounded_native(stencil, scale, ledgers=(0, 1, 2), integer=True):
    kind = z3.Int if integer else z3.Real
    cells = stencil["cells"]
    variables = {row[0]: kind(f"native_cell_{index}") for index, row in enumerate(cells)}
    solver = z3.Solver()
    solver.set(timeout=3500)
    solver.add(*(z3.And(value >= 0, value <= scale) for value in variables.values()))
    for ledger in ledgers:
        groups = stencil["quotas"][ledger]
        for group, quota in groups.items():
            solver.add(z3.Sum([variables[row[0]] for row in cells if row[1 + ledger] == group]) == quota * scale)
    status = solver.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise AssertionError(f"exact original group feasibility was {status}")
    model = solver.model()
    if integer:
        return {key: model.eval(val, model_completion=True).as_long() for key, val in variables.items()}
    values = {key: model.eval(val, model_completion=True).as_fraction() for key, val in variables.items()}
    solver.add(z3.Or(*(val != z3.Q(values[key].numerator, values[key].denominator) for key, val in variables.items())))
    unique = solver.check()
    assert unique in (z3.sat, z3.unsat)
    return {"values": values, "unique": unique == z3.unsat}


def check_original(stencil, scale, witness, ledger_ids=(0, 1, 2)):
    assert set(witness) == {row[0] for row in stencil["cells"]}
    assert all(type(value) is int and 0 <= value <= scale for value in witness.values())
    for ledger in ledger_ids:
        for group, quota in stencil["quotas"][ledger].items():
            assert sum(witness[row[0]] for row in stencil["cells"] if row[ledger + 1] == group) == quota * scale


def manual_two_variable():
    material = {
        "a-p0": "equation-left", "a-p1": "equation-left", "b-n0": "equation-left",
        "A-p0": "complement-left", "A-p1": "complement-left", "B-n0": "complement-left",
        "b-p0": "equation-right", "b-p1": "equation-right",
        "B-p0": "complement-right", "B-p1": "complement-right",
        "a-n0": "unused-a0", "A-n0": "unused-a0", "a-n1": "unused-a1", "A-n1": "unused-a1",
        "b-n1": "unused-b1", "B-n1": "unused-b1",
    }
    cells = [(f"{tag}-{term}", f"{tag}-row-{u}", f"{tag}-col-{v}", material[f"{tag}-{term}"])
             for tag in "aAbB" for term, u, v in (("p0", 0, 0), ("p1", 1, 1), ("n0", 0, 1), ("n1", 1, 0))]
    quotas = [{row[1]: 1 for row in cells}, {row[2]: 1 for row in cells},
              {bin_name: (2 if bin_name == "complement-left" else 1) for bin_name in material.values()}]
    return {"cells": cells, "quotas": quotas}


def run():
    stencil = manual_two_variable()
    pair_controls = {}
    for first, second in ((0, 1), (0, 2), (1, 2)):
        checked = bounded_native(stencil, 1, (first, second))
        check_original(stencil, 1, checked, (first, second))
        pair_controls[f"{first},{second}"] = checked
    real = bounded_native(stencil, 1, integer=False)
    assert real["unique"] and real["values"]["a-p0"] == Fraction(1, 4) and real["values"]["b-p0"] == Fraction(1, 2)
    factor = lcm(*(value.denominator for value in real["values"].values()))
    assert factor == 4
    decisions = {}
    for scale in range(1, 9):
        witness = bounded_native(stencil, scale)
        assert (witness is not None) == (scale % factor == 0)
        if witness is not None:
            check_original(stencil, scale, witness)
        decisions[scale] = witness
    return {"manual_stencil": stencil, "one_layer_pair_witnesses": pair_controls,
            "native_unique_rational_vector": {key: str(value) for key, value in real["values"].items()},
            "factor": factor, "joint_decisions": decisions}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
