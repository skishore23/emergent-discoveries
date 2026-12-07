"""Check native names and scale spectra on the disclosed tariff example."""

from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import json

import z3


def feasible_native(source, q, zero=(), axes=("rows", "columns", "bins")):
    variables = {name: z3.Int(f"original_{index}") for index, name in enumerate(source["cells"])}
    solver = z3.Solver()
    solver.set(timeout=3500)
    solver.add(*(z3.And(0 <= value, value <= q) for value in variables.values()))
    for axis_number, axis in enumerate(("rows", "columns", "bins")):
        if axis in axes:
            for label, quota in source[axis].items():
                pool = [variables[name] for name, labels in source["cells"].items() if labels[axis_number] == label]
                solver.add(z3.Sum(pool) == quota * q)
    solver.add(*(variables[name] == 0 for name in zero))
    outcome = solver.check()
    if outcome == z3.unsat:
        return None
    assert outcome == z3.sat, solver.reason_unknown()
    model = solver.model()
    answer = {name: model.eval(value, model_completion=True).as_long() for name, value in variables.items()}
    verify_native(source, q, answer, zero, axes)
    return answer


def verify_native(source, q, answer, zero=(), axes=("rows", "columns", "bins")):
    assert set(answer) == set(source["cells"])
    assert all(type(amount) is int and 0 <= amount <= q for amount in answer.values())
    assert all(answer[name] == 0 for name in zero)
    for axis_number, axis in enumerate(("rows", "columns", "bins")):
        if axis in axes:
            totals = dict.fromkeys(source[axis], 0)
            for name, labels in source["cells"].items():
                totals[labels[axis_number]] += answer[name]
            assert totals == {label: q * quota for label, quota in source[axis].items()}


def basic_memberships(generators, limit):
    found = [False] * (limit + 1)
    found[0] = True
    for q in range(1, limit + 1):
        found[q] = any(q >= generator and found[q - generator] for generator in generators)
    return found


def run():
    source = Path(__file__).resolve().parents[3] / "cycle-25/nomination-01/independent/stencil_cases.py"
    spec = spec_from_file_location("earlier_native_generator", source)
    previous = module_from_spec(spec)
    spec.loader.exec_module(previous)
    # A deliberately different direct unary stencil instead of the new binary compiler.
    stencil = previous.original_stencil([[3, 5, 7]], [1])
    zero = ["original-P-0-0-0"]
    a, b = basic_memberships([3, 5, 7], 18), basic_memberships([5, 7], 18)
    controls = {}
    for q in range(1, 19):
        native = feasible_native(stencil, q)
        optimal = feasible_native(stencil, q, zero)
        assert [native is not None, optimal is not None] == [a[q], b[q]]
        controls[str(q)] = {"feasible": native is not None, "attains_fractional_optimum": optimal is not None}
    for pair in (("rows", "columns"), ("rows", "bins"), ("columns", "bins")):
        assert feasible_native(stencil, 1, axes=pair) is not None
    return {"native_check": "independent unary original stencil", "settings": controls,
            "native_cell_count": len(stencil["cells"]), "original_pair_witnesses": 3,
            "six_layer_counts": feasible_native(stencil, 6),
            "ten_layer_optimal_counts": feasible_native(stencil, 10, zero)}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
