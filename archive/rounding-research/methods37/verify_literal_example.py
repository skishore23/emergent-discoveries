"""Independent literal verification of the first sharp point in the frozen catalogue."""

from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
import runpy

from verify_catalogue import ALL, BASE, CORE, coordinates, independent_supports

archive = Path(__file__).resolve().parents[1]
with redirect_stdout(StringIO()):
    build = runpy.run_path(str(archive / "methods35" / "check-admission.py"))["build"]

labels = ("s", "a", "b", "t", "unused-u", "unused-z", *CORE)
arcs = {(labels.index(a), labels.index(b)) for a, b in BASE}
size, literal, _ = build(len(CORE), arcs)
cores = tuple(labels.index(name) for name in CORE)
aux = set(range(size)) - set(cores)
rows, covers = independent_supports(0)
prices = tuple(map(Fraction, (2, 0, 2, 0, 1, 1, 2, 0, 1)))
cap = sum(prices)
masses = tuple(map(Fraction, ("0", "1/2", "0", "1", "1/2", "1/2", "0", "1", "1/2")))
candidate_cover = 0
minimum = cap + 1
for deletions in range(ALL + 1):
    deleted = coordinates(deletions)
    retained = set(range(size)) - {cores[i] for i in deleted}
    feasible = literal(retained) is not None
    assert feasible == (deletions in covers)
    if feasible:
        charge = sum(prices[i] for i in deleted)
        if charge < minimum:
            candidate_cover = deletions
            minimum = charge
    else:
        assert sum(masses[i] for i in coordinates(ALL ^ deletions)) >= 1

dual_supports = ((0, 4, 5), (0, 4, 8), (5, 6, 8))
assert all(row in rows and literal(aux | {cores[i] for i in row}) is None
           for row in dual_supports)
dual_weight = Fraction(1, 2)
assert all(sum(i in row for row in dual_supports) * dual_weight <= p
           for i, p in enumerate(prices))
# The lifted native supports use all auxiliaries, so each auxiliary has this load.
dual_total = len(dual_supports) * dual_weight
primal_total = sum(p * x for p, x in zip(prices, masses))
assert dual_total == primal_total == Fraction(3, 2) < cap + 1
assert minimum == 2
print("Original literal mask 0", size, "tokens,", ALL + 1, "retained-core decisions")
print("Minimum original charge", minimum, "deleting",
      ", ".join(CORE[i] for i in coordinates(candidate_cover)))
print("Exact fractional optimum", primal_total, "with three checked literal dual rows")
print("Each auxiliary price", cap + 1, "and each auxiliary dual load", dual_total)
