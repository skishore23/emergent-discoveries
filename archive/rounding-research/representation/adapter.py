"""Isolated consumer of already-pinned anonymous factor proposals."""

from hashlib import sha256
from itertools import product
from pathlib import Path
from time import perf_counter, process_time
import json
import runpy

from fractions import Fraction as F
from independent import PhaseChecker
from native import rectangle_obstruction

HERE = Path(__file__).resolve().parent
SYNTH = HERE.parent / "rounding-synthesis"


def read_proposal(path, digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest
    return json.loads(raw)


def consume(data, proposal):
    rows = {frozenset(row) for row in proposal["support"]}
    checker = PhaseChecker(data)
    owners = set(checker.owners)
    profiles = {int(v): tuple(p) for v, p in proposal["profiles"].items()}
    assert set(profiles) == owners
    type_for = {(2, 3): "L", (0, 1): "R", (1, 2): "H", (0, 3): "P"}
    active = set().union(*rows)
    labels = {v: type_for[profiles[v]] for v in active if profiles[v] in type_for}
    if set(labels) != active or any(len(row) != 3 for row in rows):
        return None, {"refusal": "not three owner products", "support_sizes": sorted(set(map(len, rows)))}
    groups = []
    rendered = set()
    for g in sorted(v for v in active if labels[v] == "P"):
        touched = [row-{g} for row in rows if g in row]
        buckets = {k: set() for k in ("L", "R", "I", "O")}
        for pair in touched:
            left, right = sorted(pair, key=lambda v: {"L": 0, "H": 1, "R": 2, "P": 3}[labels[v]])
            types = labels[left], labels[right]
            if types not in (("L", "R"), ("L", "H"), ("H", "R")):
                return None, {"refusal": "incompatible endpoint profiles", "support": sorted(pair | {g})}
            buckets["I" if types[0] == "H" else "L"].add(left)
            buckets["O" if types[1] == "H" else "R"].add(right)
        for a, b in (("L", "R"), ("L", "O"), ("I", "R")):
            rendered.update(frozenset((g, u, v)) for u, v in product(buckets[a], buckets[b]))
            corner = rectangle_obstruction(rows, g, sorted(buckets[a]), sorted(buckets[b]))
            if corner:
                kept = {g, *corner[-1]}
                removed = owners - kept
                assignment = checker.solve(removed)
                assert assignment is not None and checker.validate(assignment, removed)
                return None, {"refusal": "non-Cartesian support", "corner": corner,
                              "retained": sorted(kept), "original_phase_witness": assignment}
        groups.append({"id": str(g), "mass": "1/3", "penalty": str(checker.prices[g]),
                       **{k: list(map(str, sorted(v))) for k, v in buckets.items()}})
    if rendered != rows:
        return None, {"refusal": "synthesizer schema row mismatch",
                      "extra": [sorted(r) for r in sorted(rendered - rows, key=sorted)],
                      "missing": [sorted(r) for r in sorted(rows - rendered, key=sorted)]}
    if not rows:
        return None, {"refusal": "empty support"}
    fixture = {"vertices": {str(v): {"role": labels[v], "mass": "1/3", "price": str(checker.prices[v])}
                            for v in sorted(active) if labels[v] != "P"}, "groups": groups}
    return fixture, None


def certify(output):
    start, cpu = perf_counter(), process_time()
    result = runpy.run_path(str(SYNTH / "synthesize.py"))["synthesize"]("products", True)
    generation = {"wall_s": perf_counter()-start, "cpu_s": process_time()-cpu}
    output.write_text(json.dumps(result, sort_keys=True) + "\n")
    start, cpu = perf_counter(), process_time()
    runpy.run_path(str(SYNTH / "verify.py"))["verify"](output)
    return result, generation, {"wall_s": perf_counter()-start, "cpu_s": process_time()-cpu}


def lift(data, fixture, certificate):
    apply = runpy.run_path(str(SYNTH / "apply.py"))["round_original"]
    out = apply(fixture, certificate["table"])
    checker = PhaseChecker(data)
    masses = {int(v): F(row["mass"]) for v, row in fixture["vertices"].items()}
    masses.update({int(g["id"]): F(g["mass"]) for g in fixture["groups"]})
    assert sum(F(row["weight"]) for row in out["distribution"]) == 1
    expected = F(0)
    marginal = dict.fromkeys(masses, F(0))
    lifted = []
    for row in out["distribution"]:
        removed = {int(v) for v in row["selected"] + row["missed_groups"]}
        assert len(removed) == len(row["selected"]) + len(row["missed_groups"])
        assignment = checker.solve(removed)
        assert assignment is not None and checker.validate(assignment, removed)
        cost = checker.charge(removed)
        assert cost == F(row["cost"]) and cost <= checker.cap
        probability = F(row["weight"])
        assert probability > 0
        expected += probability * cost
        for v in removed:
            marginal[v] += probability
        lifted.append({"deleted": sorted(removed), "charge": str(cost), "weight": str(probability),
                       "phases": assignment})
    assert all(marginal[v] <= F(4, 3)*mass for v, mass in masses.items())
    fractional = sum(mass * checker.prices[v] for v, mass in masses.items())
    assert expected <= F(4, 3)*fractional
    return {"original_atoms": lifted, "expected_charge": str(expected), "fractional_charge": str(fractional),
            "best_charge": out["best_cost"], "marginals": {v: str(m) for v, m in marginal.items()}}
