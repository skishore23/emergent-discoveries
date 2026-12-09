"""Check the reduced 223-token grid in its original phase and price semantics."""

from fractions import Fraction
import json

from fixtures import GRID, boundary
from independent import PhaseChecker
from native import compile_instance, prime_supports, project


def main():
    raw, ids = boundary()
    check = PhaseChecker(raw)
    owners, graph = compile_instance(raw)
    primes, _ = prime_supports(owners, project(owners, graph))
    universe = set(owners)
    assert len(raw["variables"]) == 223 and len(owners) == 15
    bits = {v: 1 << j for j, v in enumerate(owners)}
    all_masks = 1 << len(owners)
    bad = [sum(bits[v] for v in row) for row in primes]
    assert len(bad) == 29 and min(map(len, primes)) == 5
    assert all(check.solve(universe - row) is None for row in primes)
    allowed = {mask for mask in range(all_masks) if not any(mask & row == row for row in bad)}
    maximal = [mask for mask in allowed if all(mask | bit not in allowed for bit in bits.values()
                                              if not mask & bit)]
    assert len(maximal) == 144
    for mask in maximal:
        deleted = {v for v in owners if not mask & bits[v]}
        phases = check.solve(deleted)
        assert phases is not None and check.validate(phases, deleted)

    best = min(check.charge({v for v in owners if not mask & bits[v]}) for mask in maximal)
    assert best == 1
    source = json.loads(GRID.read_text())
    load = dict.fromkeys(owners, Fraction(0))
    dual = Fraction(0)
    for names, amount in source["dual"]:
        row = {ids[name] for name in names}
        weight = Fraction(amount)
        assert weight >= 0 and check.solve(universe-row) is None
        dual += weight
        for v in row:
            load[v] += weight
    assert all(load[v] <= check.prices[v] for v in owners)
    primal = sum(check.prices[v] for v in owners)/5
    assert dual == primal == Fraction(11, 15)
    print(f"{all_masks} original owner decisions by {len(bad)} invalid and {len(maximal)} valid extrema")
    print(f"Exact original integral {best}, fractional {primal}, gap {best/primal}")


if __name__ == "__main__":
    main()
