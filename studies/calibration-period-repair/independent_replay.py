"""Independent native replay and exact controls for the ADR-306 repair task."""

import json
import sys
from collections import Counter, deque
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path


def cycles_of(permutation):
    unseen = set(range(len(permutation)))
    cycles = []
    for start in range(len(permutation)):
        if start not in unseen:
            continue
        chain = []
        current = start
        while current in unseen:
            unseen.remove(current)
            chain.append(current)
            current = permutation[current]
        assert current == start
        cycles.append(chain)
    return cycles


def relative(a, b):
    inverse = [None] * len(a)
    for i, x in enumerate(a):
        inverse[x] = i
    return tuple(inverse[x] for x in b)


def native_check(channels, period, result):
    a, b = channels
    n = len(a)
    fixed = list(b)
    assert all(len(c) > 1 for c in cycles_of(relative(a, b)))
    for x, y in result["swaps"]:
        assert type(x) is type(y) is int and 0 <= x < n and 0 <= y < n and x != y
        fixed[x], fixed[y] = fixed[y], fixed[x]
    assert fixed == result["repaired_channel"]
    assert all(len(c) == period for c in cycles_of(relative(a, fixed)))
    cal = result["calibration"]
    modulus = cal["modulus"]
    assert type(modulus) is int and modulus > 0
    offsets, xs, ys = (cal[key] for key in ("offsets", "columns", "symbols"))
    for values, size in ((offsets, 2), (xs, n), (ys, n)):
        assert len(values) == len(set(values)) == size
        assert all(type(x) is int and 0 <= x < modulus for x in values)
    assert modulus // gcd(offsets[1] - offsets[0], modulus) == period
    for shift, readouts in zip(offsets, (a, fixed), strict=True):
        assert all((shift + xs[j] - ys[s]) % modulus == 0 for j, s in enumerate(readouts))


def exact_native(channels, period):
    initial = relative(*channels)
    queue = deque([(initial, 0)])
    seen = {initial}
    while queue:
        current, dist = queue.popleft()
        if all(len(c) == period for c in cycles_of(current)):
            return dist, len(seen)
        for x, y in combinations(range(len(current)), 2):
            next_ = list(current)
            next_[x], next_[y] = next_[y], next_[x]
            state = tuple(next_)
            if state not in seen:
                seen.add(state)
                queue.append((state, dist + 1))
    raise AssertionError("the target conjugacy class must exist")


def exact_station_count(lengths, stride, z3):
    histogram = Counter(length % stride for length in lengths)
    fixed = histogram.pop(0, 0)
    for left in sorted(histogram):
        right = stride - left
        if left > right:
            continue
        count = histogram[left] // 2 if left == right else min(histogram[left], histogram[right])
        fixed += count
        histogram[left] -= count
        histogram[right] -= count
    residues = tuple(r for r, count in sorted(histogram.items()) if count)
    counts = tuple(histogram[r] for r in residues)
    if not residues:
        return fixed
    possible = prod(count + 1 for count in counts)
    assert possible <= 80_000, possible
    patterns = sorted(
        (
            parts
            for parts in product(*(range(count + 1) for count in counts))
            if any(parts) and sum(r * n for r, n in zip(residues, parts, strict=True)) % stride == 0
        ),
        key=sum,
    )
    atoms = []
    for pattern in patterns:
        if not any(all(x <= y for x, y in zip(atom, pattern, strict=True)) for atom in atoms):
            atoms.append(pattern)
    multiplicity = [z3.Int(f"reference_atom_{i}") for i in range(len(atoms))]
    solver = z3.Solver()
    solver.add(*(x >= 0 for x in multiplicity))
    for col, count in enumerate(counts):
        solver.add(z3.Sum([a[col] * x for a, x in zip(atoms, multiplicity, strict=True)]) == count)
    # Every remaining group needs three cycles since complement pairs are gone.
    for group_count in range(sum(counts) // 3, 0, -1):
        status = solver.check(z3.Sum(multiplicity) >= group_count)
        if status == z3.sat:
            return fixed + group_count
        assert status == z3.unsat
    raise AssertionError("nonempty zero-sum residual must pack")


def main():
    import solve_repair
    import verify_repair
    import z3

    mode, source, target = sys.argv[1:]
    cases = [
        (g, case) for g in json.loads(Path(source).read_text())["groups"] for case in g["cases"]
    ]
    with Path(target).open("x") as output:
        for group, case in cases:
            channels, period = case["channels"], case["order"]
            cycles = cycles_of(relative(*channels))
            groups = exact_station_count([len(c) for c in cycles], period, z3)
            optimum = len(cycles) + len(channels[0]) // period - 2 * groups
            native = (
                exact_native(channels, period) if group.get("stratum") == "small-native" else None
            )
            if native:
                assert native[0] == optimum
            record = {
                "id": case["id"],
                "group": group["id"],
                "stratum": case.get("stratum", group.get("stratum")),
                "stations": len(channels[0]),
                "optimum": optimum,
                "group_optimum": groups,
                "native_search": native,
            }
            if mode == "audit":
                answer = solve_repair.complete(channels, period)
                native_check(channels, period, answer)
                verify_repair.verify(channels, period, answer)
                assert len(answer["swaps"]) == optimum
                mutations = {}
                if answer["swaps"]:
                    altered = {**answer, "swaps": answer["swaps"][1:]}
                    try:
                        verify_repair.verify(channels, period, altered)
                    except (AssertionError, ValueError):
                        mutations["remove_swap"] = "rejected"
                    else:
                        raise AssertionError("removed native swap was accepted")
                bad_offsets = list(answer["calibration"]["offsets"])
                bad_offsets[1] = bad_offsets[0]
                try:
                    verify_repair.verify(
                        channels,
                        period,
                        {
                            **answer,
                            "calibration": {**answer["calibration"], "offsets": bad_offsets},
                        },
                    )
                except (AssertionError, ValueError):
                    mutations["collapse_offsets"] = "rejected"
                else:
                    raise AssertionError("invalid calibration was accepted")
                record.update({"candidate_answer": answer, "mutations": mutations})
            else:
                assert mode == "reference"
            output.write(json.dumps(record) + "\n")
            output.flush()


if __name__ == "__main__":
    main()
