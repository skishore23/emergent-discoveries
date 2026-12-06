"""Public development measurements for complete optimal repair."""
from collections import Counter
from functools import cache
from random import Random
from time import perf_counter_ns
import json

import z3

from calibration import instance, periods
from repair import character_bound, greedy_partition, lift, order_dp, replay, solve


def cyclic_bound(lengths, order, t):
    return sum((t*x % order) or order for x in lengths)//order


def verify(channels, order, result):
    cycles = periods(channels)
    replay(channels, order, result["swaps"])
    lengths = list(map(len, cycles))
    groups = result["groups"]
    assert sorted(i for group in groups for i in group) == list(range(len(cycles)))
    assert all(group and sum(lengths[i] for i in group) % order == 0 for group in groups)
    if result["kind"] == "character":
        from math import gcd
        assert gcd(result["multiplier"], order) == 1
        bound = cyclic_bound(lengths, order, result["multiplier"])
    else:
        bound = len(order_dp(lengths, order)[0])
    assert len(groups) == bound
    assert len(result["swaps"]) == len(cycles) + sum(lengths)//order - 2*bound


@cache
def prepare_atoms(order, keys, caps):
    zero_atoms = []
    counts = [0]*len(keys)

    def visit(start, total, reachable):
        if total and total % order == 0:
            zero_atoms.append(tuple(counts))
            return
        # A new proper zero-sum subset would make this pattern reducible.
        for i in range(start, len(keys)):
            r = keys[i]
            if counts[i] == caps[i] or (reachable >> (order-r)) & 1 and len(reachable_bits(reachable)) > 1:
                # Closing the full pattern is allowed.
                if counts[i] == caps[i] or (total+r) % order:
                    continue
            counts[i] += 1
            extended = (reachable << r) | (reachable >> (order-r))
            visit(i, total+r, (reachable | extended) & ((1 << order)-1))
            counts[i] -= 1

    visit(0, 0, 1)
    return sorted(set(zero_atoms))


def reachable_bits(value):
    return range(value.bit_count())


def atom_control(channels, order):
    cycles = periods(channels)
    lengths = list(map(len, cycles))
    buckets = {}
    for i, x in enumerate(lengths):
        buckets.setdefault(x % order, []).append(i)
    groups = [[i] for i in buckets.pop(0, [])]
    keys = tuple(sorted(buckets))
    caps = tuple(len(buckets[r]) for r in keys)
    if not keys:
        return len(groups), 0
    atoms = prepare_atoms(order, keys, caps)
    counts = [z3.Int(f"atom_{i}") for i in range(len(atoms))]
    objective = z3.Sum(counts)
    solver = z3.Solver()
    solver.add(*(x >= 0 for x in counts))
    for i, cap in enumerate(caps):
        solver.add(z3.Sum([v*p[i] for v, p in zip(counts, atoms) if p[i]]) == cap)
    upper = min(sum(caps)//2,
                cyclic_bound(lengths, order, 1)-len(groups),
                cyclic_bound(lengths, order, order-1)-len(groups))
    for target in range(upper, -1, -1):
        if solver.check(objective >= target) == z3.sat:
            break
    assert target >= 0
    model = solver.model()
    for atom, var in zip(atoms, counts):
        for _ in range(model.eval(var).as_long()):
            groups.append([buckets[r].pop() for r, k in zip(keys, atom) for _ in range(k)])
    assert not any(buckets.values())
    swaps = lift(cycles, groups, order)
    replay(channels, order, swaps)
    assert len(swaps) == len(cycles) + sum(lengths)//order - 2*len(groups)
    return len(groups), len(atoms)


def cases():
    rng = Random(231)
    for order, repeat in ((13, 2), (17, 2), (19, 3)):
        for _ in range(500):
            t = rng.randrange(2, order-1)
            chunks = []
            for size in (3, 4, 4):
                cuts = [0] + sorted(rng.sample(range(1, order), size-1)) + [order]
                chunks += [v-u for u, v in zip(cuts, cuts[1:])]
            lengths = [x*pow(t, -1, order)%order for x in chunks]*repeat
            lengths = [x if x >= 2 else x+order for x in lengths]
            bound, multiplier = character_bound(lengths, order)
            groups, _ = greedy_partition(lengths, order, multiplier)
            counts = Counter(x%order for x in lengths)
            pairs = sum(min(counts[r], counts[order-r]) for r in counts if 2*r < order)
            cardinality = pairs + (len(lengths)-2*pairs)//3
            if (groups and len(groups) == bound < min(cardinality,
                    cyclic_bound(lengths, order, 1), cyclic_bound(lengths, order, order-1))
                    and len(counts) <= 9):
                yield order, lengths
                break


def timed(call):
    start = perf_counter_ns()
    result = call()
    return result, (perf_counter_ns()-start)//1000


def main():
    for order, lengths in cases():
        channels = instance(lengths)
        def candidate():
            result = solve(channels, order)
            verify(channels, order, result)
            return result

        def ordinary():
            cycles = periods(channels)
            groups, states = order_dp(list(map(len, cycles)), order)
            swaps = lift(cycles, groups, order)
            replay(channels, order, swaps)
            return len(groups), states

        res, fast = timed(candidate)
        (count, states), dp = timed(ordinary)
        (atom_count, atoms), cold = timed(lambda: atom_control(channels, order))
        (_, _), warm = timed(lambda: atom_control(channels, order))
        assert len(res["groups"]) == count == atom_count
        print(json.dumps({"order": order, "lengths": lengths,
                          "stations": sum(lengths), "optimal_swaps": len(res["swaps"]),
                          "proven_groups": count, "multiplier": res["multiplier"],
                          "candidate_work": res["search_work"],
                          "dp_states": states, "atom_variables": atoms,
                          "candidate_verify_us": fast, "dp_replay_us": dp,
                          "atom_cold_replay_us": cold, "atom_warm_replay_us": warm}))


if __name__ == "__main__":
    main()
