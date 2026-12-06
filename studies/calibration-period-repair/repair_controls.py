"""Stronger ordinary repair controls with paired preprocessing and warmed models."""
from collections import defaultdict
from functools import cache
from time import perf_counter_ns
import json
from repair_compare import cases, prepare_atoms, z3
from calibration import instance, periods
from repair import lift, order_dp, solve
from solve_repair import finish
from verify_repair import verify


def separate(lengths, order):
    buckets = defaultdict(list)
    for index, length in enumerate(lengths):
        buckets[length % order].append(index)
    fixed = [[i] for i in buckets.pop(0, [])]
    for residue in sorted(buckets):
        opposite = order-residue
        if residue > opposite:
            continue
        left, right = buckets[residue], buckets.get(opposite, [])
        pair_count = len(left)//2 if residue == opposite else min(len(left), len(right))
        for _ in range(pair_count):
            fixed.append([left.pop(), right.pop()])
    return fixed, {r: items for r, items in buckets.items() if items}


@cache
def model_for(order, residues, caps):
    atoms = prepare_atoms(order, residues, caps)
    variables = [z3.Int(f"count_{i}") for i in range(len(atoms))]
    integer = z3.Solver()
    integer.add(*(v >= 0 for v in variables))
    for axis, cap in enumerate(caps):
        integer.add(z3.Sum([p[axis]*v for p,v in zip(atoms, variables) if p[axis]]) == cap)
    dual = z3.Optimize()
    prices = [z3.Real(f"price_{i}") for i in range(len(caps))]
    dual.add(*(z3.Sum([p[i]*v for i,v in enumerate(prices) if p[i]]) >= 1 for p in atoms))
    dual.minimize(z3.Sum([n*v for n,v in zip(caps, prices)]))
    return atoms, variables, integer, dual, prices


def atom_groups(lengths, order, use_lp):
    fixed, residual = separate(lengths, order)
    if not residual:
        return fixed
    residues = tuple(sorted(residual))
    caps = tuple(len(residual[r]) for r in residues)
    atoms, variables, solver, dual, prices = model_for(order, residues, caps)
    mass = sum(r*n for r,n in zip(residues, caps))
    upper = min(sum(caps)//3, mass//order, sum(caps)-mass//order)
    if use_lp:
        assert dual.check() == z3.sat
        certificate = [dual.model().eval(v).as_fraction() for v in prices]
        assert all(sum(a*b for a,b in zip(p, certificate)) >= 1 for p in atoms)
        upper = min(upper, int(sum(a*b for a,b in zip(caps, certificate))))
    objective = z3.Sum(variables)
    for k in range(upper, -1, -1):
        status = solver.check(objective >= k)
        assert status != z3.unknown
        if status == z3.sat:
            break
    assert k >= 0
    model = solver.model()
    for pattern, variable in zip(atoms, variables):
        for _ in range(model.eval(variable).as_long()):
            fixed.append([residual[r].pop() for r,count in zip(residues, pattern)
                          for _ in range(count)])
    assert not any(residual.values())
    return fixed


def dp_groups(lengths, order):
    fixed, remaining = separate(lengths, order)
    indices = [i for items in remaining.values() for i in items]
    groups, state_count = order_dp([lengths[i] for i in indices], order)
    return fixed + [[indices[j] for j in group] for group in groups], state_count


def ordinary(channels, order, optimizer):
    cycles = periods(channels)
    lengths = list(map(len, cycles))
    groups = optimizer(lengths, order)
    assert sorted(i for g in groups for i in g) == list(range(len(cycles)))
    assert all(sum(lengths[i] for i in group) % order == 0 for group in groups)
    report = {"kind": "residue_dp", "swaps": lift(cycles, groups, order)}
    report = finish(channels, order, report)
    return report


def timing(callback):
    start = perf_counter_ns()
    result = callback()
    return result, (perf_counter_ns()-start)//1000


def main():
    for order, lengths in cases():
        channels = instance(lengths)
        def candidate():
            packet = finish(channels, order, solve(channels, order))
            verify(channels, order, packet)
            return packet

        def control(optimizer):
            report = ordinary(channels, order, optimizer)
            verify(channels, order, report)
            return report

        answer, fast = timing(candidate)
        dp_answer, dp_time = timing(lambda: control(lambda ls,p: dp_groups(ls,p)[0]))
        cold, cold_time = timing(lambda: control(lambda ls,p: atom_groups(ls,p,False)))
        warm, warm_time = timing(lambda: control(lambda ls,p: atom_groups(ls,p,False)))
        lp, lp_time = timing(lambda: control(lambda ls,p: atom_groups(ls,p,True)))
        assert all(len(x["swaps"]) == len(answer["swaps"]) for x in (dp_answer,cold,warm,lp))
        print(json.dumps({"order": order, "candidate_complete_checked_us": fast,
                          "pair_dp_complete_checked_us": dp_time, "warm_integer_model_complete_checked_us": warm_time,
                          "cold_integer_model_complete_checked_us": cold_time,
                          "warm_lp_integer_complete_checked_us": lp_time,
                          "pair_dp_states": dp_groups(lengths, order)[1]}))


if __name__ == "__main__":
    main()
