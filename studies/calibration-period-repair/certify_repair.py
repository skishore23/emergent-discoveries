"""Frozen evaluator for independently grouped prescribed-period repair cases."""
from collections import defaultdict
from math import prod
from time import perf_counter_ns, process_time_ns
from statistics import median
import argparse
import json
import sys

from calibration import periods
from repair import character_bound, lift, solve
from repair_controls import model_for, z3
from residue_optimum import optimum, separate
from solve_repair import finish
from verify_repair import verify


METHODS = ("candidate", "erased", "residue_dp", "configuration")


class Stream:
    def __init__(self, method):
        self.method = method
        self.answers = {}
        self.configurations = {}

    def configuration(self, lengths, order, bound):
        fixed, residual = separate(lengths, order)
        if not residual:
            return fixed
        residues = tuple(sorted(residual))
        caps = tuple(len(residual[r]) for r in residues)
        key = (order, residues)
        prior = self.configurations.get(key, (0,)*len(caps))
        inventory = tuple(max(x,y) for x,y in zip(caps, prior))
        self.configurations[key] = inventory
        atoms, variables, solver, dual, prices = model_for(order, residues, inventory)
        # Reuse the underlying model for matching capacities. Different
        # capacities reuse columns and keep the constraints case-local.
        if caps != inventory:
            solver = z3.Solver()
            solver.add(*(v >= 0 for v in variables))
            for axis, cap in enumerate(caps):
                solver.add(z3.Sum([p[axis]*v for p,v in zip(atoms, variables) if p[axis]]) == cap)
        upper = min(bound-len(fixed), sum(caps)//3)
        objective = z3.Sum(variables)
        for k in range(upper, -1, -1):
            status = solver.check(objective >= k)
            if status == z3.sat:
                break
            if status == z3.unknown:
                raise RuntimeError(solver.reason_unknown())
        else:
            raise RuntimeError("configuration controls found no feasible partition")
        model = solver.model()
        for pattern, variable in zip(atoms, variables):
            for _ in range(model.eval(variable).as_long()):
                fixed.append([residual[r].pop() for r,count in zip(residues, pattern)
                              for _ in range(count)])
        assert not any(residual.values())
        return fixed

    def answer(self, channels, order):
        cycles = periods(channels)
        lengths = list(map(len, cycles))
        signature = (order, tuple(sorted(a % order for a in lengths)))
        cached = signature in self.answers
        if cached:
            patterns, kind, multiplier = self.answers[signature]
            native = defaultdict(list)
            for i,a in enumerate(lengths):
                native[a % order].append(i)
            groups = [[native[r].pop() for r in pattern] for pattern in patterns]
            raw = {"kind": kind, "multiplier": multiplier,
                   "swaps": lift(cycles, groups, order), "branch": "cache"}
        elif self.method in ("candidate", "erased"):
            raw = solve(channels, order, character=self.method == "candidate")
            groups = raw["groups"]
        else:
            multiplier = None
            kind = "residue_dp"
            if self.method == "configuration":
                bound, multiplier = character_bound(lengths, order)
                groups = self.configuration(lengths, order, bound)
                if len(groups) == bound:
                    kind = "character"
            else:
                groups, _ = optimum(lengths, order)
            raw = {"kind": kind, "multiplier": multiplier,
                   "swaps": lift(cycles, groups, order), "branch": "control"}
        if not cached:
            patterns = tuple(tuple(lengths[i] % order for i in group) for group in groups)
            self.answers[signature] = patterns, raw["kind"], raw["multiplier"]
        return finish(channels, order, raw)


def evaluate(groups, repeats):
    measurements = []
    for group in groups:
        cases = group["cases"]
        stream = group["mode"] == "shared"
        for rep in range(repeats):
            method_order = METHODS[rep % len(METHODS):] + METHODS[:rep % len(METHODS)]
            outcomes = {}
            for method in method_order:
                model_for.cache_clear()
                context = Stream(method)
                for case in cases:
                    if not stream:
                        model_for.cache_clear()
                        context = Stream(method)
                    channels, order = case["channels"], case["order"]
                    start_cpu, start_wall = process_time_ns(), perf_counter_ns()
                    answer = context.answer(channels, order)
                    verify(channels, order, answer)
                    elapsed_cpu, elapsed_wall = process_time_ns()-start_cpu, perf_counter_ns()-start_wall
                    swaps = len(answer["swaps"])
                    previous = outcomes.setdefault(case["id"], swaps)
                    assert swaps == previous
                    measurements.append({"group": group["id"], "mode": group["mode"],
                                         "case": case["id"], "rep": rep, "method": method,
                                         "cpu_ns": elapsed_cpu, "wall_ns": elapsed_wall,
                                         "swaps": swaps, "proof_kind": answer["kind"],
                                         "branch": answer["branch"],
                                         "search_work": answer.get("search_work", 0),
                                         "dp_states": answer.get("dp_states", 0)})
    return measurements


def summarize(rows):
    times = defaultdict(lambda: defaultdict(int))
    for row in rows:
        times[row["group"],row["mode"],row["method"]][row["rep"]] += row["cpu_ns"]
    return [{"group": group, "mode": mode, "method": method,
             "median_total_cpu_ns": median(reps.values())}
            for (group,mode,method),reps in sorted(times.items())]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("packet")
    parser.add_argument("--repeats", default=5, type=int)
    args = parser.parse_args()
    with open(args.packet) as file:
        packet = json.load(file)
    results = evaluate(packet["groups"], args.repeats)
    print(json.dumps({"results": results, "summary": summarize(results)}, indent=2))


if __name__ == "__main__":
    main()
