"""Grouped periodic audit inputs. Run only after the signed freeze."""

from itertools import accumulate
from random import Random


def from_routes(periods, routes):
    result = [[[0, 0], [0, 0]] for _ in range(periods)]
    for word, multiplicity in routes:
        for step, source in enumerate(word):
            result[step % periods][source][word[(step + 1) % len(word)]] += multiplicity
    return result


def odd_cycle(switches):
    assert sum(switches) % 2
    lifts = [0, *(value % 2 for value in accumulate(switches[:-1]))]
    return lifts + [1 - value for value in lifts]


def input_cases(seed):
    rng = Random(seed)
    cases = []

    def append(name, group, tables, native="integer", enumerate_slots=False):
        cases.append({"id": name, "name": name, "group": group, "tables": tables,
                      "native_control": native, "enumerate_slots": enumerate_slots,
                      "rational_control": native == "integer" and len(tables) <= 12})

    append("zero-total-seven", "empty", from_routes(7, []), enumerate_slots=True)
    append("single-live-state", "asymmetric-margins", from_routes(5, [([0, 1, 1, 0, 1], 3)]),
           enumerate_slots=True)
    append("balanced-pure-twist", "common-odd-word",
           from_routes(5, [(odd_cycle([1, 0, 1, 1, 0]), 3)]), enumerate_slots=True)
    append("two-twists-cancel", "odd-word-recombination",
           from_routes(4, [(odd_cycle([0, 1, 1, 1]), 1), (odd_cycle([1, 0, 1, 1]), 2)]),
           enumerate_slots=True)
    append("three-change-repair", "mixed-three-strand",
           from_routes(5, [(odd_cycle([1, 1, 1, 1, 1]), 2), ([0, 0, 1, 0, 0], 1)]),
           enumerate_slots=True)
    tables = from_routes(7, [(odd_cycle([1] * 7), 11), ([1] * 7, 2)])
    append("repeat-mixed-lift", "mixed-three-strand", tables)
    append("rotated-mixed-lift", "same-family-equivariance", tables[4:] + tables[:4])
    labels = [rng.randrange(2) for _ in tables]
    alternate = [[[table[i ^ labels[layer]][j ^ labels[(layer + 1) % len(tables)]]
                   for j in range(2)] for i in range(2)] for layer, table in enumerate(tables)]
    append("relabeled-mixed-lift", "same-family-equivariance", alternate)
    for case_number in range(14):
        periods = 3 + case_number % 6
        slots = 2 + case_number % 4
        states = [[rng.randrange(2) for _ in range(slots)] for _ in range(periods)]
        transitions = [[[0, 0], [0, 0]] for _ in range(periods)]
        for index in range(periods):
            targets = states[(index + 1) % periods].copy()
            rng.shuffle(targets)
            for origin, target in zip(states[index], targets):
                transitions[index][origin][target] += 1
        append(f"native-permutations-{case_number:02d}", "independently-generated-wirings",
               transitions, enumerate_slots=True)
    for case_number in range(7):
        periods = 9 + case_number
        routes = []
        for route_number in range(5 + case_number):
            states = [rng.randrange(2) for _ in range(periods)]
            switches = [rng.randrange(2) for _ in range(periods - 1)]
            switches.append(1 - sum(switches) % 2)
            word = odd_cycle(switches) if route_number % 2 else states
            routes.append((word, rng.randrange(1, 17)))
        append(f"varied-margins-{case_number}", "many-compressed-components", from_routes(periods, routes))
    multiplicity = 10**17 + 351
    append("big-count-tiny-support", "binary-encoded-bulk",
           from_routes(9, [(odd_cycle([1] * 9), multiplicity), ([0] * 9, 3), ([1] * 9, 5)]))
    for periods in (31, 63):
        weight = (10**16 if periods == 31 else 10**59) + periods
        tables = from_routes(periods, [(odd_cycle([1] * periods), weight), ([0] * periods, weight // 5)])
        append(f"long-odd-bulk-{periods}", "binary-encoded-bulk", tables, native="cycle-inequality")
    return cases


if __name__ == "__main__":
    import json
    import sys
    from pathlib import Path

    seed, output = sys.argv[1:]
    packet = input_cases(int(seed))
    Path(output).write_text(json.dumps(packet, sort_keys=True, indent=2) + "\n")
