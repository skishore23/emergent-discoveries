"""An exposed original-label audit for the simultaneous swap-round contract."""

import json
from fractions import Fraction
from itertools import product


ROTATION = (4, 5, 6, 7, 1, 0, 3, 2)
ROUNDS = (
    ((4, 2), (5, 3), (6, 0), (7, 1)),
    ((4, 3), (5, 2), (6, 1), (7, 0)),
)
STATIONS = ((0, 1, 2, 3, 4), (5, 6, 7, 8, 9))


def orbit(permutation, start):
    values = [start]
    cursor = permutation[start]
    while cursor != start:
        values.append(cursor)
        cursor = permutation[cursor]
    return values


def successor(routes):
    return {cell: route[(i + 1) % len(route)]
            for route in routes for i, cell in enumerate(route)}


def endpoints(first, second):
    placement = {}
    for gaps, stations, start in ((first, STATIONS[0], 0), (second, STATIONS[1], 2)):
        offset = 0
        for dart, gap in zip(orbit(ROTATION, start), gaps, strict=True):
            placement[dart] = stations[offset]
            offset += gap
        assert offset == len(stations)
    assert len(set(placement.values())) == len(ROTATION)
    return placement


def input_choices():
    for extra in range(4):
        yield tuple(1 + (i == extra) for i in range(4))


def replay(placement, pairs):
    native = successor(STATIONS)
    for first, second in pairs:
        a, b = placement[first], placement[second]
        native[a], native[b] = native[b], native[a]
    # A gap of dart e starts at the successor of its original station.
    # The two desired three-station orbits start on the variable side.
    original = successor(STATIONS)
    return [len(orbit(native, original[placement[dart]])) for dart in range(8)]


def fractional_check():
    gaps = [Fraction(3, 2)] * 4 + [Fraction(1)] * 4
    for start in (0, 2):
        assert sum(gaps[i] for i in orbit(ROTATION, start)) == 5
    for pairs in ROUNDS:
        partner = successor(pairs)
        composed = tuple(partner[after] for after in ROTATION)
        for start in range(8):
            expected = 3 if start < 4 else 2
            assert sum(gaps[i] for i in orbit(composed, start)) == expected
    return [str(value) for value in gaps]


def main():
    records = []
    for first, second in product(input_choices(), repeat=2):
        placement = endpoints(first, second)
        good = [replay(placement, round_) == [3] * 4 + [2] * 4 for round_ in ROUNDS]
        records.append({"first": first, "second": second, "validated_rounds": good})
    passes = [sum(row["validated_rounds"][j] for row in records) for j in range(2)]
    simultaneous = sum(all(row["validated_rounds"]) for row in records)
    assert passes == [2, 2] and simultaneous == 0
    print(json.dumps({
        "original_dart_rotation": ROTATION, "rounds": ROUNDS, "original_station_cycles": STATIONS,
        "anchored_placements_enumerated": len(records), "single_round_valid_placement_counts": passes,
        "integral_simultaneous_placements": simultaneous, "rational_gap_witness": fractional_check(),
        "records": records,
    }, indent=2))


if __name__ == "__main__":
    main()
