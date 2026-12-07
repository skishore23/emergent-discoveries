"""Direct original current and anchored phase enumeration on visible K4 cases."""

from fractions import Fraction
from itertools import combinations, product
import json

PAIRS = list(combinations(range(4), 2))
DEFECTS = [1, 2, 3, 0]


def direct_repair(edges, defects, alphabet=4):
    if alphabet ** len(edges) > 70_000:
        raise ValueError("original current expansion cap")
    best = None
    witness = None
    for values in product(range(alphabet), repeat=len(edges)):
        balances = [0] * len(defects)
        for value, (u, v, _) in zip(values, edges):
            balances[u] ^= value
            balances[v] ^= value
        if balances == defects:
            charge = sum(edge[2] for edge, value in zip(edges, values) if value)
            if best is None or charge < best:
                best, witness = charge, list(values)
    assert best is not None
    return best, witness


def direct_phase(edges, count, anchor, fixed=0, alphabet=4):
    if alphabet ** (count - 1) > 70_000:
        raise ValueError("original phase expansion cap")
    best = None
    witness = None
    for values in product(range(alphabet), repeat=count - 1):
        assignment = list(values)
        assignment.insert(anchor, fixed)
        cost = sum(weight for u, v, weight, preferred in edges if assignment[u] ^ assignment[v] != preferred)
        if best is None or cost < best:
            best, witness = cost, assignment
    return best, witness


def k4(weights, offset):
    ab, ac, bc = map(Fraction, weights)
    spokes = [(ab + ac - bc) / 2, (ab + bc - ac) / 2, (ac + bc - ab) / 2]
    return [(u, v, spokes[u] + offset if v == 3 else {(0, 1): ab, (0, 2): ac, (1, 2): bc}[u, v])
            for u, v in PAIRS]


def char(value, i):
    return (value & i).bit_count() % 2


if __name__ == "__main__":
    checked = []
    for weights, offset, expected in (
        ((2, 2, 2), Fraction(0), Fraction(3)),
        ((2, 2, 2), Fraction(1, 9), Fraction(10, 3)),
        ((2, 2, 2), Fraction(3), Fraction(4)),
        ((3, 4, 5), Fraction(1, 6), Fraction(13, 2)),
        ((3, 4, 5), Fraction(2), Fraction(7)),
    ):
        records = k4(weights, offset)
        native, witness = direct_repair(records, DEFECTS)
        assert native == expected
        binary = [direct_repair(records, [char(s, bit) for s in DEFECTS], 2)[0] for bit in (1, 2, 3)]
        assert sorted(binary) == list(weights)
        checked.append({"triangle_tariffs": weights, "spoke_offset": str(offset),
                        "binary_prices": list(map(str, binary)), "native_price": str(native),
                        "named_edge_currents": witness})
    for spokes in (1, 4):
        primal = [(u, v, 2 if u == 0 else spokes,
                   0 if u == 0 else {(1, 2): 1, (1, 3): 2, (2, 3): 3}[u, v]) for u, v in PAIRS]
        value, phases = direct_phase(primal, 4, 0)
        assert value == (3 if spokes == 1 else 4)
        checked.append({"native_primal_spoke_weight": spokes, "native_phase_price": value, "named_phases": phases})
    print(json.dumps(checked, indent=2))
