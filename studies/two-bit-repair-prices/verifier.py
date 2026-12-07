"""Verify original named assignments with no import from the candidate."""
from fractions import Fraction


def check(case, assignment, bits=2):
    n = case["n"]
    edges = case["edges"]
    phase = case["kind"] == "phase"
    keys = {str(v) for v in range(n)} if phase else {edge[0] for edge in edges}
    if set(assignment) != keys or any(type(value) is not int or not 0 <= value < 2**bits
                                      for value in assignment.values()):
        raise ValueError("wrong witness names or values")
    bill = Fraction()
    if phase:
        if assignment[str(case["anchor"])] != 0:
            raise ValueError("wrong anchor")
        for (name, u, v, tariff), offset in zip(edges, case["offsets"], strict=True):
            mismatch = assignment[str(u)] ^ assignment[str(v)] ^ offset
            if mismatch:
                bill += Fraction(tariff)
        return bill
    incoming = [0] * n
    for name, u, v, tariff in edges:
        value = assignment[name]
        incoming[u] ^= value
        incoming[v] ^= value
        if value:
            bill += Fraction(tariff)
    if incoming != case["defects"]:
        raise ValueError("wrong original vertex XOR")
    return bill
