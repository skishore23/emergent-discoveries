"""Check original named intervals and project no variables from the compiler."""
from collections import Counter


def verify(stencil, q, witness, axes=(0, 1, 2), zero=False):
    if set(witness) != set(stencil["cells"]):
        raise ValueError("original cell IDs differ")
    totals = [Counter(), Counter(), Counter()]
    for key, bounds in witness.items():
        if len(bounds) != 2 or bounds[0] != 0 or type(bounds[1]) is not int:
            raise ValueError(f"invalid interval for {key}")
        if not 0 <= bounds[1] <= q:
            raise ValueError(f"invalid occupancy for {key}")
        for axis, label in enumerate(stencil["cells"][key]):
            totals[axis][label] += bounds[1]
    for axis in axes:
        expected = {key: quota * q for key, quota in stencil["quotas"][axis].items()}
        if dict(totals[axis]) != expected:
            raise ValueError(f"axis {axis} margin mismatch")
    cost = sum(witness[key][1] for key in stencil["tariff"])
    if zero and cost != 0:
        raise ValueError("tariff is positive")
    return cost

