"""Minimum-cost compatible route choices with exact frontier traceback."""
from dataclasses import dataclass

from model import MAX_WIDTH, require


@dataclass(frozen=True)
class Entry:
    distance: int
    parent: "Entry | None"
    route: str | None
    literals: tuple


def solve(instance):
    require(instance.width <= MAX_WIDTH, "frontier cap")
    bits = {control: 1 << pos for pos, control in enumerate(instance.baseline)}
    changes = [0] * len(instance.stages)
    for control, occ in instance.occurrences.items():
        if len(occ) == 2:
            changes[occ[0][0]] ^= bits[control]
            changes[occ[1][0]] ^= bits[control]
    states = {0: Entry(0, None, None, ())}
    peak = 1
    transitions = 0
    retain = 0
    for index, stage in enumerate(instance.stages):
        retain ^= changes[index]
        choices = []
        for name, literals in stage:
            used = {control for control, _ in literals}
            if len(used) != len(literals):
                continue
            mask = sum(bits[control] for control in used)
            price = sum(instance.baseline[control] != value for control, value in literals)
            choices.append((name, literals, mask, price))
        following = {}
        for selected, entry in states.items():
            for name, literals, mask, price in choices:
                transitions += 1
                if selected & mask:
                    continue
                next_mask = (selected | mask) & retain
                distance = entry.distance + price
                previous = following.get(next_mask)
                if previous is None or distance < previous.distance:
                    following[next_mask] = Entry(distance, entry, name, literals)
        states = following
        peak = max(peak, len(states))
        if not states:
            break
    stats = {"peak_states": peak, "transitions": transitions}
    if 0 not in states:
        return {"minimum": None, "cycle": None, "setting": None, "within_budget": False, **stats}
    entry = states[0]
    minimum = entry.distance
    setting = dict(instance.baseline)
    routes = []
    while entry.parent is not None:
        setting.update(entry.literals)
        routes.append(entry.route)
        entry = entry.parent
    cycle = [record for route in reversed(routes) for record in instance.expanded[route]]
    cycle.append("system/return")
    return {"minimum": minimum, "cycle": cycle, "setting": setting,
            "within_budget": minimum <= instance.budget, **stats}
