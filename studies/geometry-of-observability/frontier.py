"""Exact synchronized frontier for two read-once reduction expressions."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Event:
    before: tuple
    after: tuple
    keep: tuple
    label: int | None
    side: int | None = None
    operands: tuple = ()


@dataclass(frozen=True)
class Program:
    domain: str
    labels: tuple
    events: tuple
    modulus: int | None
    coefficients: tuple
    accepts: tuple


def compile_pair(case):
    domain = case.get("domain")
    if domain not in ("tree", "circuit"):
        raise ValueError("unsupported observation domain")
    trees = case.get("trees")
    if not isinstance(trees, (tuple, list)) or len(trees) != 2:
        raise ValueError("two expressions required")
    specs = []
    orders = []
    for side, tree in enumerate(trees):
        seen = set()
        reductions = []

        def visit(node):
            if type(node) is int and node >= 0:
                if node in seen:
                    raise ValueError("duplicate input ID")
                seen.add(node)
                return (side, "leaf", node), frozenset({node})
            if not isinstance(node, (tuple, list)) or len(node) != 2:
                raise ValueError("expected a full binary expression")
            left, a = visit(node[0])
            right, b = visit(node[1])
            key = side, "node", len(reductions)
            scope = a | b
            reductions.append((key, left, right, scope))
            return key, scope

        visit(tree)
        specs.append(seen)
        orders.append(reductions)
    if specs[0] != specs[1]:
        raise ValueError("input IDs differ")
    labels = tuple(case.get("order", sorted(specs[0])))
    if (any(type(label) is not int for label in labels)
            or len(labels) != len(specs[0]) or set(labels) != specs[0]):
        raise ValueError("order must include each input exactly once")
    modulus = None
    coefficients = ()
    accepts = ()
    if domain == "tree":
        if case.get("unit", True) is not True or "weights" in case:
            raise ValueError("only original unit edges are supported")
    else:
        modulus = case.get("modulus")
        if type(modulus) is not int or not 2 <= modulus <= 11:
            raise ValueError("expected modulus 2 through 11")
        raw_coefficients = case.get("coefficients", ())
        raw_accepts = case.get("accepts", ())
        if len(raw_coefficients) != 2 or len(raw_accepts) != 2:
            raise ValueError("two coefficient vectors and residue sets required")
        if any(len(row) != len(labels) or any(type(x) is not int or x < 0 for x in row)
               for row in raw_coefficients):
            raise ValueError("invalid coefficients")
        if any(any(type(x) is not int or not 0 <= x < modulus for x in row)
               or len(set(row)) != len(row) for row in raw_accepts):
            raise ValueError("invalid accepted residues")
        # Coefficients are specified by ascending original label, independent of scheduling.
        columns = {label: i for i, label in enumerate(sorted(labels))}
        coefficients = tuple(tuple(row[columns[label]] % modulus for row in raw_coefficients)
                             for label in labels)
        accepts = tuple(frozenset(row) for row in raw_accepts)
    position = {label: i for i, label in enumerate(labels)}
    ready = {label: [] for label in labels}
    for reductions in orders:
        for key, left, right, scope in reductions:
            label = max(scope, key=position.__getitem__)
            ready[label].append((key, left, right))
    events = []
    live = ()
    for index, label in enumerate(labels):
        after = live + ((0, "leaf", label), (1, "leaf", label))
        events.append(Event(live, after, tuple(range(len(live))), index))
        live = after
        for key, left, right in ready[label]:
            operands = live.index(left), live.index(right)
            keep = tuple(i for i in range(len(live)) if i not in operands)
            after = tuple(live[i] for i in keep) + (key,)
            events.append(Event(live, after, keep, None, key[0], operands))
            live = after
    return Program(domain, labels, tuple(events), modulus, coefficients, accepts)


def leaf_values(program, index, bit):
    if program.domain == "tree":
        return bit * 2 - 1, bit * 2 - 1
    return tuple(bit * x for x in program.coefficients[index])


def reduction(program, event, left, right):
    if program.domain == "circuit":
        return (left + right) % program.modulus, 0
    total = left + right
    return (total > 0) - (total < 0), int(left * right == -1)


def step(program, event, live, drift, bit=None):
    if event.label is not None:
        return live + leaf_values(program, event.label, bit), drift
    left, right = (live[i] for i in event.operands)
    value, offset = reduction(program, event, left, right)
    if event.side == 1:
        offset = -offset
    return tuple(live[i] for i in event.keep) + (value,), drift + offset


def output_difference(program, live, drift):
    if program.domain == "tree":
        return drift
    final = dict(zip((key[0] for key in program.events[-1].after), live, strict=True))
    return int(final[0] in program.accepts[0]) - int(final[1] in program.accepts[1])


@dataclass(frozen=True)
class Frontier:
    program: Program
    index: int
    rows: dict


def advance(program, frontier, stop, *, trace=None):
    if (frontier.program is not program
            or not 0 <= frontier.index <= stop <= len(program.events)):
        raise ValueError("invalid event seam")
    rows = frontier.rows
    for index in range(frontier.index, stop):
        event = program.events[index]
        new = {}
        for (live, drift), (cost, mask) in rows.items():
            if len(live) != len(event.before):
                raise ValueError("invalid live state at seam")
            choices = (0, 1) if event.label is not None else (0,)
            for bit in choices:
                values, difference = step(program, event, live, drift, bit)
                key = values, difference
                selected = (bit << event.label) if event.label is not None else 0
                rank = cost + bit, mask | selected
                if key not in new or rank < new[key]:
                    new[key] = rank
        rows = new
        if trace is not None:
            trace.append((len(event.after), len(rows), max(abs(d) for _, d in rows)))
    return Frontier(program, stop, rows)


def initial(program):
    return Frontier(program, 0, {((), 0): (0, 0)})


def finish(program, frontier):
    if frontier.program is not program or frontier.index != len(program.events):
        raise ValueError("incomplete or mismatched program")
    answer = min((rank for (live, drift), rank in frontier.rows.items()
                  if output_difference(program, live, drift)), default=None)
    if answer is None:
        return None
    cost, mask = answer
    return cost, sorted(label for i, label in enumerate(program.labels) if mask & (1 << i))


def solve(case):
    program = compile_pair(case)
    return finish(program, advance(program, initial(program), len(program.events)))
