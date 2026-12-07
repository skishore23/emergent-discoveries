"""Independent literal rotation replay and exact minimum-slot control."""
from collections import defaultdict

import z3


def successor(cycles):
    mapping = {}
    for cycle in cycles:
        assert cycle
        for pos, dart in enumerate(cycle):
            assert dart not in mapping
            mapping[dart] = cycle[(pos + 1) % len(cycle)]
    return mapping


def cycles_of(permutation):
    assert set(permutation) == set(permutation.values())
    pending = set(permutation)
    cycles = []
    while pending:
        head = dart = min(pending)
        cycle = []
        while dart in pending:
            pending.remove(dart)
            cycle.append(dart)
            dart = permutation[dart]
        assert dart == head
        cycles.append(cycle)
    return cycles


def check_connected(rotation, involution):
    seen = set()
    fringe = [next(iter(rotation))]
    while fringe:
        dart = fringe.pop()
        if dart not in seen:
            seen.add(dart)
            fringe.extend((rotation[dart], involution[dart]))
    assert len(seen) == len(rotation)


def active_realization(arcs, rng):
    """Produce an original skeleton with slot i realizing ordered edge i."""
    vertices, faces = defaultdict(list), defaultdict(list)
    for slot, (vertex, face) in enumerate(arcs):
        vertices[vertex].append(slot)
        faces[face].append(slot)
    for incidences in (*vertices.values(), *faces.values()):
        rng.shuffle(incidences)

    vertex_step = successor(vertices.values())
    face_step = successor(faces.values())
    inverse_vertex_step = {v: u for u, v in vertex_step.items()}
    n = len(arcs)
    auxiliary_step = {n + i: n + face_step[inverse_vertex_step[i]]
                      for i in range(n)}
    mate = [(i + n) % (2*n) for i in range(2*n)]
    rotations = [*vertices.values(), *cycles_of(auxiliary_step)]
    rotation = successor(rotations)
    check_connected(rotation, dict(enumerate(mate)))
    face_cycles = cycles_of({i: mate[rotation[i]] for i in rotation})
    active_faces = {frozenset(i for i in orbit if i < n) for orbit in face_cycles}
    assert active_faces == {frozenset(incidences) for incidences in faces.values()}
    return rotations, mate, {v: min(xs) for v, xs in vertices.items()}


def native_sequences(rotations, mate, counts):
    """Insert a fresh ordinary fixed leg after its named anchor in the rotation."""
    expanded = []
    involution = {(i, 0): (j, 0) for i, j in enumerate(mate)}
    for cycle in rotations:
        row = []
        for anchor in cycle:
            row.append((anchor, 0))
            for offset in range(1, counts[anchor] + 1):
                leg = (anchor, offset)
                involution[leg] = leg
                row.append(leg)
        expanded.append(row)
    rotation = successor(expanded)
    check_connected(rotation, involution)
    return expanded, cycles_of({i: involution[j] for i, j in rotation.items()})


def margins(rotations, mate, counts):
    vertices, faces = native_sequences(rotations, mate, counts)
    return tuple({min(a for a, leg in seq if leg == 0): len(seq) for seq in part}
                 for part in (vertices, faces))


def verify_native(case, candidate):
    incumbent = case["incumbent"]
    assert len(candidate) == len(incumbent)
    assert all(type(x) is int and lo <= x <= hi
               for x, lo, hi in zip(candidate, case["low"], case["high"]))
    before_vertices, before_faces = margins(case["rotations"], case["mate"], incumbent)
    after_vertices, after_faces = margins(case["rotations"], case["mate"], candidate)
    assert sum(incumbent) == sum(candidate)
    before_vertices[case["donor"]] -= case["amount"]
    before_vertices[case["receiver"]] += case["amount"]
    assert before_vertices == after_vertices and before_faces == after_faces
    return [i for i, (a, b) in enumerate(zip(incumbent, candidate)) if a != b]


def exact_control(case):
    """Solve the original integer count and change-indicator constraints."""
    rotations, mate = case["rotations"], case["mate"]
    n = len(mate)
    rotate = successor(rotations)
    faces = cycles_of({i: mate[rotate[i]] for i in rotate})
    incumbent = case["incumbent"]
    variables = [z3.Int(f"leg_count_{i}") for i in range(n)]
    solver = z3.Solver()
    solver.set(timeout=2500)
    for current, lo, hi in zip(variables, case["low"], case["high"]):
        solver.add(current >= lo, current <= hi)
    for cycle in rotations:
        delta = case["amount"] * ((case["receiver"] in cycle) - (case["donor"] in cycle))
        solver.add(z3.Sum([variables[i] for i in cycle])
                   == sum(incumbent[i] for i in cycle) + delta)
    for cycle in faces:
        solver.add(z3.Sum([variables[i] for i in cycle]) == sum(incumbent[i] for i in cycle))
    cost = z3.Sum([z3.If(x == old, 0, 1) for x, old in zip(variables, incumbent)])
    status = solver.check()
    assert status in (z3.sat, z3.unsat), str(status)
    if status == z3.unsat:
        return None, 1
    witness = [solver.model().eval(x).as_long() for x in variables]
    upper = len(verify_native(case, witness))
    queries = 1
    lower = 0
    while lower < upper:
        mid = (lower + upper) // 2
        solver.push()
        solver.add(cost <= mid)
        status = solver.check()
        queries += 1
        assert status in (z3.sat, z3.unsat), str(status)
        if status == z3.sat:
            witness = [solver.model().eval(x).as_long() for x in variables]
            upper = len(verify_native(case, witness))
        else:
            lower = mid + 1
        solver.pop()
    return witness, queries
