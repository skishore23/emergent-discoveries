"""Independently replay literal state-collapse and two-disjoint-path controls."""
from collections import deque
from fractions import Fraction
from itertools import combinations, product


def paths(adj, start, end):
    def advance(prefix):
        if prefix[-1] == end:
            yield prefix
            return
        for successor in sorted(adj[prefix[-1]]):
            if successor not in prefix:
                yield from advance(prefix + (successor,))
    return advance((start,))


def checker(axial, directed, start, end):
    count = len(axial)
    assert axial[start] == 0 and axial[end] == 5
    supports = [set() for _ in axial]
    for i, j in directed:
        supports[i].add(j)
    zeros = [0] * count
    twos = [0] * count
    for i in range(count):
        if i not in {start,end}:
            twos[i] |= 1  # Outside selector digit 0. Other pair digits are 1.
    for i,j in combinations(range(count), 2):
        if (i,j) not in directed and (j,i) not in directed:
            digit = 1 + i * count + j
            zeros[i] |= 1 << digit
            twos[j] |= 1 << digit

    def apart(i,j,p,q):
        return ((axial[j]+q-axial[i]-p) % 7 in (2,3,4,5) or
                bool(zeros[i] & twos[j] or twos[i] & zeros[j]))

    actual = {}
    for i,j in combinations(range(count),2):
        assert apart(i,j,0,0)
        if zeros[i] & twos[j] or twos[i] & zeros[j]:
            continue
        gap = (axial[j]-axial[i]) % 7
        if gap in (4,5):
            i,j,gap=j,i,7-gap
        assert gap in (2,3)
        actual[i,j] = gap
        assert (axial[i]-axial[j]) % 7 not in (2,3)
        for p,q in product(range(3), repeat=2):
            assert apart(i,j,p,q) == (p-q <= gap-2)
    assert set(actual) == directed
    for i,value in enumerate(axial):
        unary = [p for p in range(3) if twos[i] & 1 or (value+p) % 7 in (2,3,4,5)]
        assert unary == ([2] if i == start else [0] if i == end else [0,1,2])
        assert (zeros[i],twos[i]) != (1,0)

    def original_repair(retained):
        closure = {(start,1),(start,2)}
        queue = deque(sorted(closure))
        while queue:
            vertex, level = queue.popleft()
            next_states = {(vertex,1)} if level == 2 else set()
            next_states.update((j,level-(actual[vertex,j]-2)) for j in supports[vertex]
                               if j in retained and level > actual[vertex,j]-2)
            for successor in next_states - closure:
                closure.add(successor)
                queue.append(successor)
        if (end,1) in closure or (end,2) in closure:
            return None
        phased = {i: 2 if (i,2) in closure else 1 if (i,1) in closure else 0 for i in retained}
        assert phased[start] == 2 and phased[end] == 0
        assert all(apart(i,j,phased[i],phased[j]) for i,j in combinations(sorted(retained),2))
        return phased

    def shortcut_free(path):
        return all((u,v) not in directed for i,u in enumerate(path) for v in path[i+2:])

    witnesses = [path for path in paths(supports, start, end)
                 if shortcut_free(path) and sum(actual[a,b] == 3 for a,b in zip(path[:-1],path[1:])) >= 2]
    for path in witnesses:
        assert original_repair(set(path)) is not None
        price = [Fraction(1) if i in path else Fraction(1,count+1) for i in range(count)]
        assert sum(p for i,p in enumerate(price) if i not in path) < 1
        assert min(price[i] for i in path) >= 1
    return witnesses, original_repair


def source_control(n, arcs):
    # The formal layout allocates a private six-token slot even for nonarcs and loops.
    axial = [0] * n
    wires = {}
    for i,j in product(range(n),repeat=2):
        wires[i,j] = list(range(len(axial), len(axial)+6))
        axial.extend(2*k % 7 for k in range(1,7))
    join = list(range(len(axial),len(axial)+5))
    axial.extend((3,6,1,3,5))
    tail = list(range(len(axial),len(axial)+6))
    axial.extend(2*k % 7 for k in range(1,7))
    wire_routes = [[i,*wires[i,j],j] for i,j in arcs if i != j]
    routes = wire_routes + [[1,*join,2],[3,*tail]]
    directed = {pair for r in routes for pair in zip(r[:-1],r[1:])}
    for i,j in product(range(n), repeat=2):
        if i == j or (i,j) not in arcs:
            assert not any({a,b}.intersection(wires[i,j]) for a,b in directed)
    assert {(i,j) for i,j in directed if (axial[j]-axial[i]) % 7 == 3} == {
        (1,join[0]), (join[0],join[1])}
    source_adj = [{j for a,j in arcs if a == i and i != j} for i in range(n)]
    disjoint = any(not set(p).intersection(q) for p in paths(source_adj,0,1)
                   for q in paths(source_adj,2,3))
    witnesses, repair = checker(axial,directed,0,tail[-1])
    assert bool(witnesses) == disjoint
    for path in witnesses:
        projected = [i for i in path if i < n]
        bridge_position = projected.index(1)
        assert projected[bridge_position+1] == 2
        assert not set(projected[:bridge_position+1]).intersection(projected[bridge_position+1:])
    print("source", n, sorted(arcs), "literal tokens", len(axial), "certificate count", len(witnesses))
    return disjoint


assert source_control(4,{(0,1),(1,0),(2,3),(0,3),(3,2),(1,1)})
assert not source_control(5,{(0,4),(4,1),(2,4),(4,3)})
assert not source_control(4,{(0,1),(0,3),(3,2)})
for add_forward_chord in (False, True):
    adjacency_pairs = set(zip(range(5),range(1,6)))
    if add_forward_chord:
        adjacency_pairs.add((0,4))
    certificates, exact_repair = checker([0,3,6,1,3,5],adjacency_pairs,0,5)
    assert bool(certificates) == (not add_forward_chord)
    assert (exact_repair(set(range(6))) is None) == add_forward_chord
    print("literal six-token path", "with chord" if add_forward_chord else "without chord", "certificates", len(certificates))
