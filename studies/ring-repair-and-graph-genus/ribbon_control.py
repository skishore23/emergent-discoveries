"""Walk the split ribbon graph using only its actual paired half-edges."""
from collections import defaultdict

from original_control import cycles


def inverse(p):
    output = [0]*len(p)
    for u,v in enumerate(p):
        output[v] = u
    return output


def paired_darts(initial, names):
    crossings = defaultdict(list)
    for u,v in enumerate(initial):
        if names[u] != names[v]:
            crossings[names[u],names[v]].append(u)
    if any(len(row) != 1 or len(crossings.get((v,u),())) != 1
           for (u,v),row in crossings.items()):
        return None
    pair = list(range(len(initial)))
    for (u,v), (d,) in crossings.items():
        pair[d] = crossings[v,u][0]
    return pair


def split_ribbon(initial, names, target):
    alpha = paired_darts(initial,names)
    if alpha is None:
        return None
    n = len(initial)
    old_inverse = inverse(initial)
    rho = [alpha[old_inverse[j]] for j in target]
    assert all(names[i] == names[j] for i,j in enumerate(rho))
    rotations = cycles(rho)
    v = len(rotations)
    vertex_of = {d:i for i,cycle in enumerate(rotations) for d in cycle}
    cyclic_successor = {}
    parent = list(range(v))
    for cycle in rotations:
        edge_darts = [d for d in cycle if alpha[d] != d]
        for i,d in enumerate(edge_darts):
            cyclic_successor[d] = edge_darts[(i+1)%len(edge_darts)]
    edge_count = 0
    for d in cyclic_successor:
        e = alpha[d]
        if d < e:
            edge_count += 1
            a,b = parent[vertex_of[d]],parent[vertex_of[e]]
            if a != b:
                parent = [a if label == b else label for label in parent]
    components = len(set(parent))
    if cyclic_successor:
        seen = set()
        face_count = 0
        for root in cyclic_successor:
            if root in seen:
                continue
            cursor = root
            while cursor not in seen:
                seen.add(cursor)
                cursor = cyclic_successor[alpha[cursor]]
            assert cursor == root
            face_count += 1
    else:
        face_count = 0
    face_count += sum(all(alpha[d] == d for d in cycle) for cycle in rotations)
    numerator = 2*components-v+edge_count-face_count
    assert numerator >= 0 and numerator%2 == 0
    genus = numerator//2
    nullity = edge_count-v+components
    assert 2*genus <= nullity
    original_swap_cost = n-len(cycles([old_inverse[j] for j in target]))
    assert original_swap_cost == (n-v)+edge_count-2*nullity+2*genus
    return {"genus":genus, "nullity":nullity, "vertices":v, "faces":face_count,
            "components":components, "edges":edge_count, "relative_swap_cost":original_swap_cost,
            "correction_cost":n-v}
