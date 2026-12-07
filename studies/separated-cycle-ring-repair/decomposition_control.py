"""Independent small-graph examination and original provisional cycle accounting."""
from collections import defaultdict
from itertools import chain

from original_control import cycles


def graph_cycles(neighbors):
    found = set()

    def extend(root, path):
        for nxt in neighbors[path[-1]]:
            if nxt == root:
                if len(path) >= 3:
                    found.add(min(path,(root,*path[:0:-1])))
            elif nxt > root and nxt not in path:
                extend(root,(*path,nxt))

    for root in neighbors:
        extend(root,(root,))
    return sorted(found)


def compute(case):
    initial, names = case["initial"],case["labels"]
    directed = {}
    for slot, child in enumerate(initial):
        u,v = names[slot],names[child]
        if u != v:
            assert (u,v) not in directed
            directed[u,v] = slot
    paired = list(range(len(initial)))
    neighbors = defaultdict(set)
    for (u,v),slot in directed.items():
        assert (v,u) in directed
        paired[slot] = directed[v,u]
        neighbors[u].add(v)
    provisional = [initial[d] for d in paired]
    parts = cycles(provisional)
    assert all(len({names[i] for i in orbit})==1 for orbit in parts)
    index = {i:k for k,orbit in enumerate(parts) for i in orbit}
    rings = graph_cycles(neighbors)
    marked = []
    for ring in rings:
        seen=[]
        for pos,v in enumerate(ring):
            first = directed[v,ring[pos-1]]
            second = directed[v,ring[(pos+1)%len(ring)]]
            seen.append(index[first]!=index[second])
        if all(seen):
            marked.append(ring)
    used = list(chain.from_iterable(rings))
    disjoint = len(set(used)) == len(used)
    baseline = len(directed)//2 + len(parts)-len(set(names))
    return {"provisional":provisional,"opposite_tails":paired,"base":baseline,
            "cycles":[list(row) for row in rings],"marked":[list(row) for row in marked],
            "admitted":disjoint,"predicted":baseline-2*len(marked)}
