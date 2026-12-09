"""Independent literal control for fractional extension and auxiliary cost accounting."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import combinations
from pathlib import Path
import runpy

archive = Path(__file__).resolve().parents[1]
with redirect_stdout(StringIO()):
    checker = runpy.run_path(str(archive / "methods26" / "check-admission.py"))["checker"]
    paths = runpy.run_path(str(archive / "methods26" / "check-admission.py"))["paths"]


def build(deletable, source_edges):
    s,a,b,t,u,z = range(6)
    axis = [0,3,3,5,0,6] + [0] * deletable
    ordinary = set()
    for x,y in sorted(set(source_edges) | {(s,u),(z,t)}):
        gap = (axis[y]-axis[x])%7
        length = 2+(4*gap+5)%7
        track = [x,*range(len(axis),len(axis)+length-1),y]
        axis.extend((axis[x]+2*i)%7 for i in range(1,length))
        ordinary.update(zip(track[:-1],track[1:]))
    graph = ordinary | {(u,a),(b,z)}
    _, literal = checker(axis,graph,s,t)
    outgoing = [{v for u,v in graph if u == node} for node in range(len(axis))]
    return len(axis),literal,outgoing


attachment = {(0,6),(1,7),(7,2),(8,3)}
source = attachment | {(6,7),(7,8),(6,8)}
n, literal, outgoing = build(3,source)
cores = set(range(6,9))
aux = set(range(n)) - cores
minimal_rows = {frozenset(pair) for pair in combinations(cores,2)}
path_rows = {}
for path in paths(outgoing,0,3):
    core_support = frozenset(path) & cores
    if core_support in minimal_rows and literal(set(path)) is None:
        path_rows.setdefault(core_support,frozenset(path))
assert set(path_rows) == minimal_rows
for k in range(4):
    for kept_cores in map(set,combinations(cores,k)):
        literal_infeasible = literal(kept_cores | aux) is None
        assert literal_infeasible == any(row <= kept_cores for row in minimal_rows)
        if literal_infeasible:
            assert sum(F(1,2) for token in kept_cores) >= 1
native_prices = [1 if token in cores else 4 for token in range(n)]
assert all(sum(F(1,2) for row in path_rows.values() if token in row) <= price
           for token,price in enumerate(native_prices))
assert sum(F(1,2) for _ in path_rows) == F(3,2)

delta = F(1,3)
native = {i:(F(1,2) if i in cores else delta if i == 0 else 0) for i in range(n)}
ordinary_push = {i:native[i]+delta for i in cores}
assert all(sum(ordinary_push[i] for i in row) >= 1 for row in minimal_rows)
native_obj = sum(native_prices[i]*mass for i,mass in native.items())
push_obj = sum(ordinary_push.values())
assert native_obj == push_obj + delta == F(17,6)
assert literal(aux | {6}) is not None and all(literal(aux | set(pair)) is None
                                             for pair in combinations(cores,2))

size, bad_source, _ = build(0,{(0,2)})
all_tokens = set(range(size))
assert bad_source(all_tokens) is None
# The checker above assumes both terminals are protected. The support LP
# admits arbitrary subsets. Without s, giving all retained tokens phase zero
# preserves the phase-zero packing and passes every remaining unary guard.
# Without t, shifting all retained tokens by two preserves the same pair
# separations and also passes every remaining unary guard.
print("literal triangle", n, "tokens;", len(path_rows), "checked native LP rows; exact LP", F(3,2), "IP 2")
print("positive auxiliary mass", delta, "native cost", native_obj, "ordinary pushforward", push_obj)
print("zero-core direct forbidden path: ordinary empty row; original native LP has a unit mass at the source")

# Independently check the exposed one-shared-core development case.
L,P0,H,P1,R = range(6,11)
single_shared = {(0,L),(1,H),(H,2),(R,3),
                 (L,P0),(L,P1),(P0,H),(H,P1),(P0,R),(P1,R)}
adj = [{v for u,v in single_shared if u == i} for i in range(11)]
supports = {frozenset(v for v in path if v >= 6)
            for u,end in ((0,2),(0,3),(1,3)) for path in paths(adj,u,end)}
min_rows = {row for row in supports if not any(proper < row for proper in supports)}
assert min_rows == {frozenset(row) for row in ((L,P0,R),(L,P1,R),(L,P0,H),(H,P1,R))}
chosen = {L,R}
assert all(chosen.intersection(row) for row in min_rows) and not set.intersection(*(set(row) for row in min_rows))
x = {L:F(1,2), R:F(1,2), H:F(1,2), P0:0, P1:0}
assert all(sum(x[i] for i in row) >= 1 for row in min_rows)
selected_dual = ((L,P0,R),(L,P0,H),(H,P1,R))
assert all(sum(F(1,2) for row in selected_dual if i in row) <= 1 for i in range(6,11))
size, literal_boundary, _ = build(5,single_shared)
assert literal_boundary(set(range(size)) - chosen) is not None
assert all(literal_boundary(set(range(size)) - {i}) is None for i in range(6,11))
print("shared core original control", size, "tokens;", len(min_rows), "minimal triples; exact IP 2 and LP 3/2")
