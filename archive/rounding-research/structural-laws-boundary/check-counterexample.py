"""Exact primal, dual, integer, and literal evidence for the small cyclic grid."""

from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import runpy

M = 4
CORE = [(i, j) for i in range(M+1) for j in range(M+1-i)]
NAME = {(i, j): f"{i},{j}" for i, j in CORE}
WEIGHTS = {NAME[i,j]: F(1,6) if i+j<M else F(1,2) if i*j==0 else F(1,3) for i,j in CORE}
ARCS = {(NAME[u], NAME[v]) for u, v in product(CORE, repeat=2)
        if max(abs(u[0]-v[0]), abs(u[1]-v[1])) == 1}
ARCS |= {("s", NAME[0,M]), ("a","s"), ("t","b"), (NAME[M,0],"t")}
ARCS |= {("a", NAME[i,j]) for i,j in CORE if i==0}
ARCS |= {(NAME[i,j], "b") for i,j in CORE if j==0}
# Numerators in units of 1/150. Each listed set contains an original forbidden walk.
DUAL = (
    (4, ("0,0","0,1","0,2","0,3","0,4")),
    (19, ("0,0","1,1","2,0","3,0","4,0")),
    (2, ("0,0","1,1","2,1","3,0","4,0")),
    (7, ("0,1","0,2","0,3","0,4","1,0")),
    (7, ("0,1","0,2","0,4","1,0","1,3")),
    (7, ("0,1","1,2","2,2","3,1","4,0")),
    (3, ("0,2","1,1","2,1","3,1","4,0")),
    (4, ("0,2","1,2","2,1","3,0","4,0")),
    (1, ("0,3","0,4","1,0","1,1","1,2")),
    (7, ("0,3","0,4","1,0","1,2","2,1")),
    (6, ("0,3","0,4","1,2","2,0","2,1")),
    (3, ("0,4","1,0","1,3","2,1","2,2")),
    (40, ("0,4","1,3","2,2","3,1","4,0")),
)


def native_realization(arcs=ARCS, owners=tuple(WEIGHTS)):
    tags = ("s","a","b","t","u","z",*owners)
    lookup = {v: i for i,v in enumerate(tags)}
    axis = [0,3,3,5,0,6] + [0]*len(owners)
    graph = {(lookup["u"],lookup["a"]): 3, (lookup["b"],lookup["z"]): 3}
    for source, target in sorted(set(arcs) | {("s","u"),("z","t")}):
        x, y = lookup[source], lookup[target]
        length = 2+(4*((axis[y]-axis[x]) % 7)+5) % 7
        track = [x, *range(len(axis), len(axis)+length-1), y]
        axis.extend((axis[x]+2*i) % 7 for i in range(1,length))
        for u,v in zip(track,track[1:]):
            graph[u,v] = 2
    n = len(axis)
    zero, two = [0]*n, [1]*n
    two[lookup["s"]] = two[lookup["t"]] = 0
    for i,j in combinations(range(n),2):
        if (i,j) not in graph and (j,i) not in graph:
            bit = 1 << (1+i*n+j)
            zero[i] |= bit
            two[j] |= bit
    assert all(not (a&b) for a,b in zip(zero,two))

    def transverse_apart(i,j):
        return bool((zero[i]&two[j]) | (zero[j]&two[i]))

    decoded = {}
    for i,j in combinations(range(n),2):
        if transverse_apart(i,j):
            continue
        gap = (axis[j]-axis[i]) % 7
        assert gap in (2,3,4,5)
        if gap in (2,3):
            decoded[i,j] = gap
        else:
            decoded[j,i] = 7-gap
    assert decoded==graph
    assert all([p for p in range(3) if (two[i]&1) or (a+p)%7 in (2,3,4,5)] ==
               ([2] if i==lookup["s"] else [0] if i==lookup["t"] else [0,1,2])
               for i,a in enumerate(axis))
    adj = [[] for _ in axis]
    for (u,v),gap in decoded.items():
        adj[u].append((v,gap-2))

    def lift(deleted, verify_phases=False):
        removed = {lookup[v] for v in deleted}
        phases = [0]*n
        phases[lookup["s"]] = 2
        frontier = deque([lookup["s"]])
        while frontier:
            v = frontier.popleft()
            for w,mark in adj[v]:
                level = phases[v]-mark
                if w not in removed and phases[w]<level:
                    if w==lookup["t"]:
                        return False
                    phases[w]=level
                    frontier.append(w)
        if verify_phases:
            for i,j in combinations(sorted(set(range(n))-removed),2):
                assert (transverse_apart(i,j) or
                        (axis[i]+phases[i]-axis[j]-phases[j]) % 7 in (2,3,4,5))
        return True

    return n, lift


def main():
    ordinary = runpy.run_path(str(Path(__file__).resolve().parents[1]/"methods42"/"ordinary-width-control.py"))
    valid = ordinary["covers_original_requests"]
    optimum, witness, width = ordinary["exact_repair"](ARCS, WEIGHTS)
    exhaustive = ordinary["brute_repair"](ARCS, WEIGHTS)
    assert optimum == exhaustive == 1
    # Level differences prove the uniform primal: s-to-b spans rows unless it
    # hits t first, in which case it already spans columns. Both other demands span columns.
    assert all(max(abs(u[0]-v[0]),abs(u[1]-v[1]))==1
               for u,v in product(CORE,repeat=2) if (NAME[u],NAME[v]) in ARCS)
    primal = sum(WEIGHTS.values())/5
    assert all(not valid(ARCS,set(WEIGHTS)-set(support)) for _,support in DUAL)
    assert all(sum(F(y,150) for y,R in DUAL if x in R) <= w for x,w in WEIGHTS.items())
    assert sum(F(y,150) for y,_ in DUAL) == primal == F(11,15)
    size, lift = native_realization()
    assert lift(witness, verify_phases=True)
    checked = 0
    for k in range(len(WEIGHTS)+1):
        for subset in combinations(sorted(WEIGHTS),k):
            if sum(WEIGHTS[v] for v in subset)<=1:
                assert lift(subset) == valid(ARCS,set(subset))
                checked += 1
    assert all(not lift(set(WEIGHTS)-set(support)) for _,support in DUAL)
    assert sum(F(y,150) for y,_ in DUAL) <= sum(WEIGHTS.values())+1
    print("Exact original integer", optimum, "and fractional", primal, "ratio", optimum/primal)
    print("15 owners;", size, "literal tokens;", checked, "literal/source decisions through cost 1")
    print("Independent exact-width control", width, "and original valid witness", sorted(witness))
    print("13 exact rational dual support rows failed native repair as required")


if __name__ == "__main__":
    main()
