"""Degree-only upper bounds for the Methods50 two-neighborhood obstruction."""
from itertools import combinations_with_replacement, product

def check(n,d):
    m = n-1-2*d
    # A chordless shortest cycle supplies at least two missing pairs.
    # At least four vertices on it have at most d-3 outgoing neighbors.
    seqs = [a for a in combinations_with_replacement(range(max(1,d-m),d),d)
            if a[3] <= d-3 and sum(a) <= d*(d-1)//2-2]
    best = max((sum(x+y >= 2*d-m for x,y in product(a,b))
                - (2*d*d-d-d*m-sum(a)-sum(b)),a,b)
               for a,b in product(seqs,repeat=2))
    print(n,d,len(seqs),best)
    return best[0]

for n,d in ((12,4),(15,5),(18,6),(20,7),(23,8)):
    check(n,d)
for n,d in ((21,7),(24,8),(26,9)):
    check(n,d)
