"""Exact finite neighborhood profiles for the Methods50 counting obstruction."""
from itertools import combinations, product

def profiles(n):
    degrees = set()
    tested = 0
    # Positive minimum outdegree guarantees a cycle. A shortest one has no chord.
    for length in range(4, n + 1):
        pairs = [e for e in combinations(range(n), 2) if e[1] >= length]
        seed = [0] * n
        for i in range(length):
            seed[i] = 1 << ((i + 1) % length)
        out = seed.copy()
        incoming = [sum(1 << u for u in range(n) if out[u] & (1 << v)) for v in range(n)]
        def visit(at):
            nonlocal tested
            if at == len(pairs):
                tested += 1
                if all(out):
                    degrees.add(tuple(sorted(x.bit_count() for x in out)))
                return
            u,v = pairs[at]
            visit(at + 1)
            for x,y in ((u,v),(v,u)):
                if not (out[y] & incoming[x]):
                    out[x] |= 1 << y
                    incoming[y] |= 1 << x
                    visit(at + 1)
                    out[x] ^= 1 << y
                    incoming[y] ^= 1 << x
        visit(0)
    return sorted(degrees),tested

for d in (4,5,6,7):
    seqs, tested = profiles(d)
    farthest = None
    for a,b in product(seqs,repeat=2):
        eligible = sum(x+y >= d+1 for x,y in product(a,b))
        necessary = max(d*d-2*sum(a),d*d-2*sum(b))
        item = (eligible-necessary, a, b, eligible, necessary)
        if farthest is None or item > farthest:
            farthest = item
    print(d,"triangle-free completions",tested,"profiles",len(seqs))
    print("max capacity minus required and its witness",farthest)

    if d == 7:
        min2 = [a for a in seqs if a[0] >= 2]
        print("n=20 local min 2 profiles",min2)
        print("n=20 max capacity minus required",max(
            (sum(x+y >= 9 for x,y in product(a,b)) - max(56-2*sum(a),56-2*sum(b)), a,b)
            for a,b in product(min2,repeat=2)))
