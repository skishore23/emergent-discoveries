"""Direct replay, independently of the search and its bitset projection."""
from collections import Counter
import gzip
import hashlib
from itertools import product
import json
from pathlib import Path
from resource import getrusage, RUSAGE_SELF

here = Path(__file__).resolve().parent
root = here.parent / "benchmark"
pins = {
    "candidate_cert.json": "3aa1f36224fde842e3fcc11080e424b014ba68ab3d62e0e1eefe14c721a5b854",
    "upstream/data/side_codes.json.gz": "f2ea7024449d3ead04400230b39c5fbca54c667844a1a52c4d360a3e3e392db1",
    "upstream/data/bpz_seed.json": "fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8",
}
for name, digest in pins.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
cert = json.loads((root / "candidate_cert.json").read_bytes())
seed = json.loads((root / "upstream/data/bpz_seed.json").read_bytes())
with gzip.open(root / "upstream/data/side_codes.json.gz", "rt") as stream:
    labels = json.load(stream)["9"]
rows = [[ "BNADOHVZ".index(letter) for letter in row] for row in labels]
for i, j, f in cert["edits"]["9"]:
    rows[i][j] = f
assert len(rows) == 14189

digits = [tuple(map(int, (x % 7, x//7 % 7, x//49 % 7, x//343 % 7, x//2401)))
          for x in range(16807)]


def avoid(points, x):
    return all(any((a-b)%7 not in (0,1,6) for a,b in zip(digits[x], digits[y]))
               for y in points)


neutral = {x for x in seed["X"] if avoid(seed["PH"],x) and avoid(seed["PV"],x)}
a = {x for x in seed["X"] if not avoid(seed["PV"],x)}
d = {x for x in seed["X"] if not avoid(seed["PH"],x)}
old_private = {x for x,_ in seed["private_pairs"]}
factors = list(map(set, [set(seed["I0"])-old_private, neutral, a, d, old_private,
    seed["PH"], seed["PV"], neutral-{4092,15643}|{6494,15685}, *cert["factors"]]))


def phase(x):
    a0,b0,c0,d0,e0 = digits[x]
    y = a0 + 7*((2-c0)%7) + 49*e0 + 343*b0 + 2401*((2-d0)%7)
    return (not avoid(neutral,y), not avoid(a|d,y))


phase_counts = [Counter(map(phase,f)) for f in factors]


def combine(s,t):
    if s == (False,False) or t == (False,False):
        return False,False
    if s == (True,True) or t == (True,True):
        return True,True
    odd = s[1] ^ t[1]
    return not odd,odd


def counts(row):
    histogram = Counter({(True,False):1})
    for i in row:
        nxt = Counter()
        for s, ns in histogram.items():
            for t, nt in phase_counts[i].items():
                nxt[combine(s,t)] += ns*nt
        histogram = nxt
    return sum(histogram.values()), histogram[(False,False)] + histogram[(False,True)]


def word_score(w):
    s = True,False
    for x in w:
        s = combine(s,phase(x))
    return int(s in ((False,False),(False,True)))


def membership(w):
    return [i for i,row in enumerate(rows)
            if all(x in factors[f] for x,f in zip(w,row))]


def confusable_words(w, deleted):
    # Full Cartesian intersections are computed without a row hit-mask.
    hits = [[{y for y in f if not avoid([y],x)} for f in factors] for x in w]
    matched = []
    for i,row in enumerate(rows):
        pools = [at[f] for at,f in zip(hits,row)]
        if all(pools):
            for point in product(*pools):
                assert point in deleted, (i,point)
                matched.append((i,point))
    return sorted(matched)


witness = json.loads((here / "witness-03.json").read_bytes())
deleted = [(i,tuple(w)) for i,w in witness["deleted"]]
added = [(i,tuple(w)) for i,w in witness["inserted"]]
assert [i for i,_ in deleted] == [136,137]
assert [i for i,_ in added] == [137,136]
target, repair = [w for _, w in added]
assert target[:4]+target[6:] == (45,45,45,45,37,6110,24)
assert target[4:6] == (12277,13358)
assert all(target[j] == repair[j] for j in (0,1,2,3,6,7,8))
assert all(len(w)==9 and all(type(x) is int and 0<=x<16807 for x in w)
           for _,w in deleted+added)
assert len({w for _,w in deleted+added}) == 4
assert any(avoid([a0],b0) for a0,b0 in zip(target,repair))
for i,w in deleted:
    assert membership(w) == [i]
removed_words = {w for _,w in deleted}
for i,w in added:
    assert membership(w) == []
    hits = confusable_words(w, removed_words)
    print("insertion assigned to", i, "native incumbent hits", [r for r,_ in hits])
    if i == 137:
        assert hits == deleted
old_scores = [word_score(w) for _,w in deleted]
new_scores = [word_score(w) for _,w in added]
print("Q indicators old/new:", old_scores, new_scores)
J,Q = map(sum, zip(*(counts(row) for row in rows)))
assert (J,Q) == tuple(map(int,cert["sideCounts"]["9"]))
J1 = J+len(added)-len(deleted)
Q1 = Q+sum(new_scores)-sum(old_scores)
assert J1 == J and Q1 > Q
assert (J,Q,J1,Q1) == tuple(witness[k] for k in ("J_before","Q_before","J_after","Q_after"))
print("PASS: direct replay against",len(rows),"rows per insertion")
print("J:",J,"->",J1,"Q:",Q,"->",Q1)
print("peak RSS bytes on macOS:",getrusage(RUSAGE_SELF).ru_maxrss)
