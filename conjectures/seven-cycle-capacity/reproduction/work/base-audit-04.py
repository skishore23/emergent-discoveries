"""Check the two-leaf flat input and the pinned base relation at development scope."""
import hashlib
import itertools
from pathlib import Path

# Reuse only the pinned source loader and native geometry from the direct replay.
# run_path also replays the retained key-9 repair, without editing it.
import runpy
env = runpy.run_path(str(Path(__file__).resolve().with_name("verify-repair-03.py")))
factors, digits = env["factors"], env["digits"]
combine, phase = env["combine"], env["phase"]
root = env["root"]
path = root/"upstream/data/exchanges.txt"
assert hashlib.sha256(path.read_bytes()).hexdigest() == "6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131"

def t(x):
    a,b,c,d,e = digits[x]
    return (2-b)%7 + 7*d + 49*a + 343*((2-c)%7) + 2401*e

def near(x,y):
    return all((a-b)%7 in (0,1,6) for a,b in zip(digits[x],digits[y]))

for i,f in enumerate(factors[:7]):
    assert all(not near(x,y) for x,y in itertools.combinations(f,2))
labels = "BNADOHV"
rel = "BO BH BV NA ND NO NH NV AD AH DV".split()
for a,b in rel:
    assert all(not near(x,y) for x in factors[labels.index(a)] for y in factors[labels.index(b)])

import json
rules_path = root/"upstream/data/rules.json"
assert hashlib.sha256(rules_path.read_bytes()).hexdigest() == "074adea9b28907e5a14cb40a1f7f34509e6c0a99d103ad915cd8c6044e479e80"
s2 = json.loads(rules_path.read_bytes())["S2a"]
terms = s2["B"] + s2["O"]
tuples = [(set(map(t,factors[labels.index(a)])),set(map(t,factors[labels.index(b)]))) for a,b in terms]
original = {(x,y) for a,b in tuples for x in a for y in b}
assert len(original) == 134753 == sum(len(a)*len(b) for a,b in tuples)
assert all(any(frozenset((a,b)) in set(map(frozenset,rel)) for a,b in zip(u,v))
           for u,v in itertools.combinations(terms,2))

deletes, inserts = set(),set()
for line in path.read_text().splitlines():
    if line.startswith("#") or not line.strip():
        continue
    sign,x,y = line.split()
    assert sign in ("-","+")
    p = int(x),int(y)
    dest = deletes if sign=="-" else inserts
    assert p not in dest and all(0 <= x < 16807 for x in p)
    dest.add(p)
if not (deletes <= original and not (inserts & original)):
    for mode in ("identity", "forward", "inverse"):
        inv = {t(x):x for x in range(16807)}
        tr = {"identity":lambda x:x,"forward":t,"inverse":inv.__getitem__}[mode]
        for swap,fl,fr in itertools.product((False,True),repeat=3):
            flip = str.maketrans("ADHV","DAVH")
            tt = [tuple(reversed(w)) if swap else w for w in terms]
            mapped = [set(map(tr,f)) for f in factors]
            boxes = [(mapped[labels.index(a.translate(flip) if fl else a)],
                      mapped[labels.index(b.translate(flip) if fr else b)]) for a,b in tt]
            def test(points):
                return sum(any(x in f and y in g for f,g in boxes) for x,y in points)
            print(mode,swap,fl,fr,test(deletes),test(inserts),len(deletes),len(inserts))
    raise AssertionError("Physical exchange source orientation failed")
for x,y in inserts:
    for a,b in tuples:
        for u,v in itertools.product((z for z in a if near(z,x)),(z for z in b if near(z,y))):
            assert (u,v) in deletes
assert all(not (near(x,u) and near(y,v)) for (x,y),(u,v) in itertools.combinations(inserts,2))
d = (original-deletes)|inserts
# The exchanges file stores physical, already transformed words. Its Q is
# computed directly using the closed neighborhood of NN + (A union D)^2.
neutral = factors[1]
odd = factors[2]|factors[3]
keys = {x for a in d for x in a}
def flag(x):
    return any(near(x,y) for y in neutral),any(near(x,y) for y in odd)
flags = {x:flag(x) for x in keys}
q = sum(not ((flags[x][0] and flags[y][0]) or (flags[x][1] and flags[y][1])) for x,y in d)
assert (len(d),q)==tuple(map(int,env["cert"]["sideCounts"]["2"])), (len(d),q)
print("Key 2 physical exchange check:",len(deletes),len(inserts),"J,Q",len(d),q)
print("Base seven-family validity verified in native coordinates.")

target = tuple(env["witness"]["inserted"][0][1])
def flat_map(x):
    a,b,c,d,e = digits[x]
    return a + 7*((2-c)%7) + 49*e + 343*b + 2401*((2-d)%7)
physical = tuple(map(flat_map,target))
phase_word = list(map(flag,physical))
assert all(e != o for e,o in phase_word) and sum(o for e,o in phase_word)%2 == 1
assert 972 in factors[3] and 37 in factors[1] and "AN" in s2["A"]
print("Worked physical word at node 38, port N:", physical+(972,37))
