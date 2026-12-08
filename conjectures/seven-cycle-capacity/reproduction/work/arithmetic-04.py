"""Cycle 04 scalar diagnostic only. It does not construct a record certificate."""
import gzip
import hashlib
import json
from collections import Counter
from math import prod
from pathlib import Path

root = Path(__file__).resolve().parent.parent / "benchmark"
pins = {
    "candidate_cert.json": "3aa1f36224fde842e3fcc11080e424b014ba68ab3d62e0e1eefe14c721a5b854",
    "upstream/data/rectangles.json.gz": "3ce42a57757da666b9ed07b705b023d28907be6bf02f97636f247e7f3092055c",
    "upstream/data/rules.json": "074adea9b28907e5a14cb40a1f7f34509e6c0a99d103ad915cd8c6044e479e80",
}
for k,v in pins.items():
    assert hashlib.sha256((root/k).read_bytes()).hexdigest() == v
data = root/"upstream/data"
rect = json.loads(gzip.decompress((data/"rectangles.json.gz").read_bytes()))
rules = json.loads((data/"rules.json").read_bytes())
cert = json.loads((root/"candidate_cert.json").read_bytes())
labels = "BNADOHV"
flip = str.maketrans("ADHV","DAVH")
rel = {frozenset(x) for x in "BO BH BV NA ND NO NH NV AD AH DV".split()}


def separated(a,b):
    return any(frozenset((x,y)) in rel for x,y in zip(a,b))


for rule in ("S2a","S3b"):
    for i in labels:
        for j in labels:
            if i == j or frozenset((i,j)) in rel:
                for a in rules[rule][i]:
                    for b in rules[rule][j]:
                        if i != j or a != b:
                            assert separated(a,b), (rule,i,j,a,b)
assert len(set(rules["K4a"])) == len(rules["K4a"])
assert all(separated(a,b) for i,a in enumerate(rules["K4a"]) for b in rules["K4a"][:i])


def subst(rule,children):
    return {p:sum(prod(c[q] for c,q in zip(children,w)) for w in rule[p]) for p in labels}


def evaluate(delta):
    sizes = []
    widths = []
    ordinary = []
    consumers = []
    side = {int(k):tuple(map(int,v)) for k,v in cert["sideCounts"].items()}
    j,q = side[9]
    side[9] = j,q+delta
    for i,(op,*args) in enumerate(rect["nodes"]):
        if op=="b":
            s = dict(zip(labels,(359,322,19,26,8,8,8)))
            width,ord_ = 5,True
        elif op=="f":
            a, = args
            s = {p:sizes[a][p.translate(flip)] for p in labels}
            width,ord_ = widths[a],ordinary[a]
        else:
            l,r,*rest = args
            a,b = sizes[l],sizes[r]
            width = widths[l]+widths[r]
            ord_ = op=="p" and ordinary[l] and ordinary[r]
            s = subst(rules["S2a"],[a,b])
            if op=="h":
                middle,hm,vm = rest
                assert widths[middle] == widths[l]
                source = sizes[middle]
                def split(mode,branch):
                    if mode=="own":
                        return a["N"]+a["A"]+a["D"],a["A"]+a["D"]
                    assert ordinary[l] and widths[l]%5==0
                    k = widths[l]//5
                    if k==9:
                        consumers.append((i,l,r,middle,branch))
                    return side[k]
                jh,qh = split(hm,"H")
                jv,qv = split(vm,"V")
                s.update(N=source["N"]*b["N"]+qh*b["D"]+qv*b["A"],
                         A=source["A"]*b["N"]+(jh-qh)*b["D"],
                         D=source["D"]*b["N"]+(jv-qv)*b["A"])
        assert min(s.values())>=0
        sizes.append(s); widths.append(width); ordinary.append(ord_)
    reps = [
        sizes[ids[0]] if len(ids)==1 else subst(rules["S3b"],[sizes[i] for i in ids])
        for ids in rect["representations"]
    ]
    ports = [reps[r][a] for r,a in rect["tokens"]]
    mass = 0
    rectangles = 0
    for *pre, template in rect["parents"]:
        for t in rect["templates"][template]:
            path = pre+rect["tail_triples"][t]
            mass += prod(ports[p] for p in path)
            rectangles += 1
    assert rectangles==22001
    return mass,sizes,ports,consumers


witness_path = Path(__file__).with_name("witness-03.json")
witness_bytes = witness_path.read_bytes()
assert hashlib.sha256(witness_bytes).hexdigest() == "56b4377863001b99bd6bb76524c7c5fb16e79daa57737cd23ba2e2cd6f41686f"
witness = json.loads(witness_bytes)
assert list(cert["sideCounts"]["9"]) == [str(witness["J_before"]),str(witness["Q_before"])]
assert witness["J_after"] == witness["J_before"]
delta = witness["Q_after"] - witness["Q_before"]
assert delta == 1
baseline,b,p,c = evaluate(0)
candidate,a,q,c2 = evaluate(delta)
assert baseline==int(cert["M"]) and c==c2
print("consumer tuples (node,left,right,neutral-source,branch):", c)
print("direct width-45 left frames:",dict(Counter(row[1] for row in c)))
print("changed raw nodes:",sum(x!=y for x,y in zip(a,b)))
print("changed terminal ports:",sum(x!=y for x,y in zip(p,q)))
print("BASE =",baseline)
print("DELTA =",candidate-baseline)
print("FORMAL MASS =",candidate)
scale = 10**21000
origin = int(cert["root"].replace(".",""))
assert origin**700 < baseline*scale < (origin+1)**700
target = candidate*scale
assert target > (origin+1)**700
# Binary search above the prior verified floor, using only exact integers.
lo,hi = origin,origin+1
while hi**700 < target:
    hi = origin+2*(hi-origin)
while hi-lo > 1:
    mid = (hi+lo)//2
    if mid**700 < target:
        lo = mid
    else:
        hi = mid
assert lo**700 < target < hi**700
print("700th-root interval at scale 10^30:",lo,hi)
