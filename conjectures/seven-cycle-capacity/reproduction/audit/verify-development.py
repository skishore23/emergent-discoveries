"""Replay the two fixed native side-book obstructions from a pinned source bundle."""
import gzip
import hashlib
import json
import sys
from functools import cache
from math import prod
from pathlib import Path

source = Path(sys.argv[1])
manifest = json.loads((Path(__file__).parent.parent / "upstream-sources.json").read_text())
for name, record in manifest.items():
    assert hashlib.sha256((source / name).read_bytes()).hexdigest() == record["sha256"], name
cert = json.loads((source / "candidate_cert.json").read_text())
seed = json.loads((source / "upstream/data/bpz_seed.json").read_text())
with gzip.open(source / "upstream/data/side_codes.json.gz", "rt") as words:
    books = json.load(words)

@cache
def digits(p):
    return tuple(p // 7**i % 7 for i in range(5))

def near(p, q):
    return all((i - j) % 7 in (0, 1, 6) for i, j in zip(digits(p), digits(q)))

def hits(p, factor):
    return tuple(q for q in factor if near(p, q))

def word_near(x, y):
    assert len(x) == len(y)
    return all(near(a, b) for a, b in zip(x, y))

o = {pair[0] for pair in seed["private_pairs"]}
neutral, odd_a, odd_d = [], [], []
for point in seed["X"]:
    h = bool(hits(point, seed["PH"]))
    v = bool(hits(point, seed["PV"]))
    if not (h or v):
        neutral.append(point)
    if v:
        odd_a.append(point)
    if h:
        odd_d.append(point)

factors = [
    [p for p in seed["I0"] if p not in o], neutral, odd_a, odd_d, sorted(o),
    seed["PH"], seed["PV"],
    [p for p in neutral if p not in {4092, 15643}] + [6494, 15685],
] + cert["factors"]

def rows(k):
    answer = [["BNADOHVZ".index(ch) for ch in word] for word in books[str(k)]]
    for row, col, factor in cert["edits"][str(k)]:
        answer[row][col] = factor
    return answer

p, q = 10219, 12277
assert set(factors[21]) - set(factors[22]) == {p}
assert set(factors[22]) - set(factors[21]) == {q}
assert near(p, q)

def assess(k, row_id, slot, expected, expected_hits):
    book = rows(k)
    target = book[row_id]
    assert target == expected and target[slot] == 21
    pool = [factors[f] for f in target]
    pool[slot] = [q]
    signatures = []
    for column in pool:
        signatures.append({i for i, f in enumerate(factors) if any(hits(x, f) for x in column)})
    found = [i for i, row in enumerate(book) if all(f in mask for f, mask in zip(row, signatures))]
    assert found == expected_hits
    return book, target, len(book), found

book8, row8, n8, hits8 = assess(8, 4, 2, [2, 7, 21, 13, 13, 13, 5, 0], [4, 3597, 3602])
assert book8[3597] == [2, 1, 14, 0, 13, 13, 5, 0]
assert book8[3602] == [2, 1, 14, 5, 13, 13, 5, 0]
assert hits(q, factors[14]) == (14733,)
assert all(hits(x, factors[1]) for x in factors[7])
assert all(hits(x, factors[0]) or hits(x, factors[5]) for x in factors[13])

book9, row9, n9, hits9 = assess(9, 137, 4, [0, 0, 0, 0, 21, 14, 1, 6, 2], [136, 137])
assert book9[136] == [0, 0, 0, 0, 14, 24, 1, 6, 2]
cross = {x: hits(x, factors[24]) for x in factors[14]}
assert {x: v for x, v in cross.items() if v} == {
    13158: (15910,), 13358: (16046,), 14733: (12277,)
}
assert n9 == 14189

def flag(x):
    a, b, c, d, e = digits(x)
    image = sum((v % 7) * 7**i for i, v in enumerate((a, 2-c, e, b, 2-d)))
    return bool(hits(image, factors[1])), bool(hits(image, odd_a + odd_d))

even, odd, double = (True, False), (False, True), (True, True)
assert flag(p) == double and flag(q) == odd
assert set(x for x in factors[14] if flag(x) in {even, odd}) == {x for x,v in cross.items() if v}
assert all(flag(x) == double for x in factors[14] if not cross[x])

parities = [1, 0]
for i, f in enumerate(row9):
    if i == 4:
        continue
    options = [sum(flag(x) == state for x in factors[f]) for state in (even, odd)]
    parities = [parities[0]*options[0]+parities[1]*options[1],
                parities[1]*options[0]+parities[0]*options[1]]
allowed = sum(not v for v in cross.values()) * prod(len(factors[f]) for i, f in enumerate(row9) if i not in {4,5})
assert parities[0] == 153_967_751_117_360
assert allowed == 18_698_427_723_383_632

old = (45,45,45,45,10219,13158,37,10708,24)
candidate = (45,45,45,45,12277,13158,37,10708,24)
blocker = (45,45,45,45,14733,15910,37,10708,24)
assert all(x in factors[f] for x,f in zip(old,row9))
assert all(x in factors[f] for x,f in zip(blocker,book9[136]))
assert word_near(candidate,old) and word_near(candidate,blocker) and not word_near(old,blocker)
assert all(flag(x) == even for i,x in enumerate(old) if i != 4)
print(json.dumps({
    "40d_rows": n8, "40d_rows_hit": hits8, "40d_contexts_all_have_external_blocker": True,
    "45d_rows": n9, "45d_rows_hit": hits9, "45d_favorable_contexts_all_have_external_blocker": True,
    "45d_infeasible_uniform_Q_increase": parities[0],
    "45d_unblocked_contexts_with_zero_Q_change": allowed,
    "native_three_word_witness_pass": True,
    "scope": "Two fixed substitutions with deletion-only repair at equal side-book mass"
},indent=2))
