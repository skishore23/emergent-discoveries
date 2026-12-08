"""Independently check the finite hypotheses of the common-context repair."""
import contextlib
import io
import itertools
import json
import runpy
import sys
from functools import cache
from pathlib import Path

poly = json.loads(Path(sys.argv[2]).read_text())
prior = Path(__file__).resolve().with_name("verify-development.py")
with contextlib.redirect_stdout(io.StringIO()):
    raw = runpy.run_path(str(prior))
    integer_control = runpy.run_path(sys.argv[3])

factors, book = raw["factors"], raw["book9"]
near, flag = raw["near"], cache(raw["flag"])
stationary = (0, 1, 2, 3, 6, 7, 8)
signature = [book[136][i] for i in stationary]
assert signature == [book[137][i] for i in stationary] == [0, 0, 0, 0, 1, 6, 2]
for f in set(signature):
    assert all(not near(a, b) for a, b in itertools.combinations(factors[f], 2))

@cache
def intersects(left, right):
    return any(near(x, y) for x in factors[left] for y in factors[right])

removed = {136:(14733, 16046),137:(10219, 13358)}
added = [(12277, 13358), (2385, 16040)]
assert not all(near(a,b) for a,b in zip(*added))
for row, pair in removed.items():
    assert all(point in factors[book[row][i]] for point,i in zip(pair,(4,5)))

result = []
for pair, expected in zip(added, ({136,137},{136}), strict=True):
    hit_by_row = {}
    for i, row in enumerate(book):
        moving = [tuple(x for x in factors[row[j]] if near(point,x)) for j,point in zip((4,5),pair)]
        if all(moving) and all(intersects(f,row[j]) for j,f in zip(stationary,signature)):
            assert [row[j] for j in stationary] == signature
            assert moving == [(x,) for x in removed[i]]
            assert pair != removed[i]
            hit_by_row[i] = [m[0] for m in moving]
    assert set(hit_by_row) == expected
    result.append(hit_by_row)

def scores(pair):
    values = [flag(x) for x in pair]
    return [
        int((False,False) in values or ((True,True) not in values and
            (values.count((False,True))+parity) % 2 == 1))
        for parity in (0,1)
    ]

assert [scores(pair) for pair in (*removed.values(), *added)] == [[1,0],[0,0],[0,1],[0,0]]
even, odd = 1, 0
for index in signature:
    e = sum(flag(x) == (True,False) for x in factors[index])
    o = sum(flag(x) == (False,True) for x in factors[index])
    even, odd = even*e+odd*o, even*o+odd*e
assert odd == poly["family_contexts_including_singleton"] == 65_022_604_413_264

coefficients = list(map(int,poly["coefficients_low_to_high"]))
assert len(coefficients) == 9 and min(coefficients) > 0
evaluate = integer_control["evaluate"]
# Every occurrence of x consumes a distinct 45-coordinate flat factor
# in each expanded 700-coordinate product. The degree is at most 15.
points = [*range(16), odd]
for x in points:
    assert sum(c*x**i for i,c in enumerate(coefficients)) == evaluate(x)[0]
mass = evaluate(odd)[0]
assert mass == int(poly["conditional_family_mass"]) > evaluate(1)[0]
q = poly["root_floor_integer"]
assert q**700 < mass*10**21000 < (q+1)**700
print(json.dumps({
    "candidate_words_and_exhaustive_source_row_incidence":result,
    "disjoint_odd_contexts":odd,
    "score_per_odd_context":1,
    "disjoint_even_contexts_with_score_loss":even,
    "ordinary_integer_recurrence_cross_checks":points,
    "exact_new_M":str(mass),
    "exact_delta_from_singleton":str(mass-evaluate(1)[0]),
    "strict_root_floor_integer":q
},indent=2))
