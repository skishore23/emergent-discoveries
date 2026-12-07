"""Exact algebraic audit of the two admitted native replay scripts."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json


@dataclass(frozen=True)
class Q:
    a: F = F(0)
    b: F = F(0)

    def __add__(x, y):
        return Q(x.a+y.a, x.b+y.b)

    def __neg__(x):
        return Q(-x.a, -x.b)

    def __sub__(x,y):
        return x + -y

    def __mul__(x, y):
        return Q(x.a*y.a+3*x.b*y.b, x.a*y.b+x.b*y.a)

    def __truediv__(x,y):
        norm = y.a*y.a-3*y.b*y.b
        return x*Q(y.a/norm,-y.b/norm)

    def __lt__(x,y):
        a,b = (x-y).a,(x-y).b
        if a >= 0 and b >= 0:
            return False
        if a <= 0 and b <= 0:
            return a < 0 or b < 0
        return a*a > 3*b*b if a < 0 else a*a < 3*b*b

    def __abs__(x):
        return -x if x < Q() else x

    def report(x):
        return [str(x.a),str(x.b)]


def q(n):
    return Q(F(n))


ZERO, ONE, ROOT = Q(), q(1), Q(F(0),F(1))


def total(values):
    return sum(values,ZERO)


def native_tour(tape, ticks):
    return tuple((tape >> tick) & 1 for tick in range(ticks))


def law(blocks,ticks):
    out = defaultdict(Q)
    assert total(w for w, _, _ in blocks) == ONE
    for w, left, right in blocks:
        assert not w < ZERO
        for row in (left,right):
            assert total(row.values()) == ONE and all(not p < ZERO for p in row.values())
        for first,(second,pb) in product(left,right.items()):
            # The first read emits four or fewer bits from a tour-local tape.
            # Branching at the cut uses the current block alone.
            pair = native_tour(first,ticks),native_tour(second,ticks)
            out[pair] += w*left[first]*pb
    return dict(out)


def audit(blocks,n):
    ticks = n.bit_length()-1
    out = law(blocks,ticks)
    atoms = [native_tour(i,ticks) for i in range(n)]
    target_atom = ONE/q(n)
    overlap = total(min(target_atom,out.get((i,i),ZERO)) for i in atoms)
    tv = total(abs(out.get((i,j),ZERO)-(target_atom if i == j else ZERO))
               for i,j in product(atoms,repeat=2))/q(2)
    marginals = [total(abs(total(p for pair,p in out.items() if pair[side] == i)-target_atom)
                       for i in atoms)/q(2) for side in (0,1)]
    assert total(out.values()) == ONE and tv == ONE-overlap
    return {'tv':tv.report(), 'overlap':overlap.report(),'marginal_tv':[x.report() for x in marginals],
            'positive_atoms':{''.join(map(str,i))+'|'+''.join(map(str,j)):p.report()
                              for (i,j),p in sorted(out.items())}}


def component_upper(x):
    k = isqrt(x)
    if k*k == x:
        return q(k)
    if x == 3:
        v = ROOT-ONE
        return ONE+v*v
    # Strict rational upper bounds suffice to certify the losing breakpoints.
    root_bound = {6:F(5,2),7:F(8,3),8:F(3)}[x]
    assert root_bound**2 > x
    return q(k+(root_bound-k)**2)


def fixture(n,m,groups,expected):
    free = []
    start = 0
    for roots in groups:
        mass = total(roots)
        row = {start+i:p/mass for i,p in enumerate(roots)}
        free.append((mass*mass/q(n),row,row))
        start += len(roots)
    report = {'free':audit(free,n)}
    assert report['free']['tv'] == expected.report()

    # Check the only possible mass vertices under the researcher's reduction.
    squares = [k*k for k in range(isqrt(n)+1)]
    vertices = set()
    for corner in product(squares,repeat=m-1):
        remainder = n-sum(corner)
        if remainder >= 0:
            vertices.add(tuple(sorted((*corner,remainder))))
    best = q(n)*(ONE-expected)
    assert all(not best < total(component_upper(x) for x in pattern) for pattern in vertices)
    winning = (1,3) if n == 4 else (1,3,4)
    assert winning in vertices and total(component_upper(x) for x in winning) == best

    # Verify the independent balance formula by constructing K unit clips and the tail.
    k = 2 if n == 4 else 4
    base,extra = divmod(k,m)
    tail_root = ROOT-ONE
    assert best == q(k)+tail_root*tail_root
    assert q((m-extra)*base**2+extra*(base+1)**2)+q(2*base)*tail_root+tail_root*tail_root == q(n)

    parts = [list(range(s,n,m)) for s in range(m)]
    calibrated = [(q(len(part))/q(n),{i:ONE/q(len(part)) for i in part}) for part in parts]
    bilateral = [(w,a,a) for w,a in calibrated]
    left = [(w,a,{min(a):ONE}) for w,a in calibrated]
    right = [(w,b,a) for w,a,b in left]
    for name,blocks in [('both',bilateral),('left_only',left),('right_only',right)]:
        result = audit(blocks,n)
        assert result['tv'] == (ONE-q(m)/q(n)).report()
        assert [x == ZERO.report() for x in result['marginal_tv']] == [
            name != 'right_only',name != 'left_only']
        report[name] = result
    report['breakpoints'] = sorted(vertices)
    report['cut_states'] = m
    return report


if __name__ == '__main__':
    print(json.dumps({'coefficients':'a + b sqrt(3)',
                      '4_2':fixture(4,2,[(ONE,), (ONE,ROOT-ONE)],(ROOT-ONE)/q(2)),
                      '8_3':fixture(8,3,[(ONE,ONE),(ONE,),(ONE,ROOT-ONE)],ROOT/q(4))},indent=2))
