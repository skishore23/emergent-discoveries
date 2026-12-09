"""Exact counterexample-guided synthesis over a finite threshold alphabet."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
from time import perf_counter_ns, process_time_ns
import json


ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
FACES = (ZERO, (-1,1,0,0), (1,0,2,0), (-1,0,2,0), (1,0,0,2), (-1,0,0,2), (0,-1,1,1))
FACES = ((0,1,0,0), *FACES[1:])
MASSES = ((2,0,-4,0), (2,0,0,-4), (2,-4,0,4), (2,-4,4,0))


def rule_options(own):
    flat = tuple((x, y) for x,y in product(range(4),repeat=2) if 1 <= abs(y-x) <= 2)
    for candidate in product(*[( (2,3), ) if j==own else flat for j in range(3)]):
        density = [sum(F(1,abs(y-x)) for x,y in candidate if min(x,y)<=i<max(x,y))
                   for i in range(3)]
        if density==[1,1,1]:
            yield candidate


def case_pairs(mode):
    if mode=="products":
        return ((((0,MASSES[0]),(1,MASSES[1])),
                 ((0,MASSES[0]),(2,MASSES[3])),
                 ((2,MASSES[2]),(1,MASSES[1]))),)
    return tuple((((x,MASSES[0]),(y,MASSES[1])),) for x,y in combinations(range(3),2))


def compile_case(table, pairs):
    phases=[]
    for j in range(3):
        events=[]
        for pair in pairs:
            lower, upper = [ZERO], [ONE]
            for role, mass in pair:
                at_zero, at_one = table[role][j]
                slope = at_one-at_zero
                crossing=(F(mass[0]-at_zero,slope), *(F(v,slope) for v in mass[1:]))
                (lower if slope>0 else upper).append(crossing)
            events.append((tuple(lower),tuple(upper)))
        phases.append(tuple(events))
    return tuple(phases)


def eval_form(form, point):
    return form[0]+sum(a*b for a,b in zip(form[1:],point))


def lengths(problem, point):
    values = []
    for phase in problem:
        intervals = sorted((max(eval_form(f,point) for f in lo),
                            min(eval_form(f,point) for f in hi)) for lo,hi in phase)
        end = length = 0
        for lo,hi in intervals:
            if hi>max(end,lo):
                length+=hi-max(end,lo)
                end=hi
        values.append(length)
    return tuple(values)


def canon(form):
    den = lcm(*(F(v).denominator for v in form))
    integers = [int(v*den) for v in form]
    factor = gcd(*integers)
    if next(v for v in integers if v)<0:
        factor=-factor
    return tuple(v//factor for v in integers)


def planes(problem):
    result={canon(face) for face in FACES}
    for phase in problem:
        forms=sorted({f for lo,hi in phase for f in (*lo,*hi)})
        for x,y in combinations(forms,2):
            diff=tuple(a-b for a,b in zip(x,y))
            if any(diff[1:]):
                result.add(canon(diff))
    return tuple(sorted(result))


def cross(u,v):
    a,b,c=u
    d,e,f=v
    return b*f-c*e,c*d-a*f,a*e-b*d


def point_at(rows):
    a,*u=rows[0]
    b,*v=rows[1]
    c,*w=rows[2]
    U,V,W=cross(v,w),cross(w,u),cross(u,v)
    det=sum(i*j for i,j in zip(u,U))
    if det==0:
        return None
    numer=tuple(-(a*i+b*j+c*k) for i,j,k in zip(U,V,W))
    if det<0:
        numer=tuple(-i for i in numer)
        det=-det
    p,x,y=numer
    if 0<=p<=det and abs(2*x)<=det and abs(2*y)<=det and x+y<=p:
        return tuple(F(v,det) for v in numer)
    return None


@dataclass
class SearchTotals:
    tables: int = 0
    complete_checks: int = 0
    remembered_checks: int = 0
    feasible_vertices_checked: int = 0


def synthesize(mode, retain_witnesses):
    options=tuple(tuple(rule_options(i)) for i in range(3))
    cases=case_pairs(mode)
    remembered=[]
    rejected=[]
    totals=SearchTotals()
    for ordinal,table in enumerate(product(*options),start=1):
        totals.tables+=1
        problems=[compile_case(table,case) for case in cases]
        witness=None
        for case_id,point in remembered:
            totals.remembered_checks+=1
            if sum(lengths(problems[case_id],point))>4*point[0]:
                witness=(case_id,point,"remembered")
                break
        if witness is None:
            checked=[]
            for case_id,problem in enumerate(problems):
                totals.complete_checks+=1
                chart=planes(problem)
                vertices=set()
                for tri in combinations(chart,3):
                    point=point_at(tri)
                    if point is None or point in vertices:
                        continue
                    vertices.add(point)
                    totals.feasible_vertices_checked+=1
                    if sum(lengths(problem,point))>4*point[0]:
                        witness=(case_id,point,"new")
                        break
                if witness is not None:
                    if retain_witnesses:
                        remembered.append((case_id,point))
                    break
                checked.append({"planes":chart,
                                "vertices":[list(map(str,p)) for p in sorted(vertices)]})
            if witness is None:
                return {"mode":mode,"retain_witnesses":retain_witnesses,"table":table,
                        "candidate_count":len(options[0])*len(options[1])*len(options[2]),
                        "candidate_ordinal":ordinal,"totals":vars(totals),
                        "certificates":checked,"rejected":rejected}
        case,point,source=witness
        rejected.append({"ordinal":ordinal,"case":case,"vertex":list(map(str,point)),
                         "source":source,"total_length":str(sum(lengths(problems[case],point)))})
    raise ValueError("no certified table exists in the declared template class")


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=("products","single-pair"))
    ap.add_argument("certificate",type=Path)
    ap.add_argument("--erase-witnesses",action="store_true")
    args=ap.parse_args()
    start, cpu=perf_counter_ns(),process_time_ns()
    result=synthesize(args.mode,not args.erase_witnesses)
    result["elapsed_ns"]=perf_counter_ns()-start
    result["cpu_ns"]=process_time_ns()-cpu
    args.certificate.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k not in ("certificates","rejected")}))


if __name__=="__main__":
    main()
