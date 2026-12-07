"""Original support-rank and witness checks on the frozen independent families."""

from itertools import product
import json
from pathlib import Path
from random import Random
import sys

from affine_reference import affine_model, affine_spaces, dimension, modular_rank, representative_equations
from kernel_reference import affine_counts, brute_extension, brute_support, literal_rank_from_coeffs
from kernel_cases import normalized_period
from unrestricted_reference import (
    boolean_rank, extension_nine_power, extension_nine_rank, indicator,
    lower_rank, power_bound, prime_field_power,
)


SEED=31720261207


def native_records(rng,width,mask,budget):
    all_spaces=sorted(affine_spaces(width))
    chosen=rng.sample(all_spaces,min(len(all_spaces),10))
    chosen.extend([0,*chosen[:2]])
    records=[{"id":f"named-{i*17+3}","equations":representative_equations(width,s)}
             for i,s in enumerate(chosen)]
    queries=[]
    contexts=[([],[]),([[0,1]],[]),([],[[0,1]])]
    contexts.extend((representative_equations(width,rng.choice(all_spaces)),
                     representative_equations(width,rng.choice(all_spaces)) if i%4==0 else [])
                    for i in range(12))
    for i,(added,common) in enumerate(contexts):
        removed=[x["id"] for x in rng.sample(records,i%(budget+1))]
        context=affine_model(width,added+common)
        expected=None
        for s,record in zip(chosen,records,strict=True):
            effective=s&context
            if record["id"] not in removed and effective and mask[dimension(effective)]:
                expected={"id":record["id"],"mask":effective}
                break
        queries.append({"continuation":added,"common":common,"withdraw":removed,"expected":expected})
    return records,queries


def exact_tiny(matrix,prime):
    cells=[(i,j) for i,row in enumerate(matrix) for j,value in enumerate(row) if value]
    trial=[list(row) for row in matrix]
    optimum=len(matrix)
    witness=None
    for amplitudes in product(range(1,prime),repeat=len(cells)):
        for (i,j),value in zip(cells,amplitudes,strict=True):
            trial[i][j]=value
        r=modular_rank(trial,prime)
        if witness is None or r<optimum:
            optimum=r
            witness=[row[:] for row in trial]
    return {"rank":optimum,"witness":witness}


def registration():
    yield "zero-ambient-zero-mask",0,[0],3,1
    yield "zero-ambient-one-point",0,[1],3,1
    yield "tiny-diagonal-and-cross",1,[1,0],3,1
    yield "tiny-only-full-dimension",1,[0,1],3,1
    yield "tiny-every-nonempty",1,[1,1],3,1
    yield "point-only-sharp-hadamard-strengthening",3,[1,0,0,0],3,1
    yield "periodic-odd",4,[0,1,0,1,0],3,1
    yield "late-failure-of-odd-period",4,[0,1,0,1,1],3,1
    yield "two-accepted-ranges",4,[1,1,0,0,1],5,1
    yield "swapped-width-four-residue",4,[0,0,1,1,0],7,1
    yield "late-single-acceptance",4,[0,0,0,0,1],3,1
    yield "first-dimension-one-not-zero",3,[0,1,0,0],3,1
    yield "extension-point-and-total",2,[1,0,1],3,2
    yield "extension-odd",3,[0,1,0,1],3,2
    yield "extension-adjacent-levels",3,[0,0,1,1],3,2
    yield "entire-empty-width-four-relation",4,[0,0,0,0,0],7,1


def period_description(name,prime):
    definitions={
        "zero-ambient-zero-mask":([], [0]),
        "periodic-odd":([], [0,1]),
        "late-failure-of-odd-period":([0,1,0,1,1], [1,0]),
        "two-accepted-ranges":([], [1,1,0,0]),
        "large-fixed-period":([], [0,1,0]),
        "large-isolated-first-dimension":([1], [0]),
        "large-excluded-tail-word":([], [1,1,0,0,0,0,0]),
    }
    if name not in definitions:
        return None
    prefix,suffix=definitions[name]
    order=next(i for i in range(1,prime) if pow(2,i,prime)==1)
    basis,reason=normalized_period(prefix,suffix,prime,order)
    growth="zero" if not any(prefix+suffix) else "singly_exponential" if reason is None else "superexponential"
    return {"prefix":prefix,"word":suffix,"growth":growth}


def main():
    rng=Random(SEED)
    groups=[]
    for name,width,mask,p,e in registration():
        bool_matrix=indicator(width,mask)
        rank=boolean_rank(width,mask,p)
        assert rank==modular_rank(bool_matrix,p)
        first=next((i for i,bit in enumerate(mask) if bit),None)
        diagonal=0 if first is None else affine_counts(width,first)
        lower=max(diagonal,lower_rank(rank,p,e))
        assert power_bound(lower,p,e)>=rank
        if e==1:
            invariant=brute_support(mask,p,lambda c:literal_rank_from_coeffs(width,c))
        else:
            invariant=brute_extension(mask,p,e,lambda c:literal_rank_from_coeffs(width,c))
        exact=exact_tiny(bool_matrix,p) if width<=1 and e==1 else None
        if exact is not None:
            assert lower<=exact["rank"]<=invariant["objective"]
        asymmetric=None
        if (width<=2 and rank>0) or e==2:
            q=p**e
            matrix=[[rng.randrange(1,q) if entry else 0 for entry in row] for row in bool_matrix]
            if e==1:
                actual=modular_rank(matrix,p)
                recovered=prime_field_power(matrix,p)
            else:
                actual=extension_nine_rank(matrix)
                recovered=extension_nine_power(matrix,q-1)
            assert recovered==bool_matrix and actual>=lower
            asymmetric={"matrix":matrix,"rank":actual}
        b=2 if width>=2 else 1
        records,queries=native_records(rng,width,mask,b)
        groups.append({"id":name,"width":width,"mask":mask,"prime":p,"degree":e,
                       "boolean_rank":rank,"diagonal":diagonal,"raw_power_lower":lower_rank(rank,p,e),
                       "lower":lower,"invariant_upper":invariant["objective"],
                       "exact_small":exact,"asymmetric":asymmetric,
                       "period_description":period_description(name,p),
                       "budget":b,"records":records,"queries":queries})
    for name,width,p,mask in (
        ("large-fixed-period",24,7,[int(d%3==1) for d in range(25)]),
        ("large-isolated-first-dimension",64,3,[1]+[0]*64),
        ("large-excluded-tail-word",29,5,[int(d%7 in (0,1)) for d in range(30)]),
    ):
        rank=boolean_rank(width,mask,p)
        diagonal=affine_counts(width,mask.index(1))
        power=lower_rank(rank,p,1)
        groups.append({"id":name,"width":width,"mask":mask,"prime":p,"degree":1,
                       "boolean_rank":rank,"diagonal":diagonal,"raw_power_lower":power,
                       "lower":max(diagonal,power),"invariant_upper":None,"exact_small":None,
                       "period_description":period_description(name,p),"asymmetric":None,
                       "budget":0,"records":[],"queries":[]})
    with Path(sys.argv[1]).open("x") as output:
        json.dump({"seed":SEED,"cases":groups},output,separators=(",",":"))
        output.write("\n")


if __name__=="__main__":
    main()
