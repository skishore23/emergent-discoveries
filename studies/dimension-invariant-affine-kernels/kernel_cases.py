"""Sealed classification and original-affine verification inputs."""

import json
from pathlib import Path
from random import Random
import sys

from affine_reference import affine_model, affine_spaces, dimension, representative_equations
from kernel_reference import (
    brute_extension, brute_support, degree, literal_kernel_rank,
    literal_rank_from_coeffs, literal_transform,
)


SEED = 31620261207


def normalized_period(prefix, suffix, prime, order):
    size=len(suffix)
    primitive=next(q for q in range(1,size+1) if size%q==0
                   and all(suffix[i]==suffix[i%q] for i in range(size)))
    base=[suffix[(i-len(prefix))%primitive] for i in range(primitive)]
    if any(value!=base[i%primitive] for i,value in enumerate(prefix)):
        return None,"strict-prefix"
    residue=primitive
    scale=1
    while residue%prime==0:
        residue//=prime
        scale*=prime
    if order%residue:
        return None,"excluded-period"
    return [base[i%primitive] for i in range(order*scale)],None


def predicate(prefix,suffix,index):
    return prefix[index] if index<len(prefix) else suffix[(index-len(prefix))%len(suffix)]


def catalogue_tests(rng,width,prefix,suffix,budget):
    pool=sorted(affine_spaces(width))
    masks=rng.sample(pool,min(len(pool),8))
    masks.extend([0,(1 << (1<<width))-1,*masks[:2]])
    records=[{"id":f"original-{i*11+3}","equations":representative_equations(width,m)}
             for i,m in enumerate(masks)]
    contexts=[([],[]),([[0,1]],[]),([],[[0,1]]),([[0,0]],[])]
    contexts.extend((representative_equations(width,rng.choice(pool)),
                     representative_equations(width,rng.choice(pool)) if i%3==0 else [])
                    for i in range(19))
    queries=[]
    for i,(added,common) in enumerate(contexts):
        withdrawn=[rec["id"] for rec in rng.sample(records,i%(budget+1))]
        ctx=affine_model(width,added+common)
        answer=None
        for row,mask in zip(records,masks,strict=True):
            ans=ctx & mask
            if row["id"] not in withdrawn and ans and predicate(prefix,suffix,dimension(ans)):
                answer={"id":row["id"],"mask":ans}
                break
        queries.append({"continuation":added,"common":common,"withdraw":withdrawn,"expected":answer})
    return records,queries


def binary_word(width,positions):
    return [int(i in positions) for i in range(width)]


def schedules():
    yield "constant-zero",3,2,[],[0],3
    yield "constant-one-width-four",3,2,[],[1],4
    yield "binary-with-phase",3,2,[1,0,1],[0,1],4
    yield "same-period-redundant-word",3,2,[],[0,1,0,1,0,1],4
    yield "odd-preperiod-against-zero-tail",3,2,[0,0,0,1],[0],3
    yield "one-changed-prefix",3,2,[1,0],[0,1],4
    yield "excluded-five-period",3,2,[],[1,0,1,0,0],4
    yield "genuine-six-period",3,2,[],[0,1,1,1,0,1],4
    yield "genuine-eighteen-period",3,2,[],binary_word(18,{0,7,13}),3
    yield "genuine-twenty-period",5,4,[],binary_word(20,{0,4,11,17}),4
    yield "missing-factor-of-four",5,4,[],[1,0,0],2
    yield "prime-seven-mixed-period",7,3,[],binary_word(21,{0,1,8,17}),3
    yield "prime-seven-period-two",7,3,[],[0,1],3
    yield "short-width-proper-tail",5,4,[0,1,0,0],[1],0
    yield "empty-variable-set-accepted",7,3,[],[1],0


def main():
    rng=Random(SEED)
    cases=[]
    for name,p,m,prefix,suffix,n in schedules():
        word,reason=normalized_period(prefix,suffix,p,m)
        degree_record=None if word is None else brute_support(word,p,degree)
        visible=[predicate(prefix,suffix,i) for i in range(n+1)]
        finite=brute_support(visible,p,lambda c:literal_rank_from_coeffs(n,c))
        indicator=literal_rank_from_coeffs(n,literal_transform(visible,p))
        assert literal_kernel_rank(n,finite["amplitudes"],p)==finite["objective"]
        assert literal_kernel_rank(n,visible,p)==indicator
        budget=2 if n>=2 else 1
        records,queries=catalogue_tests(rng,n,prefix,suffix,budget)
        cases.append({"id":name,"prime":p,"order":m,"prefix":prefix,"period":suffix,"width":n,
                      "basis_period":None if word is None else len(word),
                      "asymptotic_degree":None if degree_record is None else degree_record["objective"],
                      "classification_failure":reason,
                      "finite_rank_oracle":finite,"indicator_rank":indicator,
                      "budget":budget,"records":records,"queries":queries})
    for name,modulus,n in (("same-characteristic-prime-field",[0,1],4),
                           ("same-characteristic-extension-field",[1,0,1],3)):
        p,m = 3,2
        suffix = [0,1,1,1,1,1]
        extension = len(modulus)-1
        degree_record = brute_extension(suffix,p,extension,degree)
        visible = suffix[:n+1]
        finite = brute_extension(visible,p,extension,lambda c:literal_rank_from_coeffs(n,c))
        indicator = literal_rank_from_coeffs(n,literal_transform(visible,p))
        records,queries = catalogue_tests(rng,n,[],suffix,2)
        cases.append({"id":name,"prime":p,"order":m,"modulus":modulus,"prefix":[],"period":suffix,
                      "width":n,"basis_period":len(suffix),"asymptotic_degree":degree_record["objective"],
                      "classification_failure":None,"finite_rank_oracle":finite,"indicator_rank":indicator,
                      "budget":2,"records":records,"queries":queries})
    with Path(sys.argv[1]).open("x") as output:
        json.dump({"seed":SEED,"cases":cases},output,separators=(",",":"))
        output.write("\n")


if __name__=="__main__":
    main()
