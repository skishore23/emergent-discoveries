"""Exact original integer equal-margin exchange and rejection-set oracle."""
from functools import lru_cache
from itertools import product

import z3


def rows_with_axis(records,axis):
    result={}
    for i,row in enumerate(records):
        result.setdefault(row[axis],[]).append(i)
    return result


def exchange(records,source,destination,rational=False):
    variable=z3.Real if rational else z3.Int
    delta=[variable(f"x_{i}") for i in range(len(records))]
    multiplicity=z3.Int("positive_multiple")
    control=z3.Solver()
    control.set(timeout=3500)
    control.add(multiplicity==1 if rational else multiplicity>=1)
    for axis in range(3):
        for label,ids in rows_with_axis(records,axis).items():
            margin = multiplicity*((label==destination) - (label==source)) if axis==2 else 0
            control.add(z3.Sum([delta[i] for i in ids])==margin)
    status=control.check()
    assert status in (z3.sat,z3.unsat),str(status)
    if status==z3.unsat:
        return None
    model=control.model()
    upper=model.eval(multiplicity).as_long()
    lower=1
    while lower<upper:
        mid=(lower+upper)//2
        control.push()
        control.add(multiplicity<=mid)
        status=control.check()
        assert status in (z3.sat,z3.unsat),str(status)
        if status==z3.sat:
            model=control.model()
            upper=model.eval(multiplicity).as_long()
        else:
            lower=mid+1
        control.pop()
    if rational:
        witness=[str(model.eval(x,model_completion=True)) for x in delta]
    else:
        witness=[model.eval(x,model_completion=True).as_long() for x in delta]
    return {"least_positive":upper,"delta":witness}


def verify_native(records,left,right,source,destination,multiple):
    assert len(records)==len(left)==len(right)
    assert all(type(x) is int and x>=0 for x in left+right)
    for axis in range(3):
        for label,indices in rows_with_axis(records,axis).items():
            difference=sum(left[k]-right[k] for k in indices)
            target=multiple*((label==destination)-(label==source)) if axis==2 else 0
            assert difference==target


def exact_menu(records):
    """Return the exact ordered answer by explicitly exhausting rejection subsets."""
    assert len(records)<=14
    possible=[]
    queries=[sorted({row[axis] for row in records})+[None] for axis in range(3)]
    for query in product(*queries):
        reject=sum(1<<i for i,row in enumerate(records) if any(x==y for x,y in zip(row,query)))
        possible.append((query,reject))

    @lru_cache(None)
    def best(mask):
        result=()
        transitions={}
        for query,reject in possible:
            remainder=mask&reject
            if remainder<mask:
                transitions.setdefault(remainder,query)
        for remainder,query in transitions.items():
            accepted=(mask^remainder) & -(mask^remainder)
            tail=best(remainder)
            if len(tail)+1>len(result):
                result=((query,accepted.bit_length()-1),)+tail
        return result

    return best((1<<len(records))-1)
