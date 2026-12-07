"""Literal named integer flows and disclosures for the independent oracle."""
from itertools import product


def balance(n, arcs, amounts):
    result = [0]*n
    for (u,v,_,_),x in zip(arcs,amounts):
        result[u] += x
        result[v] -= x
    return tuple(result)


def original_disclosures(n, arcs, demand):
    bits = [(lo%2,) if hi==lo else (0,1) for _,_,lo,hi in arcs]
    target = tuple(x%2 for x in demand)
    return [b for b in product(*bits) if tuple(x%2 for x in balance(n,arcs,b))==target]


def native_flows(n, arcs, demand):
    ranges = [range(lo,hi+1) for _,_,lo,hi in arcs]
    feasible = {}
    for dispatched in product(*ranges):
        if balance(n,arcs,dispatched)==tuple(demand):
            feasible[tuple(x%2 for x in dispatched)] = dispatched
    return feasible


def parity_bounds(arcs, disclosure):
    return [(lo+((p-lo)%2),hi-((hi-p)%2))
            for (_,_,lo,hi),p in zip(arcs,disclosure)]


def cut_margin(n, arcs, demand, mask, disclosure):
    inside = {i for i in range(n) if (mask>>i)&1}
    upper=0
    for (u,v,_,_),(lo,hi) in zip(arcs,parity_bounds(arcs,disclosure)):
        if u in inside and v not in inside:
            upper += hi
        elif u not in inside and v in inside:
            upper -= lo
    return upper-sum(demand[i] for i in inside)


def explicit_join_margin(n, arcs, demand, mask):
    """Independently enumerate nonnegative join weights after complementation."""
    adjusted = tuple(x-b for x,b in zip(demand,balance(n,arcs,[lo for _,_,lo,_ in arcs])))
    constant = -sum(adjusted[i] for i in range(n) if (mask>>i)&1)
    complemented = []
    weights = []
    for u,v,lo,hi in arcs:
        inside_u,inside_v = ((mask>>x)&1 for x in (u,v))
        c=hi-lo
        if c and inside_u and not inside_v:
            constant += c-(c%2)
        negative = bool(c and ((inside_u and not inside_v and c%2==0) or (inside_v and not inside_u)))
        complemented.append(int(negative))
        weights.append(int(bool(c and inside_u!=inside_v)))
        constant -= negative
    target = tuple((x+y)%2 for x,y in zip(adjusted,balance(n,arcs,complemented)))
    options = [(0,) if lo==hi else (0,1) for _,_,lo,hi in arcs]
    candidates = []
    for join in product(*options):
        if tuple(x%2 for x in balance(n,arcs,join))==target:
            candidates.append(sum(c*w for c,w in zip(join,weights)))
    return None if not candidates else constant+min(candidates)
