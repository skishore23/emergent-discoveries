"""Ordinary exact joint cut/disclosure optimization in original arc coordinates."""
import z3

from parity_reference import balance, cut_margin


def minimum(n, arcs, demand):
    """Optimize over original vertex memberships and every original absolute bit."""
    assert sum(demand)==0
    membership=[z3.Bool(f"cut_{i}") for i in range(n)]
    bits=[z3.Bool(f"bit_{i}") for i in range(len(arcs))]
    solver=z3.Solver()
    solver.set(timeout=5000)
    for v in range(n):
        incident=[z3.If(bit,1,0) for (u,w,_,_),bit in zip(arcs,bits)
                  if (u==v)!=(w==v)]
        solver.add(z3.Sum(incident)%2 == demand[v]%2)
    for (_,_,lo,hi),bit in zip(arcs,bits):
        if lo==hi:
            solver.add(bit==bool(lo%2))
    costs=[]
    for (u,v,lo,hi),odd in zip(arcs,bits):
        if u!=v:
            top=z3.If(odd,hi-((hi-1)%2),hi-(hi%2))
            floor=z3.If(odd,lo+((1-lo)%2),lo+((-lo)%2))
            costs.append(z3.If(z3.And(membership[u],z3.Not(membership[v])),top,
                                z3.If(z3.And(membership[v],z3.Not(membership[u])),-floor,0)))
    slack=z3.Sum(costs+[z3.If(on,-value,0) for on,value in zip(membership,demand)])
    initial=solver.check()
    if initial==z3.unsat:
        return None
    assert initial==z3.sat,str(initial)
    count=1
    lower=-sum(max(abs(lo),abs(hi)) for _,_,lo,hi in arcs)-sum(map(abs,demand))-len(arcs)
    upper=0
    witness=None
    while lower<upper:
        middle=(lower+upper)//2
        solver.push()
        solver.add(slack<=middle)
        status=solver.check()
        count+=1
        assert status in (z3.sat,z3.unsat),str(status)
        if status==z3.sat:
            model=solver.model()
            value=model.eval(slack).as_long()
            cut=sum(1<<i for i,on in enumerate(membership) if z3.is_true(model.eval(on,model_completion=True)))
            report=[int(z3.is_true(model.eval(bit,model_completion=True))) for bit in bits]
            assert cut_margin(n,arcs,demand,cut,report)==value
            assert tuple(x%2 for x in balance(n,arcs,report))==tuple(x%2 for x in demand)
            upper=value
            witness={"cut":cut,"bits":report}
        else:
            lower=middle+1
        solver.pop()
    return {"minimum":upper, "counterexample":witness if upper<0 else None,
            "solver_queries":count}


def maxcut(n, edges):
    """Ordinary Z3 optimizer for the source graph, separate from target semantics."""
    side=[z3.Bool(f"side_{i}") for i in range(n)]
    count=z3.Sum([z3.If(side[u]!=side[v],1,0) for u,v in edges]+[z3.IntVal(0)])
    control=z3.Optimize()
    control.set(timeout=5000)
    goal=control.maximize(count)
    assert control.check()==z3.sat
    optimum=control.lower(goal)
    assert optimum==control.upper(goal)
    model=control.model()
    mask=sum(1<<i for i,x in enumerate(side) if z3.is_true(model.eval(x,model_completion=True)))
    return optimum.as_long(),mask
