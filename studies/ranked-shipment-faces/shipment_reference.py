"""Original shipment controls using whole-unit enumeration and network simplex."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, lcm, prod

import networkx as nx
from sympy import Matrix


def satisfies(task, vector, clauses=()):
    if len(task["lanes"]) != len(vector):
        return False
    supply = [0 for _ in task["supply"]]
    demand = [0 for _ in task["demand"]]
    for amount, (a, b, cap) in zip(vector, task["lanes"], strict=True):
        if not 0 <= amount <= cap:
            return False
        supply[a] += amount
        demand[b] += amount
    return supply == task["supply"] and demand == task["demand"] and all(
        vector[i] == task["lanes"][i][2] * side for i, side in clauses
    )


def whole_shipments(task):
    return [vector for vector in product(*(range(cap+1) for _, _, cap in task["lanes"]))
            if satisfies(task, vector)]


def affine_dimension(points):
    if not points:
        return -1
    if len(points) == 1 or not points[0]:
        return 0
    origin = points[0]
    return int(Matrix([[v - base for v, base in zip(vector, origin, strict=True)]
                       for vector in points[1:]]).rank())


def extreme_plans(task, plans):
    width = len(task["supply"])
    capacities = [cap for _, _, cap in task["lanes"]]
    endpoint_graph = [(a,b+width) for a,b,_ in task["lanes"]]

    @lru_cache(maxsize=None)
    def no_circulation(free):
        graph = nx.MultiGraph()
        graph.add_edges_from(endpoint_graph[i] for i in free)
        return graph.number_of_edges() == graph.number_of_nodes() - nx.number_connected_components(graph)

    return [plan for plan in plans if no_circulation(tuple(
        i for i, (x, cap) in enumerate(zip(plan, capacities, strict=True)) if 0 < x < cap
    ))]


def scenarios(task, k):
    clauses = [(i, side) for i in range(len(task["lanes"])) for side in range(2)]
    return [scenario for size in range(min(k,len(clauses))+1) for scenario in combinations(clauses,size)]


def structural_oracle(task, extreme):
    if not extreme:
        return {"admitted":False,"reason":"infeasible"}
    num_vertices = len(extreme)
    dimension = affine_dimension(extreme)
    all_vertices = frozenset(range(num_vertices))
    facets = set()
    for ((edge, side),) in scenarios(task,1)[1:]:
        cap = task["lanes"][edge][2]
        locus = frozenset(i for i,vector in enumerate(extreme) if vector[edge] == side * cap)
        if not locus or locus == all_vertices:
            continue
        if affine_dimension([extreme[i] for i in sorted(locus)]) != dimension - 1:
            return {"admitted":False,"reason":"nonfacet"}
        facets.add(locus)
    if any(sum(i in facet for facet in facets) != dimension for i in all_vertices):
        return {"admitted":False,"reason":"nonsimple"}
    faces = {all_vertices}
    for facet in facets:
        faces.update([face.intersection(facet) for face in faces if face.intersection(facet)])
    counts = [0]*(dimension+1)
    for face in faces:
        codimension = dimension - affine_dimension([extreme[i] for i in sorted(face)])
        counts[codimension] += 1
    h = [sum(counts[j]*comb(dimension-j,i-j)*(-1)**(i-j) for j in range(i+1))
         for i in range(dimension+1)]
    return {"admitted":True,"dimension":dimension,"f":counts,"h":h,"facets":len(facets)}


def integer_price(vector, prices):
    return sum((x * p for x, p in zip(vector,prices,strict=True)), start=Fraction())


def direct_winners(task, plans, cases, prices):
    ranked = sorted((integer_price(v,prices),v) for v in plans)
    return [next((v for _,v in ranked if all(v[i]==side*task["lanes"][i][2]
                                           for i,side in query)),None) for query in cases]


def exact_exposure(task, plans, vertices, prices, dimension):
    ranked = sorted((integer_price(v,prices),v) for v in plans)
    all_clauses = [lock for (lock,) in scenarios(task,1)[1:]]
    result = []
    for vertex in vertices:
        current = (integer_price(vertex,prices),vertex)
        earlier = [v for cost,v in ranked if (cost,v) < current]
        rejection = {}
        for i, side in all_clauses:
            endpoint = side*task["lanes"][i][2]
            if vertex[i] == endpoint:
                reject = sum(1 << idx for idx, old in enumerate(earlier) if old[i] != endpoint)
                rejection.setdefault(reject,(i,side))
        needed = (1 << len(earlier))-1
        for k in range(dimension+1):
            for choices in combinations(rejection,k):
                union = 0
                for mask in choices:
                    union |= mask
                if union == needed:
                    result.append({"plan": vertex,"locks": [rejection[mask] for mask in choices],"minimum":k})
                    break
            else:
                continue
            break
        else:
            raise AssertionError("A guarded native vertex could not be exposed.")
    return result


def flow_winner(task, required, prices):
    """Network simplex with exact integer prices and lexicographic tie code."""
    lanes = task["lanes"]
    supply = task["supply"]
    demand = task["demand"]
    width = len(supply)
    residual = [-v for v in supply] + demand.copy()
    caps = [c for _,_,c in lanes]
    lower = [0] * len(lanes)
    upper = caps.copy()
    for i, side in required:
        if side:
            lower[i] = caps[i]
        else:
            upper[i] = 0
    if any(a > b for a,b in zip(lower,upper,strict=True)):
        return None
    if not residual:
        return () if not lanes else None
    base = prod(c+1 for c in caps)
    suffix = base
    scale = lcm(*(p.denominator for p in prices))
    graph = nx.MultiDiGraph()
    for i,(a,b,_) in enumerate(lanes):
        residual[a] += lower[i]
        residual[width+b] -= lower[i]
    graph.add_nodes_from((i, {"demand": value}) for i,value in enumerate(residual))
    for i,(a,b,cap) in enumerate(lanes):
        suffix //= cap+1
        cost = prices[i]*scale
        assert cost.denominator == 1
        graph.add_edge(a,width+b,key=i,capacity=upper[i]-lower[i],weight=int(cost)*base+suffix)
    try:
        _, flow = nx.network_simplex(graph)
    except nx.NetworkXUnfeasible:
        return None
    return tuple(lower[i]+flow[a].get(width+b,{}).get(i,0) for i,(a,b,_) in enumerate(lanes))


def optimum_capacity(task, plans, queries):
    accepts = [sum(1 << i for i, query in enumerate(queries) if all(
        plan[j] == task["lanes"][j][2]*side for j,side in query
    )) for plan in plans]
    @lru_cache(maxsize=None)
    def length(have):
        forwards = {have | coverage for coverage in accepts if have | coverage != have}
        return max((1+length(new) for new in forwards), default=0)
    result = length(0)
    return {"capacity":result,"states":length.cache_info().currsize}
