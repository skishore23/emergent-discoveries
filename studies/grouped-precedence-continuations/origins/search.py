from itertools import combinations, permutations, product

names = tuple(range(4))
pairs = tuple(combinations(names, 2))
orders = [{v: i for i, v in enumerate(order)} for order in permutations(names)]
false_marginal = None
checked = 0
for states in product(range(6), repeat=len(pairs)):
    fixed = [p for p, s in zip(pairs, states) if s == 1]
    groups = [[(p, s % 2) for p, s in zip(pairs, states) if s // 2 == g] for g in (1, 2)]
    if any(len(g) > 2 or len(g) == 2 and g[0][1] == g[1][1] for g in groups):
        continue
    realized = set()
    for order in orders:
        if not all(order[a] < order[b] for a, b in fixed):
            continue
        values = [{(order[a] > order[b]) ^ s for (a, b), s in g} for g in groups]
        if all(len(value) <= 1 for value in values):
            realized.update(product(*(value or {False, True} for value in values)))
    checked += 1
    if all(groups) and len(realized) < 4 and all(len({b[i] for b in realized}) == 2 for i in range(2)):
        if false_marginal is None:
            false_marginal = (fixed, groups, sorted(realized))
print("instances", checked, "individual bits feasible but joint universality fails", false_marginal)

forms = 0
for clauses in combinations(((1,), (-1,), (2,), (-2,), (1, 2), (-1, 2), (1, -2), (-1, -2)), 3):
    occurrences = [(c, i, literal) for c, clause in enumerate(clauses) for i, literal in enumerate(clause)]
    variable_routes = [[{(c, i) for c, i, lit in occurrences if abs(lit) == var
                         and (lit > 0) != truth} for truth in (False, True)] for var in (1, 2)]
    clause_routes = [[{(c, i)} for i in range(len(clause))] for c, clause in enumerate(clauses)]
    compatible = any(set.union(*prefix).isdisjoint(set.union(*suffix))
                     for prefix in product(*variable_routes) for suffix in product(*clause_routes))
    satisfiable = any(all(any(bits[abs(lit)-1] == (lit > 0) for lit in clause) for clause in clauses)
                      for bits in product((False, True), repeat=2))
    assert compatible == satisfiable, clauses
    forms += 1
print("SAT routing derivation checked on", forms, "distinct three-clause formulas")

routes = [[{1}, set()], [{-1}]]
print("optimistic shortest assumes incompatible route:", [a | b for a, b in product(*routes)])
routes = [[{1}], [{-1}]]
assert all(any(g in p and -g in p for g in p) for p in (a | b for a, b in product(*routes)))
print("optimistic forward union has a path but all assignments block it")
