"""Original two-origin transport and independent cycle-inequality controls."""

import z3


def cycle_inequality(tables):
    """Scalar-only ordinary solution via the minimum loss from changing one bit."""
    straight = [table[0][1] + table[1][0] for table in tables]
    swapped = [table[0][0] + table[1][1] for table in tables]
    word = [int(swap < same) for same, swap in zip(straight, swapped)]
    if sum(word) % 2 == 0:
        pivot = min(range(len(word)), key=lambda i: abs(straight[i] - swapped[i]))
        word[pivot] ^= 1
    mismatch = sum((straight[index], swapped[index])[choice] for index, choice in enumerate(word))
    total = sum(map(sum, tables[0]))
    answer = min(total, mismatch)
    return answer, mismatch, word


def capacity_summary(tables):
    assert len(tables) >= 3
    assert all(len(matrix) == 2 and all(len(row) == 2 for row in matrix) for matrix in tables)
    assert all(type(number) is int and number >= 0 for m in tables for row in m for number in row)
    for index, matrix in enumerate(tables):
        successor = tables[(index + 1) % len(tables)]
        assert [sum(row) for row in successor] == [sum(column) for column in zip(*matrix)]
    return sum(map(sum, tables[0]))


def flow_optimum(tables, integral=True):
    """Native two-origin network in which both origin commodities share each capacity."""
    size = len(tables)
    make_var = z3.Int if integral else z3.Real
    f = [[[[make_var(f"flow_{origin}_{layer}_{i}_{j}") for j in range(2)] for i in range(2)]
          for layer in range(size)] for origin in range(2)]
    optimize = z3.Optimize()
    optimize.set(timeout=4500)
    for layer, matrix in enumerate(tables):
        for i in (0, 1):
            for j in (0, 1):
                outgoing = [f[origin][layer][i][j] for origin in (0, 1)]
                optimize.add(*(arc >= 0 for arc in outgoing))
                optimize.add(z3.Sum(outgoing) <= matrix[i][j])
    for origin, flow in enumerate(f):
        opposite = origin ^ 1
        optimize.add(z3.Sum(flow[0][opposite]) == 0)
        optimize.add(z3.Sum([flow[-1][source][opposite] for source in (0, 1)]) == 0)
        for layer in range(1, size):
            for vertex in (0, 1):
                optimize.add(z3.Sum([flow[layer - 1][source][vertex] for source in (0, 1)])
                             == z3.Sum(flow[layer][vertex]))
    quantity = z3.Sum([arc for origin in (0, 1) for arc in f[origin][0][origin]])
    objective = optimize.maximize(quantity)
    outcome = optimize.check()
    if outcome != z3.sat:
        raise AssertionError(f"native optimizer returned {outcome}: {optimize.reason_unknown()}")
    model = optimize.model()
    value = model.eval(quantity)
    assert z3.eq(z3.simplify(objective.upper() - value), z3.IntVal(0)) or (
        z3.is_rational_value(value) and z3.simplify(objective.upper() - value).as_fraction() == 0)
    number = value.as_long() if integral else value.as_fraction()
    if not integral:
        return number, None
    flows = [[[[model.eval(variable).as_long() for variable in row] for row in matrix]
              for matrix in commodity] for commodity in f]
    verify_cut_open(tables, number, flows)
    return number, flows


def verify_cut_open(tables, value, flows):
    size = len(tables)
    assert len(flows) == 2 and all(len(commodity) == size for commodity in flows)
    assert all(type(x) is int and x >= 0
               for commodity in flows for matrix in commodity for row in matrix for x in row)
    for layer, matrix in enumerate(tables):
        for i in (0, 1):
            for j in (0, 1):
                assert sum(flow[layer][i][j] for flow in flows) <= matrix[i][j]
    assert sum(sum(flow[0][origin]) for origin, flow in enumerate(flows)) == value
    for origin, flow in enumerate(flows):
        opposite = origin ^ 1
        assert sum(flow[0][opposite]) == sum(flow[-1][source][opposite] for source in (0, 1)) == 0
        for layer in range(1, size):
            for state in (0, 1):
                assert sum(flow[layer - 1][source][state] for source in (0, 1)) == sum(flow[layer][state])
