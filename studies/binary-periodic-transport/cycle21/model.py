"""Shared input format and interval encoder for periodic routing."""

MAX_LAYERS = 256
MAX_COUNT_BITS = 256


def validate(tables):
    if not isinstance(tables, list) or not 3 <= len(tables) <= MAX_LAYERS:
        raise ValueError("invalid number of checkpoints")
    for table in tables:
        if not isinstance(table, list) or len(table) != 2:
            raise ValueError("invalid table")
        for row in table:
            if not isinstance(row, list) or len(row) != 2:
                raise ValueError("invalid row")
            for count in row:
                if type(count) is not int or count < 0 or count.bit_length() > MAX_COUNT_BITS:
                    raise ValueError("invalid count")
    for i, table in enumerate(tables):
        for state in (0, 1):
            if sum(table[state]) != tables[i - 1][0][state] + tables[i - 1][1][state]:
                raise ValueError("unbalanced state")
    return sum(map(sum, tables[0]))


def subtract(tables, route, copies):
    k = len(tables)
    for j, state in enumerate(route):
        tables[j % k][state][route[(j + 1) % len(route)]] -= copies


def peel(tables):
    """Return (route, multiplicity) pairs, rotated to start at layer zero."""
    residual = [[row.copy() for row in table] for table in tables]
    k = len(residual)
    while True:
        first = next(((i, s) for i, t in enumerate(residual) for s in (0, 1)
                      if any(t[s])), None)
        if first is None:
            return
        seen = {}
        walk = []
        vertex = first
        while vertex not in seen:
            seen[vertex] = len(walk)
            walk.append(vertex)
            i, state = vertex
            target = 0 if residual[i][state][0] else 1
            vertex = ((i + 1) % k, target)
        cycle = walk[seen[vertex]:]
        start = next(j for j, (i, _) in enumerate(cycle) if i == 0)
        cycle = cycle[start:] + cycle[:start]
        route = tuple(state for _, state in cycle)
        copies = min(residual[i][s][route[(j + 1) % len(route)]]
                     for j, (i, s) in enumerate(cycle))
        assert copies > 0
        subtract(residual, route, copies)
        yield route, copies


def encode(tables, routes, upper_word):
    """Encode route blocks in native slot IDs (layer is implicit modulo k)."""
    k = len(tables)
    next_slot = [[0, 0] for _ in tables]
    blocks = []
    fixed = 0
    for route, copies in sorted(routes.items()):
        visits = []
        for j, state in enumerate(route):
            layer = j % k
            visits.append([state, next_slot[layer][state]])
            next_slot[layer][state] += copies
        blocks.append({"copies": copies, "visits": visits})
        if len(route) == k:
            fixed += copies
    return {"fixed": fixed, "upper_word": upper_word, "blocks": blocks}
