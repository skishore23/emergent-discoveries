"""Original slot verifier and a tiny independent exhaustive optimizer."""

from itertools import permutations


def verify(tables, result, require_upper=True):
    if not isinstance(tables, list) or not 3 <= len(tables) <= 256:
        raise ValueError("invalid original checkpoints")
    k = len(tables)
    if any(not isinstance(t, list) or len(t) != 2
           or any(not isinstance(r, list) or len(r) != 2 for r in t) for t in tables):
        raise ValueError("invalid original table dimensions")
    if any(type(v) is not int or v < 0 or v.bit_length() > 256
           for t in tables for r in t for v in r):
        raise ValueError("invalid original counts")
    supply = [[sum(r) for r in t] for t in tables]
    for i in range(k):
        if supply[(i + 1) % k] != [tables[i][0][s] + tables[i][1][s] for s in (0, 1)]:
            raise ValueError("invalid original balance")
    if not isinstance(result, dict) or set(result) != {"fixed", "upper_word", "blocks"}:
        raise ValueError("invalid witness fields")
    blocks = result["blocks"]
    if not isinstance(blocks, list) or len(blocks) > 16 * k:
        raise ValueError("invalid block count")
    total = sum(supply[0])
    visits = [[0, 0] for _ in tables]
    realized = [[[0, 0], [0, 0]] for _ in tables]
    fixed = 0
    for block in blocks:
        if not isinstance(block, dict) or set(block) != {"copies", "visits"}:
            raise ValueError("invalid block fields")
        copies, route = block["copies"], block["visits"]
        if type(copies) is not int or not 1 <= copies <= total:
            raise ValueError("invalid block width")
        if not isinstance(route, list) or len(route) not in (k, 2 * k):
            raise ValueError("invalid route length")
        for j, visit in enumerate(route):
            if (not isinstance(visit, list) or len(visit) != 2 or
                    any(type(v) is not int for v in visit)):
                raise ValueError("invalid original slot ID")
            state, start = visit
            i = j % k
            if state not in (0, 1) or start != visits[i][state]:
                raise ValueError("interval gap, overlap or state error")
            visits[i][state] += copies
            if visits[i][state] > supply[i][state]:
                raise ValueError("interval exceeds state supply")
        for j, (state, _) in enumerate(route):
            successor_state = route[(j + 1) % len(route)][0]
            realized[j % k][state][successor_state] += copies
        if len(route) == k:
            fixed += copies
    if visits != supply or realized != tables:
        raise ValueError("original transition or slot count mismatch")
    if type(result["fixed"]) is not int or result["fixed"] != fixed:
        raise ValueError("incorrect native fixed-slot count")
    word = result["upper_word"]
    if word is not None:
        if (not isinstance(word, list) or len(word) != k or
                any(type(bit) is not int or bit not in (0, 1) for bit in word) or
                sum(word) % 2 != 1):
            raise ValueError("invalid odd word")
        bound = sum(tables[i][s][1 ^ s ^ bit] for i, bit in enumerate(word) for s in (0, 1))
        if bound != fixed:
            raise ValueError("non-tight upper certificate")
    elif require_upper and fixed != total:
        raise ValueError("missing upper certificate")
    return fixed


def expanded_successors(tables, result):
    """Return the successor dictionary in original (checkpoint,state,index) IDs."""
    verify(tables, result, require_upper=False)
    if len(tables) > 8 or sum(map(sum, tables[0])) > 8:
        raise ValueError("explicit expansion guard")
    k = len(tables)
    wires = {}
    for block in result["blocks"]:
        route = block["visits"]
        for offset in range(block["copies"]):
            ids = [(j % k, state, start + offset) for j, (state, start) in enumerate(route)]
            wires.update(zip(ids, ids[1:] + ids[:1]))
    return wires


def tiny_optimum(tables):
    k = len(tables)
    labels = [tuple(s for s in (0, 1) for _ in range(sum(t[s]))) for t in tables]
    n = len(labels[0])
    if k > 8 or n > 5:
        raise ValueError("tiny native enumeration guard")
    identity = tuple(range(n))
    reachable = {identity}
    for i, table in enumerate(tables):
        next_states = labels[(i + 1) % k]
        legal = []
        for perm in permutations(identity):
            counts = [[0, 0], [0, 0]]
            for j, s in enumerate(labels[i]):
                counts[s][next_states[perm[j]]] += 1
            if counts == table:
                legal.append(perm)
        reachable = {tuple(wire[j] for j in prefix) for wire in legal for prefix in reachable}
    return max(sum(i == j for i, j in enumerate(perm)) for perm in reachable), len(reachable)
