from collections import defaultdict, deque
from itertools import product
from math import gcd, lcm


def validate(records):
    assert len({record[0] for record in records}) == len(records)
    for left, right in ((1, 2), (1, 3), (2, 3)):
        assert len({(r[left], r[right]) for r in records}) == len(records)


def cycle_basis(records):
    forest = defaultdict(list)
    cycles = []
    for index, (_, row, col, _) in enumerate(records):
        start, end = (0, row), (1, col)
        previous = {end: None}
        queue = deque([end])
        while queue and start not in previous:
            vertex = queue.popleft()
            for neighbor, edge in forest[vertex]:
                if neighbor not in previous:
                    previous[neighbor] = (vertex, edge)
                    queue.append(neighbor)
        if start not in previous:
            forest[start].append((end, index))
            forest[end].append((start, index))
            continue
        cycle = {index: 1}
        vertex = start
        while vertex != end:
            parent, edge = previous[vertex]
            cycle[edge] = 1 if parent[0] == 0 else -1
            vertex = parent
        cycles.append(cycle)
    return cycles


def identity(size):
    return [[int(i == j) for j in range(size)] for i in range(size)]


def diagonalize(matrix, width):
    """Return D=U M V by integer unimodular Euclidean row/column operations."""
    height = len(matrix)
    diagonal = [row[:] for row in matrix]
    left, right = identity(height), identity(width)
    for pivot in range(min(height, width)):
        entry = next(((i, j) for i in range(pivot, height)
                      for j in range(pivot, width) if diagonal[i][j]), None)
        if entry is None:
            break
        i, j = entry
        for arr in (diagonal, left):
            arr[pivot], arr[i] = arr[i], arr[pivot]
        for arr in (diagonal, right):
            for row in arr:
                row[pivot], row[j] = row[j], row[pivot]
        while True:
            i = next((i for i in range(pivot + 1, height) if diagonal[i][pivot]), None)
            if i is not None:
                q = diagonal[i][pivot] // diagonal[pivot][pivot]
                for arr in (diagonal, left):
                    arr[i] = [a - q * b for a, b in zip(arr[i], arr[pivot])]
                if diagonal[i][pivot]:
                    for arr in (diagonal, left):
                        arr[i], arr[pivot] = arr[pivot], arr[i]
                continue
            j = next((j for j in range(pivot + 1, width) if diagonal[pivot][j]), None)
            if j is None:
                break
            q = diagonal[pivot][j] // diagonal[pivot][pivot]
            for arr in (diagonal, right):
                for row in arr:
                    row[j] -= q * row[pivot]
            if diagonal[pivot][j]:
                for arr in (diagonal, right):
                    for row in arr:
                        row[j], row[pivot] = row[pivot], row[j]
    return diagonal, left, right


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


class Exchange:
    def __init__(self, records):
        validate(records)
        self.records = records
        self.symbols = sorted({r[3] for r in records})
        self.cycles = cycle_basis(records)
        self.image = [[sum(value for edge, value in cycle.items()
                           if records[edge][3] == symbol) for cycle in self.cycles]
                      for symbol in self.symbols]
        self.diagonal, self.left, self.right = diagonalize(self.image, len(self.cycles))

    def solve(self, source, destination):
        assert source != destination
        target = [int(s == destination) - int(s == source) for s in self.symbols]
        assert sum(map(abs, target)) == 2
        transformed = [dot(row, target) for row in self.left]
        order = 1
        obstructions = []
        for i, value in enumerate(transformed):
            d = abs(self.diagonal[i][i]) if i < len(self.cycles) else 0
            if not d and value:
                return dict(order=None, obstruction=[dict(modulus=0, weights=self.left[i])])
            if d and value % d:
                order = lcm(order, d // gcd(d, value))
                obstructions.append(dict(modulus=d, weights=self.left[i]))
        coefficients = [order * transformed[i] // self.diagonal[i][i]
                        if i < len(transformed) and self.diagonal[i][i] else 0
                        for i in range(len(self.cycles))]
        circulation = [0] * len(self.records)
        for cycle, weight in zip(self.cycles, (dot(row, coefficients) for row in self.right)):
            for edge, value in cycle.items():
                circulation[edge] += weight * value
        return dict(order=order, obstruction=obstructions,
                    plus={r[0]: x for r, x in zip(self.records, circulation) if x > 0},
                    minus={r[0]: -x for r, x in zip(self.records, circulation) if x < 0})


def verify(records, source, destination, result):
    by_id = {record[0]: record for record in records}
    order = result["order"]
    symbols = sorted({r[3] for r in records})
    required = 1
    for obstruction in result["obstruction"]:
        modulus = obstruction["modulus"]
        weights = dict(zip(symbols, obstruction["weights"], strict=True))
        delta = weights[destination] - weights[source]
        assert modulus >= 0 and delta
        # Independently verify that weights on edges are a potential difference
        # over Z or Z/modulus, without using the solver's forest or cycles.
        graph = defaultdict(list)
        for _, row, col, symbol in records:
            start, end = (0, row), (1, col)
            graph[start].append((end, weights[symbol]))
            graph[end].append((start, -weights[symbol]))
        potentials = {}
        for root in graph:
            if root in potentials:
                continue
            potentials[root] = 0
            queue = [root]
            for start in queue:
                for end, weight in graph[start]:
                    value = potentials[start] + weight
                    if modulus:
                        value %= modulus
                    if end in potentials:
                        assert potentials[end] == value
                    else:
                        potentials[end] = value
                        queue.append(end)
        if modulus == 0:
            assert order is None and "plus" not in result and "minus" not in result
            return
        required = lcm(required, modulus // gcd(modulus, delta))
    assert type(order) is int and order == required
    totals = [defaultdict(int) for _ in range(3)]
    for direction, key in ((1, "plus"), (-1, "minus")):
        for name, units in result[key].items():
            assert type(units) is int and units > 0
            for axis, label in enumerate(by_id[name][1:]):
                totals[axis][label] += direction * units
    for axis in (0, 1):
        assert all(x == 0 for x in totals[axis].values())
    for symbol in symbols:
        assert totals[2][symbol] == order * (int(symbol == destination) - int(symbol == source))


def accepted(query, record):
    return all(q != value for q, value in zip(query, record[1:]))


def verify_menu(records, menu):
    by_id = {r[0]: r for r in records}
    for i, (query, witness) in enumerate(menu):
        assert accepted(query, by_id[witness])
        assert all(not accepted(query, by_id[later]) for _, later in menu[i+1:])


def ordinary_menu(records):
    from functools import lru_cache
    labels = [[None] + sorted({record[axis] for record in records}) for axis in (1, 2, 3)]
    rejection = {}
    for query in product(*labels):
        mask = sum(1 << i for i, record in enumerate(records) if not accepted(query, record))
        rejection.setdefault(mask, query)

    @lru_cache(maxsize=None)
    def best(active):
        if not active:
            return ()
        winner = ()
        for rejected, query in rejection.items():
            next_active = rejected & active
            if next_active == active:
                continue
            suffix = best(next_active)
            if len(suffix) >= len(winner):
                accepted_mask = active ^ next_active
                index = (accepted_mask & -accepted_mask).bit_length() - 1
                winner = ((query, records[index][0]),) + suffix
                if len(winner) == 8:
                    break
        return winner

    menu = best((1 << len(records)) - 1)
    verify_menu(records, menu)
    return menu, best.cache_info().currsize


def pivot_defect(records):
    """Exhaust fixed-row pivots and recover a symbol-oriented six-cell tail."""
    table = {(row, col): (name, row, col, symbol) for name, row, col, symbol in records}
    rows = sorted({r[1] for r in records})
    cols = sorted({r[2] for r in records})
    i = rows[0]
    col_of = {table[i, c][3]: c for c in cols}
    for j in cols:
        for r in rows[1:]:
            for u in rows[1:]:
                if r == u:
                    continue
                t, s = table[r, j][3], table[u, j][3]
                c, v = col_of[t], col_of[s]
                a, b, cc, d, e, f = [table[cell] for cell in
                                      ((r, v), (r, j), (u, c), (i, c), (u, j), (i, v))]
                z, w = a[3], cc[3]
                if z == w:
                    continue
                first, second = (r, c, s), (u, v, t)
                p = next(rec for rec in records if accepted(first, rec))
                q = next(rec for rec in records
                         if not accepted(first, rec) and accepted(second, rec))
                menu = [(first, p[0]), (second, q[0]), ((i, j, z), cc[0]),
                        ((r, v, s), d[0]), ((r, v, t), e[0]), ((r, c, t), f[0]),
                        ((u, c, t), a[0]), ((u, c, s), b[0])]
                verify_menu(records, menu)
                exchange = dict(order=1, obstruction=[], plus={rec[0]: 1 for rec in (a, d, e)},
                                minus={rec[0]: 1 for rec in (cc, b, f)})
                verify(records, w, z, exchange)
                return dict(menu=menu, pair=[w, z], exchange=exchange)
    return None
