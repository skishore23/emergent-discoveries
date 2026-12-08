"""Native recovery and graph verification for public one-cross certificates."""

from itertools import combinations, product
from pathlib import Path


def folded(dimension):
    size = 1 << (dimension - 1)
    generators = [1 << i for i in range(dimension - 1)] + [size - 1]
    return [frozenset(v ^ g for g in generators) for v in range(size)]


def hoffman_singleton():
    graph = [set() for _ in range(50)]

    def connect(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for i, j in product(range(5), repeat=2):
        connect(5 * i + j, 5 * i + (j + 1) % 5)
        connect(25 + 5 * i + j, 25 + 5 * i + (j + 2) % 5)
        for k in range(5):
            connect(5 * i + j, 25 + 5 * k + (j + i * k) % 5)
    phi = [5 * i + (-j) % 5 for i, j in product(range(5), repeat=2)]
    phi += [25 + 5 * ((-i) % 5) + (-j) % 5 for i, j in product(range(5), repeat=2)]
    return graph, phi


def gewirtz():
    lines = Path(__file__).with_name("gewirtz.am").read_text().splitlines()
    assert len(lines) == 56 and all(len(row) == 56 and set(row) <= {"0", "1"} for row in lines)
    return [{v for v, val in enumerate(row) if val == "1"} for row in lines]


def check_graph(graph, degree, lam=None, mu=None):
    vertices = set(range(len(graph)))
    for u, neighbors in enumerate(graph):
        assert neighbors <= vertices - {u} and len(neighbors) == degree
        assert all((v in neighbors) == (u in graph[v]) for v in vertices)
        if lam is not None:
            for v in vertices - {u}:
                assert len(neighbors & graph[v]) == (lam if v in neighbors else mu)


def check_involution(graph, phi):
    assert sorted(phi) == list(range(len(graph)))
    assert all(phi[phi[u]] == u for u in range(len(graph)))
    assert all({phi[v] for v in row} == graph[phi[u]] for u, row in enumerate(graph))


def close(graph, seeds):
    return seeds | {v for v, neighbors in enumerate(graph) if neighbors <= seeds}


def check_certificate(graph, phi, seed, paid, left, right):
    check_involution(graph, phi)
    vertices = set(range(len(graph)))
    seed, paid, left, right = map(set, (seed, paid, left, right))
    assert all(obj <= vertices for obj in (seed, paid, left, right))
    assert left <= close(graph, seed)
    assert close(graph, left | right) == vertices
    assert {phi[v] for v in right} <= close(graph, (left & right) | paid)
    return len(seed) + len(paid)


def modular_fit_rank(graph, prime, diagonal):
    matrix = [[int(v in row) + diagonal * (u == v) for v in range(len(graph))]
              for u, row in enumerate(graph)]
    rank = 0
    for column in range(len(graph)):
        pivot = next((i for i in range(rank, len(graph)) if matrix[i][column] % prime), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        inverse = pow(matrix[rank][column] % prime, -1, prime)
        for i in range(rank + 1, len(graph)):
            weight = matrix[i][column] * inverse % prime
            if weight:
                matrix[i] = [(a - weight * b) % prime for a, b in zip(matrix[i], matrix[rank])]
        rank += 1
    return rank


def folded7_transfer():
    graph = folded(7)
    all_words = set(range(64))
    w = 63
    i_group, l_group = {1, 2, 4}, {8, 16, 32}
    unknown_left = {0, w} | l_group | {w ^ i for i in i_group}
    unknown_right = {0} | i_group | {w ^ i for i in i_group}
    extra = {a | b for a, b in combinations(i_group, 2)}
    extra |= {w ^ a ^ b for a, b in combinations(l_group, 2)}
    extra |= {a | b | c for a, b, c in combinations(sorted(i_group | l_group), 3)
              if len({a, b, c} & l_group) >= 2}
    assert len(extra) == 16
    assert not any(graph[v] & (extra | unknown_left) for v in extra)
    seed = all_words - unknown_left - extra
    left, right = all_words - unknown_left, all_words - unknown_right
    bound = check_certificate(graph, [v ^ w for v in range(64)], seed, {0}, left, right)
    assert bound == 41
    print(f"folded 7 transfer: seed={len(seed)}, paid=1, extra={sorted(extra)}, upper={bound}")


def main():
    hs, phi = hoffman_singleton()
    check_graph(hs, 7, 0, 1)
    check_involution(hs, phi)
    g = gewirtz()
    check_graph(g, 10, 0, 2)
    for name, graph, prime, diagonal, expected in (
        ("folded 5", folded(5), 2, 1, 10),
        ("folded 7", folded(7), 2, 1, 36),
        ("Hoffman–Singleton", hs, 5, 3, 29),
        ("Gewirtz", g, 3, 1, 36),
    ):
        dimension = len(graph) - modular_fit_rank(graph, prime, diagonal)
        assert dimension == expected
        print(f"{name}: verified characteristic-{prime} storage dimension={dimension}")
    folded7_transfer()


if __name__ == "__main__":
    main()
