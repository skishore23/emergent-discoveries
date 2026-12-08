"""Verify the registered cone examples using native graph edges and exact LP witnesses."""

from fractions import Fraction
from itertools import combinations, product

from scipy.optimize import linprog


def cone(size, base_edges, height):
    apex = size * height
    edges = set(base_edges)
    for level in range(height - 1):
        for a, b in base_edges:
            edges.add((level * size + a, (level + 1) * size + b))
            edges.add((level * size + b, (level + 1) * size + a))
    edges.update((v, apex) for v in range(apex - size, apex))
    return edges


def cut_map(size, height, omitted, edge):
    a, b = edge
    return {
        vertex: (label if level < omitted else (a if (height - level) % 2 else b))
        for vertex in range(size * height + 1)
        for level, label in [divmod(vertex, size)]
        if level != omitted
    }


def independent_profiles(size, bands, edges):
    bands_by_vertex = [band for band, width in enumerate(bands) for _ in range(width)]
    neighbors = [0] * size
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    profiles = set()
    profile = [0] * len(bands)

    def enumerate_sets(candidates):
        profiles.add(tuple(profile))
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            vertex = bit.bit_length() - 1
            band = bands_by_vertex[vertex]
            profile[band] += 1
            enumerate_sets(candidates & ~neighbors[vertex])
            profile[band] -= 1

    enumerate_sets((1 << size) - 1)
    return sorted(profiles)


def rational_witness(values):
    return [Fraction(float(value)).limit_denominator(100_000) for value in values]


def exact_fractional_chromatic(bands, edges):
    # Each band is a rotation orbit. An independent-set orbit with profile p
    # distributes p_i incidences evenly across band i for every unit of mass.
    profiles = independent_profiles(sum(bands), bands, edges)
    rows = list(zip(*profiles))
    primal = linprog(
        [1] * len(profiles),
        A_ub=[[-x for x in row] for row in rows],
        b_ub=[-width for width in bands],
        method="highs",
    )
    dual = linprog(
        [-width for width in bands],
        A_ub=profiles,
        b_ub=[1] * len(profiles),
        method="highs",
    )
    assert primal.success and dual.success
    cover = rational_witness(primal.x)
    packing = rational_witness(dual.x)
    assert all(weight >= 0 for weight in cover + packing)
    assert all(sum(x * w for x, w in zip(row, cover)) >= width for row, width in zip(rows, bands))
    assert all(sum(x * w for x, w in zip(row, packing)) <= 1 for row in profiles)
    result = sum(cover)
    assert result == sum(width * weight for width, weight in zip(bands, packing))
    support = [(profile, str(weight)) for profile, weight in zip(profiles, cover) if weight]
    return result, len(profiles), support, [str(weight) for weight in packing]


def check_graph(name, size, base_edges, max_height):
    base_value, _, _, _ = exact_fractional_chromatic([size], base_edges)
    chosen_edge = min(base_edges)
    print(f"{name} base chi_f={base_value}, chosen edge={chosen_edge}")

    for height in range(1, max_height + 1):
        edges = cone(size, base_edges, height)
        assert {edge for edge in edges if edge[1] < size} == base_edges
        cut_maps = [cut_map(size, height, k, chosen_edge) for k in range(height + 1)]
        for mapping in cut_maps:
            for a, b in edges:
                if a in mapping and b in mapping:
                    assert tuple(sorted((mapping[a], mapping[b]))) in base_edges

        if height > 1:
            prev_edges = cone(size, base_edges, height - 1)
            bonding = [max(0, i // size - 1) * size + i % size for i in range(height * size)]
            bonding.append(size * (height - 1))
            assert all(tuple(sorted((bonding[a], bonding[b]))) in prev_edges for a, b in edges)

        value, profiles, support, packing = exact_fractional_chromatic([size] * height + [1], edges)
        expected = base_value + 1 / sum((base_value - 1) ** j for j in range(height))
        assert value == expected
        print(f"  r={height}: {len(edges)} edges, {len(cut_maps)} cuts, {profiles} profiles, chi_f={value}")
        print(f"    exact cover {support}; exact packing {packing}")

    for power in range(1, 4):
        count = 0
        for word in product(range(size * max_height + 1), repeat=power):
            copies = sum(
                all(symbol in mapping for symbol, mapping in zip(word, choices))
                for choices in product(cut_maps, repeat=power)
            )
            assert copies == max_height**power
            count += 1
        print(f"  power {power}: {count} native words, each admitted by {max_height**power} product cuts")

    if name == "complement of C7":
        assert (2 * size + 4, max_height * size) in edges
        mapping = cut_maps[1]
        left = (mapping[2], mapping[max_height * size])
        right = (mapping[2], mapping[2 * size + 4])
        assert (left, right) == ((2, 2), (2, 0))
        assert tuple(sorted((left[1], right[1]))) in base_edges
        print(f"  worked example images {left} and {right} are distinguished in coordinate 2")


if __name__ == "__main__":
    check_graph("K2", 2, {(0, 1)}, 4)
    check_graph("complement of C7", 7, {(a, b) for a, b in combinations(range(7), 2) if b - a not in {1, 6}}, 3)
