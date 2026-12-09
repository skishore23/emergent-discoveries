"""Deterministic checks of the recorded topology and arithmetic examples."""

from collections import deque
from itertools import accumulate, combinations, combinations_with_replacement, permutations, product
from math import gcd, isqrt

import sympy


def product_permutations(sizes):
    """Act separately on consecutive parts of the stated sizes."""
    boundaries = (0, *accumulate(sizes))
    parts = [
        tuple(permutations(range(left, right)))
        for left, right in zip(boundaries, boundaries[1:])
    ]
    return tuple(tuple(point for part in action for point in part) for action in product(*parts))


def subgroup_closure(generators, identity):
    found = {identity}
    queue = deque([identity])
    while queue:
        value = queue.popleft()
        for generator in generators:
            composed = tuple(value[point] for point in generator)
            if composed not in found:
                found.add(composed)
                queue.append(composed)
    return frozenset(found)


def all_subgroups(ambient):
    """Adjoin each possible outside generator to each known subgroup."""
    group = frozenset(ambient)
    identity = tuple(range(len(ambient[0])))
    trivial = frozenset({identity})
    found = {trivial: ()}
    queue = deque([trivial])
    while queue:
        subgroup = queue.popleft()
        generators = found[subgroup]
        for candidate in sorted(group - subgroup):
            enlarged = subgroup_closure((*generators, candidate), identity)
            if enlarged not in found:
                found[enlarged] = (*generators, candidate)
                queue.append(enlarged)
    return tuple(found)


def parity(action):
    return sum(
        earlier > later
        for index, earlier in enumerate(action)
        for later in action[index + 1 :]
    ) % 2


def verify_discriminant_group_filter():
    expected_covered = {(2, 3): 1, (2, 4): 0, (3, 3): 0, (2, 2, 2): 1}
    for sizes, expected in expected_covered.items():
        subgroups = all_subgroups(product_permutations(sizes))
        representatives = tuple(accumulate((0, *sizes[:-1])))
        transitive_on_parts = [
            group for group in subgroups
            if all(
                len({action[start] for action in group}) == size
                for start, size in zip(representatives, sizes)
            )
        ]
        all_elements_fix_some_root = [
            group for group in transitive_on_parts
            if all(any(i == point for i, point in enumerate(action)) for action in group)
        ]
        assert len(all_elements_fix_some_root) == expected
        assert all(
            parity(action) == 0
            for group in all_elements_fix_some_root
            for action in group
        )
        print(f"{sizes}: {len(subgroups)} subgroups, {len(transitive_on_parts)} transitive on parts, "
              f"{expected} satisfy the fixed-point test")


def verify_polynomial_examples():
    x, target = sympy.symbols("x target")
    fibers = (
        36*x**2 + 6*x - 12,
        (2*x - 1)*(x**2 - x + 2),
        (x**3 - 19)*(x**2 + x + 1),
        (x**2 - 13)*(x**2 - 17)*(x**2 - 221),
    )
    for fiber in fibers:
        polynomial = sympy.Poly(fiber, x, domain="ZZ")
        assert all(root.q != 1 for root in polynomial.ground_roots())
        coefficients = tuple(int(coefficient) for coefficient in polynomial.all_coeffs())
        for modulus in range(1, 513):
            assert any(
                polynomial_mod(coefficients, candidate, modulus) == 0
                for candidate in range(modulus)
            )
        print(f"{fiber}: no integer root; roots for all moduli 1 through 512")

    discriminant = sympy.Poly(sympy.discriminant(fibers[2] - target, x), target)
    assert discriminant.all_coeffs() == [
        3125, 155844, -6659172, 95738112, 3069603216
    ]
    assert discriminant.gcd(discriminant.diff()).degree() == 0
    assert isqrt(int(discriminant.eval(0))) ** 2 == discriminant.eval(0)
    print("Quintic discriminant is square-free and has the checked square at target 0")

    degenerate = x*(x**2 - 1)**2
    assert sympy.factor(sympy.discriminant(degenerate - target, x)) == (
        target**2*(3125*target**2 - 256)
    )
    s, p, w = sympy.symbols("s p w")
    a, b, c = sympy.symbols("A B C")
    u = a + s**2 - p
    v = b + s*(a + s**2 - 2*p)
    linear_coefficient = sympy.expand((w**2 - s*w + p)*(w**3 + s*w**2 + u*w + v)).coeff(w)
    resolvent = 5*s**4 + 2*a*s**2 - 4*b*s + a**2 - 4*c
    assert sympy.expand((2*p - 3*s**2 - a)**2 - resolvent + 4*(linear_coefficient - c)) == 0
    assert sympy.factor(resolvent.subs({a: -2, b: 0, c: 1})) == s**2*(5*s**2 - 4)
    print("Quadratic-factor resolvent verified symbolically, including the doubly degenerate quintic")


def verify_quintic_infinity_orbits():
    degree = 5
    affine_group = tuple(
        tuple((multiplier*label + offset) % degree for label in range(degree))
        for multiplier in range(degree) if gcd(multiplier, degree) == 1
        for offset in range(degree)
    )
    remaining = {
        (pair, sign) for pair in combinations(range(degree), 2) for sign in (0, 1)
    }
    sizes = []
    while remaining:
        pair, sign = min(remaining)
        orbit = {
            (tuple(sorted(action[label] for label in pair)), (sign + parity(action)) % 2)
            for action in affine_group
        }
        sizes.append(len(orbit))
        remaining.difference_update(orbit)
    assert sizes == [10, 10]
    print(f"Quintic infinity: {len(affine_group)} affine permutations, coset orbit sizes {sizes}")


def verify_cubic_discriminant_square_class():
    x, target, y, a, b, c = sympy.symbols("x target y A B C")
    discriminant = sympy.discriminant(a*x**3 + b*x + c - target, x)
    difference = (y - 3*a*(c - target)) * (y + 3*a*(c - target))
    assert sympy.expand(discriminant + 3*y**2 - 3*difference + 4*a*b**3) == 0
    monic_example = discriminant.subs({a: 1, b: -1, c: 0})
    assert sympy.Poly(monic_example, target, modulus=3).as_expr() == 1
    print("Cubic discriminant identity and the obstruction modulo 3 verified")


def verify_three_kummer_kernels():
    for dimension in (1, 2, 3):
        space = tuple(product(range(3), repeat=dimension))
        normals = tuple(form for form in space if any(form))
        slice_points = frozenset(point for point in space if point[0] == 1)
        kernels = {
            form: frozenset(
                point for point in space
                if sum(coefficient*entry for coefficient, entry in zip(form, point)) % 3 == 0
            )
            for form in normals
        }
        covers = 0
        for triple in combinations_with_replacement(normals, 3):
            kernel_sets = tuple(kernels[form] for form in triple)
            assert len(frozenset.union(*kernel_sets)) < len(space)
            if slice_points <= frozenset.union(*kernel_sets):
                covers += 1
                translated = tuple(kernel & slice_points for kernel in kernel_sets)
                assert sum(map(len, translated)) == len(slice_points)
                first = triple[0][1:]
                assert any(first)
                multiples = {first, tuple(2*entry % 3 for entry in first)}
                assert all(form[1:] in multiples for form in triple)
        print(f"Kummer dimension {dimension}: {covers} triples cover the affine slice")


def polynomial_mod(coefficients, point, modulus):
    value = 0
    for coefficient in coefficients:
        value = (value * point + coefficient) % modulus
    return value


def verify_period_doubling():
    fixed_word = "0"
    for _ in range(12):
        fixed_word = "".join("01" if char == "0" else "00" for char in fixed_word)
    for depth in range(1, 7):
        size = (4**depth - 1) // 3
        direct_count = sum(
            ((index & -index).bit_length() - 1) % 2
            for index in range(1, size + 1)
        )
        substitution_count = fixed_word[:size].count("1")
        assert direct_count == substitution_count
        assert 3*substitution_count - size == -depth
        print(f"period doubling n={size}: {substitution_count} ones, discrepancy {-depth}")


if __name__ == "__main__":
    verify_discriminant_group_filter()
    verify_polynomial_examples()
    verify_quintic_infinity_orbits()
    verify_cubic_discriminant_square_class()
    verify_three_kummer_kernels()
    verify_period_doubling()
