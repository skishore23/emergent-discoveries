"""Sparse signed equations and named layer witness construction."""
from collections import Counter


def compile_stencil(a, b):
    generators = sorted(set(a) | set(b))
    free = set(b)
    selectors = [f"d{d}" for d in generators]
    equations = []
    previous_sum = None
    for d, selector in zip(generators, selectors):
        previous = selector
        for i, bit in enumerate(bin(d)[3:], 1):
            current = f"{selector}.prefix{i}"
            lhs = Counter({current: 1})
            lhs[previous] -= 2
            lhs[selector] -= int(bit)
            equations.append((dict(lhs), 0))
            previous = current
        total = f"{selector}.sum"
        rhs = {total: 1, previous: -1}
        if previous_sum is not None:
            rhs[previous_sum] = -1
        equations.append((rhs, 0))
        previous_sum = total
    equations.append(({previous_sum: 1}, 1))

    sizes = {}
    for equation, _ in equations:
        for name, coef in equation.items():
            pos, neg = sizes.get(name, (0, 0))
            sizes[name] = pos + max(coef, 0), neg + max(-coef, 0)
    cells, quotas = {}, [{}, {}, {}]
    slots, expressions = {}, {}
    for name, (pos, neg) in sizes.items():
        k = max(2, pos + 1, neg + 1)
        for copy in ("main", "mirror"):
            for i in range(k):
                row = f"{name}.{copy}.r{i}"
                quotas[0][row] = 1
                for sign, j in (("p", i), ("n", (i + 1) % k)):
                    cell = f"{name}.{copy}.{sign}{i}"
                    col = f"{name}.{copy}.c{j}"
                    quotas[1][col] = 1
                    cells[cell] = [row, col, None]
                    expressions[cell] = (name, (sign == "n") != (copy == "mirror"))
        for sign in ("p", "n"):
            slots[name, sign] = list(range(k))

    def assign(name, sign, i, main_bin, mirror_bin):
        cells[f"{name}.main.{sign}{i}"][2] = main_bin
        cells[f"{name}.mirror.{sign}{i}"][2] = mirror_bin

    for j, (equation, rhs) in enumerate(equations):
        main, mirror = f"e{j}.main", f"e{j}.mirror"
        neg = sum(-c for c in equation.values() if c < 0)
        quotas[2][main] = rhs + neg
        quotas[2][mirror] = sum(map(abs, equation.values())) - rhs - neg
        for name, coef in equation.items():
            sign = "p" if coef > 0 else "n"
            for _ in range(abs(coef)):
                assign(name, sign, slots[name, sign].pop(), main, mirror)
    for (name, sign), indices in slots.items():
        for i in indices:
            link = f"{name}.{sign}{i}.link"
            quotas[2][link] = 1
            assign(name, sign, i, link, link)

    return {
        "cells": cells,
        "quotas": quotas,
        "tariff": [f"d{d}.main.p0" for d in generators if d not in free],
        "generators": generators,
    }, expressions


def lift(stencil, expressions, scale, counts):
    values = {}
    partial = 0
    for d in stencil["generators"]:
        selector = f"d{d}"
        base = counts.get(d, 0)
        values[selector] = base
        prefix = base
        for i, bit in enumerate(bin(d)[3:], 1):
            prefix = 2 * prefix + int(bit) * base
            values[f"{selector}.prefix{i}"] = prefix
        partial += prefix
        values[f"{selector}.sum"] = partial
    return {cell: [0, scale - values[var] if complement else values[var]]
            for cell, (var, complement) in expressions.items()}

