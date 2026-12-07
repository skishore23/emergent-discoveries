"""Sparse compiler and named reconstruction for bounded signed integer equations."""
from fractions import Fraction

MAX_CELLS = 1024
MAX_VARIABLES = 128
MAX_EQUATIONS = 256
MAX_SCALE_BITS = 128
LEDGERS = ("rows", "columns", "bins")


class ImpossibleEquation(ValueError):
    """An equation has no solution even considered alone in the unit box."""


def valid_scale(q):
    return type(q) is int and q > 0 and q.bit_length() <= MAX_SCALE_BITS


def compile_system(n, equations):
    """Compile [(integer coefficient list, integer rhs)], without inspecting a solution."""
    if type(n) is not int or not 0 <= n <= MAX_VARIABLES or len(equations) > MAX_EQUATIONS:
        raise ValueError("variable or equation limit")
    totals = [[0, 0] for _ in range(n)]
    admitted_rows = []
    for row_id, (coefficients, rhs) in enumerate(equations):
        if len(coefficients) != n or type(rhs) is not int:
            raise ValueError("invalid equation")
        if any(type(a) is not int for a in coefficients):
            raise ValueError("coefficients must be integers")
        positive = sum(a for a in coefficients if a > 0)
        negative = -sum(a for a in coefficients if a < 0)
        if not -negative <= rhs <= positive:
            raise ImpossibleEquation(f"equation {row_id} contradicts the unit box")
        if positive + negative == 0:
            continue
        for i, a in enumerate(coefficients):
            totals[i][a < 0] += abs(a)
        admitted_rows.append((row_id, coefficients, rhs + negative, positive + negative))
    sizes = []
    for positive, negative in totals:
        k = max(2, positive, negative)
        sizes.append(k + int(positive == negative == k))
    if 4 * sum(sizes) > MAX_CELLS:
        raise ValueError("expanded cell limit")

    source = {ledger: {} for ledger in LEDGERS}
    source["cells"] = {}
    pools = {}
    slots = {}
    for i, k in enumerate(sizes):
        for copy in ("main", "mirror"):
            prefix = f"v{i}.{copy}"
            for j in range(k):
                source["rows"][f"{prefix}.r{j}"] = 1
                source["columns"][f"{prefix}.c{j}"] = 1
                for sign in ("pos", "neg"):
                    name = f"{prefix}.{sign}{j}"
                    column = j if sign == "pos" else (j + 1) % k
                    source["cells"][name] = [f"{prefix}.r{j}", f"{prefix}.c{column}", None]
                    slots[name] = (i, copy, sign)
            if copy == "main":
                for sign in ("pos", "neg"):
                    pools[i, sign] = [f"{prefix}.{sign}{j}" for j in range(k)]

    def mirrored(cell):
        return cell.replace(".main.", ".mirror.")

    def attach(bin_name, quota, cell_names):
        source["bins"][bin_name] = quota
        for name in cell_names:
            source["cells"][name][2] = bin_name

    for row_id, coefficients, main_quota, degree in admitted_rows:
        used = []
        for i, a in enumerate(coefficients):
            sign = "pos" if a > 0 else "neg"
            used.extend(pools[i, sign].pop() for _ in range(abs(a)))
        attach(f"eq{row_id}.main", main_quota, used)
        attach(f"eq{row_id}.mirror", degree - main_quota, list(map(mirrored, used)))
    for free in pools.values():
        for cell in free:
            attach(f"link.{cell}", 1, [cell, mirrored(cell)])
    anchors = [f"v{i}.main.pos0" for i in range(n)]
    return source, slots, anchors


def encode_counts(slots, coordinates, q):
    """Lift a reduced grid point; equation validation is by native replay."""
    if not valid_scale(q):
        raise ValueError("invalid scale")
    values = [Fraction(t) * q for t in coordinates]
    if any(x.denominator != 1 or not 0 <= x <= q for x in values):
        raise ValueError("coordinates are not on the scale grid")
    counts = {}
    for cell, (i, copy, sign) in slots.items():
        count = int(values[i])
        complemented = (copy == "mirror") != (sign == "neg")
        counts[cell] = q - count if complemented else count
    return counts


def decode_counts(anchors, counts, q):
    return [Fraction(counts[cell], q) for cell in anchors]


def layer_intervals(counts):
    return {cell: [0, count] for cell, count in counts.items()}


def dyadic_system(n):
    if type(n) is not int or not 1 <= n <= MAX_VARIABLES:
        raise ValueError("invalid dyadic size")
    equations = []
    for i in range(n):
        row = [0] * n
        row[i] = 2
        if i + 1 < n:
            row[i + 1] = -1
        equations.append((row, int(i + 1 == n)))
    return equations, [Fraction(1 << i, 1 << n) for i in range(n)]


def digit_system(divisor):
    if type(divisor) is not int or divisor < 1 or divisor.bit_length() > MAX_VARIABLES:
        raise ValueError("invalid divisor")
    digits = f"{divisor:b}"
    equations = []
    prefix = 1
    levels = [Fraction(1, divisor)]
    for i, digit in enumerate(digits[1:]):
        row = [0] * len(digits)
        row[i] = 2
        row[0] += int(digit)
        row[i + 1] = -1
        equations.append((row, 0))
        prefix = 2 * prefix + int(digit)
        levels.append(Fraction(prefix, divisor))
    row = [0] * len(digits)
    row[-1] = 1
    equations.append((row, 1))
    return equations, levels

