"""Executable finite certificates for the unrestricted affine support-rank bound."""
import itertools
import json
import math
import sys

from field import Field
from native import affine_sets, native_catalogue, uint


def incidence(n):
    gaussian = [[1]]
    for d in range(1, n+1):
        previous = gaussian[-1]
        gaussian.append([1] + [
            previous[j-1] + (previous[j] << j) for j in range(1, d)
        ] + [1])
    return [[x << (d-j) for j, x in enumerate(row)] for d, row in enumerate(gaussian)]


def period(data, p, n):
    prefix, word = data["prefix"], data["word"]
    if (not isinstance(prefix, list) or not isinstance(word, list)
            or len(prefix) > 512 or not 1 <= len(word) <= 512):
        raise ValueError("invalid eventual-period presentation")
    for value in prefix + word:
        uint(value, 1)
    length = next(k for k in range(1, len(word)+1)
                  if len(word) % k == 0 and word == word[:k]*(len(word)//k))
    mismatch = next((i for i, value in enumerate(prefix)
                     if value != word[(i-len(prefix)) % length]), None)
    m, power = 1, 2 % p
    while power != 1:
        m, power = m+1, power*2 % p
    coprime = length
    while coprime % p == 0:
        coprime //= p
    admissible = mismatch is None and m % coprime == 0
    growth = ("zero" if not any(prefix+word) else
              "singly_exponential" if admissible else "superexponential")
    mask = (prefix + [word[i % length] for i in range(max(0, n+1-len(prefix)))])[:n+1]
    return mask, {"growth": growth, "least_tail_period": length, "order_of_two": m,
                  "prefix_mismatch_dimension": mismatch}


def coordinates(amplitudes, counts, field):
    coefficients = []
    for amplitude, row in zip(amplitudes, counts):
        coefficient = amplitude
        for c, count in zip(coefficients, row):
            coefficient = field.subtract[coefficient][field.product[c][count]]
        coefficients.append(coefficient)
    return coefficients


def powered_rank_bound(r, field):
    if not r:
        return 0
    return math.comb(r+field.p-2, field.p-1)**field.a


def invert_bound(rank, field):
    low, high = 0, rank
    while low < high:
        mid = (low+high)//2
        if powered_rank_bound(mid, field) < rank:
            low = mid+1
        else:
            high = mid
    return low


def rank_report(data, n, mask, field):
    counts = incidence(n)
    reduced = [[c % field.p for c in row] for row in counts]
    totals = counts[-1]
    coefficients = coordinates(mask, reduced, field)

    def cost(schedule):
        return sum(weight for value, weight in zip(schedule, totals) if value)

    boolean = cost(coefficients)
    diagonal = totals[mask.index(1)] if any(mask) else 0
    algebraic = invert_bound(boolean, field)
    lower = max(diagonal, algebraic)
    upper, best_schedule = boolean, mask
    searched = 0
    search_size = (field.q-1)**sum(mask)
    exact_invariant = None
    if upper == lower:
        exact_invariant = upper
    elif n <= 16 and search_size <= 20000:
        domain = [range(1, field.q) if bit else (0,) for bit in mask]
        for schedule in itertools.product(*domain):
            searched += 1
            rank = cost(coordinates(schedule, reduced, field))
            if rank < upper:
                upper, best_schedule = rank, list(schedule)
            if upper == lower:
                break
        exact_invariant = upper
    output = {
        "width": n, "field_size": field.q, "mask": mask,
        "affine_flat_counts": totals, "boolean_coefficients": coefficients,
        "boolean_rank": boolean, "point_or_flat_diagonal_lower": diagonal,
        "power_lower": algebraic, "power_bound_at_lower": powered_rank_bound(algebraic, field),
        "unrestricted_lower": lower, "unrestricted_upper": upper,
        "invariant_exact_rank": exact_invariant, "upper_amplitudes": best_schedule,
        "invariant_schedules_visited": searched,
    }
    direct = data.get("direct", False)
    if type(direct) is not bool:
        raise ValueError("direct must be Boolean")
    if direct or "matrix" in data:
        if n > 4:
            raise ValueError("direct whole-matrix checks require width at most four")
        flats = affine_sets(n)
        native = [set(f) for f in flats]
        indicator = []
        for left in native:
            row = []
            for right in native:
                size = len(left & right)
                row.append(mask[size.bit_length()-1] if size else 0)
            indicator.append(row)
        direct_rank = field.rank(indicator)
        if direct_rank != boolean:
            raise RuntimeError("direct Boolean rank differs from the incidence certificate")
        output["direct"] = {"number_of_flats": len(flats), "native_pair_checks": len(flats)**2,
                            "boolean_rank": direct_rank}
        if "matrix" in data:
            matrix = data["matrix"]
            if not isinstance(matrix, list) or len(matrix) != len(flats):
                raise ValueError("matrix must have one row per ordered native flat")
            for actual, expected in zip(matrix, indicator):
                if not isinstance(actual, list) or len(actual) != len(flats):
                    raise ValueError("matrix must be square in native flat order")
                if any(bool(uint(x, field.q-1)) != bool(y) for x, y in zip(actual, expected)):
                    raise ValueError("matrix does not have the original support")
            rank = field.rank(matrix)
            if rank < lower or powered_rank_bound(rank, field) < boolean:
                raise RuntimeError("support matrix contradicts the certified bound")
            output["direct"]["candidate_rank"] = rank
            output["unrestricted_upper"] = min(rank, upper)
    output["unrestricted_exact_rank"] = (
        lower if output["unrestricted_upper"] == lower else None
    )
    return output


def run(data):
    n = uint(data["width"], 128)
    field = Field(data["field"]["p"], data["field"].get("modulus", [0, 1]))
    if ("mask" in data) == ("period" in data):
        raise ValueError("provide exactly one finite mask or eventually periodic presentation")
    classification = None
    if "period" in data:
        mask, classification = period(data["period"], field.p, n)
    else:
        mask = data["mask"]
        if not isinstance(mask, list) or len(mask) != n+1:
            raise ValueError("length of finite mask must equal width plus one")
        for bit in mask:
            uint(bit, 1)
    output = rank_report(data, n, mask, field)
    output["period_classification"] = classification
    if "records" in data or "queries" in data:
        output["catalogue"] = native_catalogue(data, mask, n)
    return output


def main():
    try:
        raw = sys.stdin.buffer.read(2_000_001)
        if len(raw) > 2_000_000:
            raise ValueError("input exceeds two million bytes")
        result = run(json.loads(raw))
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as error:
        print(json.dumps({"error": str(error)}), file=sys.stderr)
        return 2
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
