"""Check the overlapping-center certificate on antipodal folded cubes."""

from itertools import combinations
import json
from math import comb
from pathlib import Path

from verify import check_certificate, folded


def witness(half):
    width = 2 * half
    dimension = width + 1
    size = 1 << width
    vertices = set(range(size))
    antipode = size - 1
    flip_high = antipode ^ ((1 << half) - 1)
    block = half - half % 2

    def shadow(sets, lower):
        result = set()
        for mask in sets:
            for coordinate in range(width):
                bit = 1 << coordinate
                if bool(mask & bit) == lower:
                    result.add(mask ^ bit)
        return result

    # Prefix counts are optional for validity. Strict majority ensures 2-intersection.
    centers = set()
    for indices in combinations(range(width), half):
        if sum(index < block for index in indices) > block // 2:
            centers.add(sum(1 << index for index in indices))
    other_centers = {x ^ antipode for x in centers}
    lower = shadow(centers, lower=True)
    upper = shadow(centers, lower=False)
    other_lower = shadow(other_centers, lower=True)
    assert not centers & other_centers and not lower & other_lower
    unknown_left = centers | other_centers | lower | other_lower
    unknown_right = centers | upper | other_lower

    def selected(mask):
        weight = bin(mask).count("1")
        return ((weight > half and (weight + half) % 2 == 0) or
                (weight < half and (weight + half) % 2 == 1))

    independent = {mask for mask in vertices if selected(mask)}
    alpha = (size - comb(width, half)) // 2
    assert len(independent) == alpha
    omitted = unknown_left | independent
    assert len(omitted) == alpha + 2 * len(centers)
    # XOR returns to the same native coordinate order used by the Lean statement.
    native = lambda masks: {mask ^ flip_high for mask in masks}
    seed = vertices - native(omitted)
    paid = native(centers)
    left = vertices - native(unknown_left)
    right = vertices - native(unknown_right)
    phi = [v ^ antipode for v in range(size)]
    upper_bound = check_certificate(folded(dimension), phi, seed, paid, left, right)
    expected = size // 2 + comb(block, block // 2) * comb(width - block, half - block // 2) // 2
    assert upper_bound == expected == size - alpha - len(centers)
    return dict(dimension=dimension, alpha=alpha, bound=upper_bound, seed=sorted(seed),
                paid=sorted(paid), left=sorted(left), right=sorted(right))


def main():
    out = []
    for half in range(2, 9):
        record = witness(half)
        print(f"folded {record['dimension']}: alpha={record['alpha']}, "
              f"seed={len(record['seed'])}, paid={len(record['paid'])}, "
              f"upper={record['bound']}", flush=True)
        if half <= 4:
            out.append(record)
    Path(__file__).with_name("overlap.json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
