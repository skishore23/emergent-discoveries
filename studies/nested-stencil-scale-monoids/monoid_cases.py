"""Independent positive-scale spectrum groups for the frozen check."""

from random import Random


def cases(seed):
    rng = Random(seed)
    inputs = [
        ("coprime-face-with-gaps", "same-feasible-system", [4, 7, 9], [7, 9], [1, 4, 7, 8, 9, 11, 14, 16, 17, 25, 48]),
        ("one-divisor-face", "same-feasible-system", [4, 7, 9], [7], [1, 4, 7, 8, 9, 14, 21, 22, 35]),
        ("equal-feasible-and-optimal", "same-feasible-system", [4, 7, 9], [4, 7, 9], [1, 4, 5, 7, 8, 9, 14, 29]),
        ("even-optimum-spectrum", "different-gcd", [6, 9, 20], [18, 20], [1, 6, 9, 12, 15, 18, 20, 28, 38, 57, 117]),
        ("joint-nontrivial-gcd", "different-gcd", [8, 12, 22], [24, 44], [1, 4, 8, 12, 20, 22, 24, 32, 44, 48, 76]),
        ("long-binary-generator", "binary-generator-lengths", [6, 17, 1048579], [119, 1048579],
         [1, 6, 17, 119, 120, 238, 1024, 1048578, 1048579, 1048580, 1048698]),
        ("unbalanced-coprime-optimum", "binary-generator-lengths", [5, 11, 40], [51, 55],
         [1, 5, 11, 40, 51, 52, 54, 55, 56, 106, 204]),
    ]
    rows = []
    for name, group, available, optimal, scales in inputs:
        rng.shuffle(available)
        rng.shuffle(optimal)
        rows.append({"id": name, "group": group, "available": available,
                     "optimal": optimal, "scales": scales})
    return rows


if __name__ == "__main__":
    import json
    import sys
    from pathlib import Path

    seed, output, researcher = sys.argv[1:]
    grouped = cases(int(seed))
    Path(output).write_text(json.dumps(grouped, sort_keys=True, indent=2) + "\n")
    original = [{"id": row["id"], "group": row["group"], "a": row["available"],
                 "b": row["optimal"], "scales": row["scales"]} for row in grouped]
    Path(researcher).write_text(json.dumps(original, sort_keys=True, indent=2) + "\n")
