"""Check the fifth-power seed, the core profile argument, and the record threshold."""

from itertools import combinations, product
import json
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def coordinates(word):
    return tuple(word // 7**axis % 7 for axis in range(5))


def native_code(words, size):
    require(
        len(words) == size and all(type(word) is int and 0 <= word < 7**5 for word in words),
        f"expected {size} packed five-coordinate words",
    )
    require(len(set(words)) == size, "duplicate native word")
    points = [coordinates(word) for word in words]
    for a, b in combinations(points, 2):
        require(
            any((x - y) % 7 in (2, 3, 4, 5) for x, y in zip(a, b)),
            f"confusable pair {a}, {b}",
        )
    return points


def histogram(points, axis):
    return tuple(sum(point[axis] == level for point in points) for level in range(7))


def compatible_profiles(profiles, candidate):
    return {pattern for pattern in profiles if all(need <= have for need, have in zip(pattern, candidate))}


def check(data):
    incumbent = native_code(data["incumbent"], 367)
    core = native_code(data["core"], 357)
    seed = native_code(data["seed"], 366)
    axis = data["axis"]
    require(type(axis) is int and 0 <= axis < 5, "invalid axis")
    removed = data["removed_word"]
    require(
        removed in data["incumbent"] and set(data["seed"]) == set(data["incumbent"]) - {removed},
        "seed differs from the claimed single deletion",
    )
    require(
        {((x + 6) % 7, *rest) for x, *rest in core} <= set(incumbent),
        "incumbent does not contain the recorded translated core",
    )

    profiles = set()
    for original_axis in range(5):
        counts = histogram(core, original_axis)
        for sign, shift in product((-1, 1), range(7)):
            profiles.add(tuple(counts[(sign * level + shift) % 7] for level in range(7)))
    require(len(profiles) == 7, "unexpected core marginal orbit")
    before = compatible_profiles(profiles, histogram(incumbent, axis))
    after = compatible_profiles(profiles, histogram(seed, axis))
    require(len(before) == 1, "incumbent should admit one profile on this axis")
    require(not after, "seed still admits a core profile on the chosen axis")


def check_corruptions(example):
    corrupt = [example | {"seed": example["seed"][:-1] + example["seed"][:1]}]
    corrupt.append(example | {"removed_word": example["seed"][0]})
    for altered in corrupt:
        try:
            check(altered)
        except ValueError:
            continue
        raise ValueError("accepted a corrupted certificate")


def main():
    here = Path(__file__).resolve().parent
    example = json.loads((here / "example.json").read_bytes())
    check(example)
    check_corruptions(example)

    spec = (here.parent / "Spec.lean").read_text(encoding="utf-8")
    masses = dict(re.findall(r"^def (mass|lavMass) : ℕ := ([0-9]+)$", spec, re.MULTILINE))
    require(len(masses) == 2, "missing exact 700-coordinate cardinalities")
    for name, value in masses.items():
        require(367**140 < int(value) < 368**140, f"unexpected integer threshold for {name}")
    print("PASS: native 367, 357 and 366 codes, excluded core profiles, two corruptions and exact integer threshold.")


if __name__ == "__main__":
    main()
