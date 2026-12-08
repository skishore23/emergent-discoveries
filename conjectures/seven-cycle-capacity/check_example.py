"""Check the worked exchange and exact arithmetic around the pending claim."""

import re
from pathlib import Path


def unpack(middle):
    blocks = (45, 45, 45, 45, *middle, 37, 6110, 24)
    return tuple(block // 7**i % 7 for block in blocks for i in range(5))


def confusable(left, right):
    return all((a - b) % 7 in (0, 1, 6) for a, b in zip(left, right))


def main():
    old = [unpack(pair) for pair in ((14733, 16046), (10219, 13358))]
    blocker_replacement = unpack((2385, 16040))
    target = unpack((12277, 13358))
    assert not confusable(*old)
    assert not confusable(blocker_replacement, target)
    assert [confusable(blocker_replacement, word) for word in old] == [True, False]
    assert [confusable(target, word) for word in old] == [True, True]

    spec = Path(__file__).with_name("Spec.lean").read_text(encoding="utf-8")
    numbers = {
        key: int(value)
        for key, value in re.findall(
            r"^def (mass|lavMass|singletonMass|endpoint) : ℕ := ([0-9]+)$",
            spec,
            re.MULTILINE,
        )
    }
    mass = numbers["mass"]
    endpoint = numbers["endpoint"]
    assert numbers["lavMass"] < numbers["singletonMass"] < mass
    assert endpoint**700 < mass * 10**21000 < (endpoint + 1)**700
    print("PASS: worked native conflict pattern, exact cardinality comparisons and root bracket.")


if __name__ == "__main__":
    main()
