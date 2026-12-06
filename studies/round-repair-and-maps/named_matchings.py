"""Development oracle. Applies each matching directly to named observations."""

import json
from collections import Counter
from math import comb, factorial


def matchings(unused):
    if not unused:
        yield ()
        return
    first, *rest = unused
    yield from matchings(rest)
    for index, second in enumerate(rest):
        remaining = rest[:index] + rest[index + 1 :]
        for matching in matchings(remaining):
            yield ((first, second),) + matching


def cycle_types(total, lower=2):
    if total == 0:
        yield ()
    for first in range(lower, total + 1):
        for suffix in cycle_types(total - first, first):
            yield (first,) + suffix


def observations(lengths):
    values = []
    for length in lengths:
        start = len(values)
        values.extend(range(start + 1, start + length))
        values.append(start)
    return values


def profile(permutation):
    remaining = set(range(len(permutation)))
    lengths = []
    while remaining:
        value = min(remaining)
        length = 0
        while value in remaining:
            remaining.remove(value)
            length += 1
            value = permutation[value]
        lengths.append(length)
    return tuple(sorted(lengths))


def all_outcomes(original, plans):
    optima = {}
    for matching in plans:
        repaired = original.copy()
        for one, two in matching:
            repaired[one], repaired[two] = repaired[two], repaired[one]
        resulting_profile = profile(repaired)
        if resulting_profile not in optima or len(matching) < len(optima[resulting_profile]):
            optima[resulting_profile] = matching
    return optima


def main():
    summary = Counter()
    for size in range(2, 10):
        plans = list(matchings(list(range(size))))
        assert len(set(plans)) == len(plans)
        counts = Counter(map(len, plans))
        for pairs, count in counts.items():
            assert count == comb(size, 2 * pairs) * factorial(2 * pairs) // (
                2**pairs * factorial(pairs)
            )
        for lengths in cycle_types(size):
            optima = all_outcomes(observations(lengths), plans)
            for period in range(2, size + 1):
                if size % period:
                    continue
                answer = optima.get((period,) * (size // period))
                summary["scanned_decisions"] += 1
                if answer is not None:
                    summary["feasible"] += 1
                if period == 2:
                    # A product of two involutions has paths and even
                    # alternating cycles. Only cycles give paired orbit lengths.
                    odd_counts = Counter(length for length in lengths if length % 2)
                    assert (answer is not None) == all(c % 2 == 0 for c in odd_counts.values())
    examples = {}
    for lengths, period in [((3, 5), 2), ((3, 3), 2), ((2, 2, 3, 5), 6)]:
        plans = list(matchings(list(range(sum(lengths)))))
        answer = all_outcomes(observations(lengths), plans).get(
            (period,) * (sum(lengths) // period)
        )
        examples[str((lengths, period))] = {
            "matchings": len(plans), "minimum": None if answer is None else len(answer)
        }
    print(json.dumps({"summary": summary, "examples": examples}, indent=2))


if __name__ == "__main__":
    main()
