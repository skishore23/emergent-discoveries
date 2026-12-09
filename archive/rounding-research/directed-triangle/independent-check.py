"""Independent arithmetic verification of the finite graph reduction."""

from collections import defaultdict
from itertools import combinations_with_replacement, product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def relaxed(d, lower):
    return [p for p in combinations_with_replacement(range(lower, d), d)
            if sum(p) <= d*(d-1)//2-2 and sum(x <= d-3 for x in p) >= 4]


def slack(n, d, a, b):
    m = n-1-2*d
    eligible = sum(x+y >= 2*d-m for x in a for y in b)
    required = max(0, 2*d*d-d-d*m-sum(a)-sum(b))
    return eligible-required


def main():
    verified = defaultdict(set)
    for line in (ROOT / "independent-profiles.tsv").read_text().splitlines():
        d, *profile = map(int, line.split())
        verified[d].add(tuple(profile))
    assert [len(verified[d]) for d in (4,5,6,7)] == [1,5,21,85]
    assert {r for r in verified[7] if min(r) >= 2} == {(2,)*7}
    margins = {}
    for n,d in [(12,4),(15,5),(18,6),(20,7),(21,7),(23,8)]:
        profiles = verified[d] if n == 21 else relaxed(d,3*d-n+1)
        margins[n] = max(slack(n,d,a,b) for a,b in product(profiles,repeat=2))
    assert margins == {12:-8,15:-6,18:-3,20:-13,21:-2,23:-4}

    # In the n=21 irregular branch, at least six of the eight in-neighbors
    # receive an arc from C. They cannot send to A.
    irregular = {g:g*(g-1)//2+g*(8-g)+5-6*g for g in range(6,9)}
    assert max(irregular.values()) == -4
    print(json.dumps({"regular_slack": margins, "irregular_slack": irregular,
                      "max_rooted_profile_sizes": {d:len(p) for d,p in sorted(verified.items())},
                      "finite_scope": "1 <= n <= 23", "verification": "paper reduction + exact finite certificates"},
                     sort_keys=True))


if __name__ == "__main__":
    main()
