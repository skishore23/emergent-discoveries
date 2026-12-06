"""Replay the closed sparse-erasure cases with separate native checks."""

import gzip
import json
from pathlib import Path

from masked_capacity import solve
from masked_verify import verify
from native_reference import check_lower, exact


def main():
    source = Path(__file__).resolve().parent / "data" / "masked-cases.json.gz"
    with gzip.open(source, "rt") as stream:
        cases = json.load(stream)["cases"]
    totals = {"cases": 0, "original_witnesses": 0, "direct_exact_cases": 0}
    for case in cases:
        instance = case["instance"]
        answer = json.loads(json.dumps(solve(instance)))
        check_lower(instance, answer)
        verify({"instance": instance, "result": answer})
        assert answer["capacity"] == case["capacity"], case["id"]
        if len(instance["table"]) == 6:
            reference, _ = exact(instance)
            assert reference["capacity"] == answer["capacity"], case["id"]
            totals["direct_exact_cases"] += 1
        totals["cases"] += 1
        totals["original_witnesses"] += len(answer["witnesses"])
    print(json.dumps(totals))


if __name__ == "__main__":
    main()
