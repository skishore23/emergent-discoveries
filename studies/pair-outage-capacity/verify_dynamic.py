"""Check streamed updates on original graphs with an independent exact solver."""

from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys

from independent_oracle import check_answer, exact


def examples():
    four_vertices = list(combinations(range(4), 2))
    gray = []
    for step in range(1, 1 << len(four_vertices)):
        current = step ^ (step >> 1)
        old = (step - 1) ^ ((step - 1) >> 1)
        bit = current ^ old
        gray.append(("insert" if current & bit else "delete", *four_vertices[bit.bit_length() - 1]))
    yield "four-vertex Gray-code stream", 4, gray

    star = [("insert", 0, leaf) for leaf in range(1, 7)]
    blink = [("insert", 7, 8), ("delete", 7, 8)] * 4
    clear_star = [("delete", x, y) for _, x, y in reversed(star)]
    yield "seven-edge star transition", 10, star + blink + clear_star

    edges = [(4, n) for n in (3, 9, 27, 31, 87)] + [
        (65, n) for n in (3, 9, 25, 32, 96)
    ]
    spokes = [("insert", x, y) for x, y in edges]
    switch = [("insert", 4, 65), ("delete", 65, 4)] * 3
    clear_spokes = [("delete", x, y) for x, y in edges]
    yield "simultaneous degree-class changes", 97, spokes + switch + clear_spokes


def main():
    candidate = Path(__file__).with_name("dynamic_outages.py")
    total = 0
    for name, n, updates in examples():
        rows = [json.dumps({"n": n}), *(json.dumps(edit) for edit in updates)]
        completed = subprocess.run(
            [sys.executable, "-B", str(candidate), "--jsonl", "--audit"],
            input="\n".join(rows) + "\n",
            capture_output=True,
            text=True,
            check=True,
            timeout=30,
        )
        live = set()
        for (kind, a, b), line in zip(updates, completed.stdout.splitlines(), strict=True):
            edge = tuple(sorted((a, b)))
            if kind == "insert":
                assert edge not in live
                live.add(edge)
            else:
                live.remove(edge)
            case = {"n": n, "outages": [list(pair) for pair in sorted(live)]}
            answer = json.loads(line)
            check_answer(case, answer)
            assert answer["capacity"] == exact(case)["capacity"], (name, kind, edge, answer)
            total += 1
        print(f"{name}: {len(updates)} verified updates")
    print(f"{total} original update answers verified")


if __name__ == "__main__":
    main()
