"""Replay the four native upper bounds and the small shadow-construction cases."""

import json
from pathlib import Path

from verify import check_certificate, gewirtz, hoffman_singleton
from verify_overlap import witness


ROOT = Path(__file__).parent


def main():
    for half in range(2, 9):
        folded = witness(half)
        print(f"folded {folded['dimension']}: upper {folded['bound']}")
    for name, graph in (("Hoffman–Singleton", hoffman_singleton()[0]), ("Gewirtz", gewirtz())):
        file = "hoffman.json" if len(graph) == 50 else "gewirtz.json"
        attempts = json.loads((ROOT / file).read_text())
        row = next(attempt for attempt in attempts if "bound" in attempt)
        result = check_certificate(graph, *(row[key] for key in ("phi", "seed", "paid", "left", "right")))
        assert result == row["bound"]
        print(f"{name}: upper {result}")


if __name__ == "__main__":
    main()
