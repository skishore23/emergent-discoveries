"""Replay the standalone solver against the independent exact oracle."""

import json
from pathlib import Path
import subprocess
import sys

from independent_oracle import check_answer, check_input, exact


def main():
    path = Path(__file__).resolve().parent
    examples = json.loads((path / "examples.json").read_text())
    for name, case in examples.items():
        check_input(case)
        result = subprocess.run(
            [sys.executable, "-B", str(path / "solve.py")],
            input=json.dumps(case),
            capture_output=True,
            text=True,
            check=True,
            timeout=10,
        )
        answer = json.loads(result.stdout)
        check_answer(case, answer)
        capacity = exact(case)["capacity"]
        if answer["capacity"] != capacity:
            raise ValueError(f"{name}: solver returned {answer['capacity']}, expected {capacity}")
        print(f"{name}: verified capacity {capacity}")


if __name__ == "__main__":
    main()
