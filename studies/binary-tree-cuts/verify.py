"""Reproduce the archived study and compare its exact public evidence."""

import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def read_json(path):
    return json.loads(path.read_text())


def run_json(directory, *args):
    run = subprocess.run(
        [sys.executable, "-B", *args],
        cwd=directory,
        check=True,
        capture_output=True,
        text=True,
    )
    return json.loads(run.stdout)


def require_equal(name, actual, expected):
    if actual != expected:
        raise SystemExit(f"Verification failed: {name}")


def main():
    if not __debug__:
        raise SystemExit(
            "Run without Python optimization so assertion checks are enabled."
        )

    root = Path(__file__).resolve().parent
    expected = root / "expected"
    hashes = read_json(root / "manifest.json")["source_sha256"]
    for name, digest in hashes.items():
        require_equal(
            name, hashlib.sha256((root / name).read_bytes()).hexdigest(), digest
        )

    with TemporaryDirectory(prefix="emergent-tree-cuts-") as folder:
        replay = Path(folder)
        shutil.copytree(root / "research", replay / "research")
        (replay / "freeze.json").write_text(json.dumps({"sha256": hashes}))
        for name in hashes:
            if Path(name).parent == Path("."):
                shutil.copyfile(root / name, replay / name)

        run_json(replay, "research/check.py", "score")
        scored = read_json(replay / "results.json")
        scored.pop("costs")
        require_equal(
            "exhaustive results", scored, read_json(expected / "results.json")
        )
        require_equal(
            "cut witnesses",
            (replay / "witnesses.json").read_bytes(),
            (expected / "witnesses.json").read_bytes(),
        )
        flow = run_json(replay, "independent_cut_check.py", "witnesses.json")
        shapes = run_json(replay, "independent_shape_check.py")
        require_equal(
            "independent flow", flow, read_json(expected / "independent-cut-check.json")
        )
        require_equal(
            "independent shape enumeration",
            shapes,
            read_json(expected / "independent-shape-check.json"),
        )

    print(
        "PASS: exhaustive replay, four cut certificates, and independent shape enumeration"
    )
    print(
        "16-terminal witness: smallest distinguishing shore has size 6, with cut values 3 and 4"
    )


if __name__ == "__main__":
    main()
