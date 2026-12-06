"""Reproduce the exact forcing solver and check all emitted witnesses."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from independent_forcing import check_packets


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    study = Path(__file__).resolve().parent
    manifest = json.loads((study / "manifest.json").read_text())
    for name, digest in manifest["source_sha256"].items():
        if hashlib.sha256((study / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Digest mismatch: {name}")
    with TemporaryDirectory(prefix="emergent-forcing-") as folder:
        out = Path(folder)
        subprocess.run(
            [sys.executable, "-B", str(study / "research/check.py"), str(out)],
            cwd=study,
            check=True,
            capture_output=True,
        )
        witnesses = out / "witnesses.json"
        assert (
            hashlib.sha256(witnesses.read_bytes()).hexdigest()
            == manifest["witnesses_sha256"]
        )
        counts = json.loads((out / "measurements.json").read_text())["checks"]
        assert counts == manifest["checks"]
        example = json.loads((study / "demo-11.json").read_text())
        assert json.loads(witnesses.read_text())["witnesses"]["11"] == example
        print(json.dumps(check_packets(witnesses), indent=2))


if __name__ == "__main__":
    main()
