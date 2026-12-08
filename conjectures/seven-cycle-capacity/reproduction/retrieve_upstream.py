"""Retrieve the exact LaVerdi data for the C7 replay."""

from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
from urllib.parse import urlsplit
from urllib.request import urlopen


def main():
    root = Path(__file__).resolve().parent
    sources = json.loads((root / "upstream-sources.json").read_text(encoding="utf-8"))
    for name, entry in sources.items():
        rel = PurePosixPath(name)
        url = urlsplit(entry["url"])
        if rel.is_absolute() or ".." in rel.parts:
            raise ValueError(f"Invalid relative data path: {name}")
        if url.scheme != "https" or url.hostname != "raw.githubusercontent.com":
            raise ValueError(f"Unexpected source for {name}")

        target = root / "benchmark" / rel
        expected = entry["sha256"]
        if target.exists():
            if sha256(target.read_bytes()).hexdigest() != expected:
                raise ValueError(f"Existing file hash mismatch: {name}")
            print(f"Verified {name}")
            continue

        with urlopen(entry["url"], timeout=30) as response:
            data = response.read(4 * 1024 * 1024 + 1)
        if len(data) > 4 * 1024 * 1024 or sha256(data).hexdigest() != expected:
            raise ValueError(f"Downloaded file hash mismatch or size limit: {name}")
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as out:
            out.write(data)
        print(f"Retrieved and verified {name}")


if __name__ == "__main__":
    main()
