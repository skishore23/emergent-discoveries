"""Summarize public development trials without redistributing the word corpus."""

from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from statistics import mean, median
import csv
import json
import sys


def quantiles(times):
    ordered = sorted(times)
    return {"median_ns": median(ordered), "p95_ns": ordered[95*len(ordered)//100],
            "mean_ns": mean(ordered)}


def summarize(path):
    text = path.read_text().splitlines()
    rows = list(csv.DictReader((line for line in text if not line.startswith("#")), delimiter="\t"))
    trials = defaultdict(list)
    for row in rows:
        trials[int(row["radius"])].append({
            "scan": int(row["scan_ns"]),
            "fst_local": int(row["fst_dfa_ns"])+int(row["fst_enum_ns"]),
            "fst_parametric": int(row["parametric_dfa_ns"])+int(row["parametric_enum_ns"]),
            "fst_build_only": int(row["parametric_dfa_ns"]),
            "fst_enum_only": int(row["parametric_enum_ns"]),
            **{k.removesuffix("_ns"): int(row[k]) for k in ("deletion_ns", "bucket_scan_ns", "bucket_share_ns", "bucket_fixed_scan_ns", "bucket_fixed_share_ns")
               if k in row},
        })
    result = {}
    for k, trial in trials.items():
        result[k] = {"timings": {v: quantiles([row[v] for row in trial]) for v in trial[0]},
                     "queries_across_passes": len(trial)}
    return {"trace_sha256": sha256(path.read_bytes()).hexdigest(),
            "metadata": [line for line in text if line.startswith("#")], "radius": result}


if __name__ == "__main__":
    print(json.dumps(summarize(Path(sys.argv[1])), sort_keys=True, indent=2))
