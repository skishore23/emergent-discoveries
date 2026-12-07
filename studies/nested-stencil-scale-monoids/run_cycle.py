"""Replay registered sources with same queries for both exact controls."""
import json
import resource
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
from time import perf_counter, process_time

from candidate import compile_stencil, lift
from controls import Native, Residues
from verify import verify


def minimal(generators):
    keep = []
    for d in sorted(set(generators)):
        if not keep or Residues(keep).select(d) is None:
            keep.append(d)
    return keep


def replay(source):
    elapsed, cpu = Counter(), Counter()

    def measure(key, fn, *args, **kwargs):
        wall_start, cpu_start = perf_counter(), process_time()
        try:
            return fn(*args, **kwargs)
        finally:
            elapsed[key] += perf_counter() - wall_start
            cpu[key] += process_time() - cpu_start

    a, b, scales = (source[key] for key in ("a", "b", "scales"))
    if not a or not b or any(type(i) is not int or i <= 0 for i in a + b + scales):
        raise ValueError("positive integers and nonempty generators required")
    if max(a + b + scales).bit_length() > 128 or max(min(a), min(b)) > 4096:
        raise ValueError("outside frozen resource guard")
    if len(a + b) > 24 or len(scales) > 64:
        raise ValueError("outside frozen resource guard")
    residue_a = measure("residue_build", Residues, a)
    residue_b = measure("residue_build", Residues, b)
    if any(residue_a.select(d) is None for d in b):
        raise ValueError("B is not contained in A")
    canonical = measure("overlap", lambda: [minimal(a), minimal(b)])
    stencil, expr = measure("compile", compile_stencil, a, b)
    generator_bits = sum(d.bit_length() for d in set(a) | set(b))
    degrees = [Counter(labels[i] for labels in stencil["cells"].values()) for i in range(3)]
    if len(stencil["cells"]) > 32 * generator_bits or any(
        d != 2 for axis in degrees[:2] for d in axis.values()
    ) or max(degrees[2].values()) > 4:
        raise ValueError("sparse size or degree bound failed")
    if any(set(degree) != set(quota) for degree, quota in zip(degrees, stencil["quotas"])):
        raise ValueError("ledger domain differs from original incidences")
    native = measure("native_build", Native, stencil, (0, 1, 2))
    pairs = {}
    for axes in combinations(range(3), 2):
        pair = measure("native_build", Native, stencil, axes)
        witness = measure("native_query", pair.solve, 1)
        if witness is None:
            raise ValueError("pair infeasible")
        measure("verify", verify, stencil, 1, witness, axes)
        pairs[str(axes)] = witness
    q0 = min(b)
    fractional = measure("lift", lift, stencil, expr, q0, {q0: 1})
    measure("verify", verify, stencil, q0, fractional, zero=True)
    records = []
    for q in scales:
        for zero, control in ((False, residue_a), (True, residue_b)):
            selected = measure("residue_query", control.select, q)
            native_witness = measure("native_query", native.solve, q, zero)
            if (selected is None) != (native_witness is None):
                raise ValueError(f"native disagreement at scale {q}, zero={zero}")
            witness = None
            if selected is not None:
                witness = measure("lift", lift, stencil, expr, q, selected)
                measure("verify", verify, stencil, q, witness, zero=zero)
                measure("verify", verify, stencil, q, native_witness, zero=zero)
            records.append(dict(scale=q, zero=zero, candidate=witness, native=native_witness))
    return dict(canonical=canonical, source=source, stencil=stencil,
                fraction=dict(scale=q0, witness=fractional), pairs=pairs, records=records,
                generator_bits=generator_bits, cell_count=len(stencil["cells"]),
                exact_queries=2 * len(scales) + 3, elapsed=dict(elapsed), cpu=dict(cpu))


def main():
    started, cpu_start = perf_counter(), process_time()
    source_path, output_path = map(Path, sys.argv[1:])
    source_bytes = source_path.read_bytes()
    sources = json.loads(source_bytes)
    results = []
    status = "passed"
    try:
        for source in sources:
            results.append(replay(source))
    except Exception as exc:
        status = "failed"
        results.append(dict(source=source, failure=repr(exc)))
    serial_started, serial_cpu = perf_counter(), process_time()
    payload = json.dumps(results, indent=2)
    output = dict(status=status, input_bytes=len(source_bytes), payload_bytes=len(payload),
                  elapsed_through_payload=perf_counter() - started,
                  cpu_through_payload=process_time() - cpu_start,
                  serialization_wall=perf_counter() - serial_started,
                  serialization_cpu=process_time() - serial_cpu,
                  peak_rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    output_path.write_text('{"accounting": ' + json.dumps(output)
                           + ', "results": ' + payload + '}\n')
    print(json.dumps(output))
    if status != "passed":
        raise SystemExit(1)


if __name__ == "__main__":
    main()

