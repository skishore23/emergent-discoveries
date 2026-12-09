"""Check the public native recovery packet against original conflict tuples."""

import json
from pathlib import Path

from adapter import consume, lift
from independent import PhaseChecker
from native import compile_instance, decompose, prime_supports, project


if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    cert = json.loads((base.parent/"rounding-synthesis/products-with-feedback.json").read_text())
    accepted = 0
    for packet in sorted((base/"workload").glob("*.json")):
        data = json.loads(packet.read_text())
        owners, graph = compile_instance(data)
        projected = project(owners, graph)
        original, _ = prime_supports(owners, projected)
        profiles, products = decompose(owners, projected)
        proposal = {"support": [sorted(r) for r in original], "profiles": profiles, "products": products}
        optimum, _, checks = PhaseChecker(data).decisions(original)
        fixture, refusal = consume(data, proposal)
        if fixture is not None:
            assert lift(data, fixture, cert)["original_atoms"]
            accepted += 1
        print(packet.stem, checks, optimum, "certified rounding" if refusal is None else refusal["refusal"])
    assert accepted == 6
