"""Check a frozen candidate independently on the original named map."""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path

from native_oracle import cycles_of, exact_control, successor, verify_native


def incidence(case):
    rotation = successor(case["rotations"])
    face_step = {i: case["mate"][j] for i, j in rotation.items()}
    vertices, faces = cycles_of(rotation), cycles_of(face_step)
    vertex_ids = {dart: k for k, row in enumerate(vertices) for dart in row}
    face_ids = {dart: len(vertices)+k for k, row in enumerate(faces) for dart in row}
    return rotation, vertices, faces, vertex_ids, face_ids


def researcher_case(case):
    rotation, _, _, vertex_ids, _ = incidence(case)
    assert not any(case["low"])
    return {
        "rotation": [rotation[i] for i in range(len(rotation))], "mate": case["mate"],
        "old": case["incumbent"], "caps": case["high"], "amount": case["amount"],
        "donor": vertex_ids[case["donor"]], "receiver": vertex_ids[case["receiver"]],
    }


def recover_original(model):
    vertices = cycles_of(dict(enumerate(model["rotation"])))
    donor = min(vertices[model["donor"]])
    receiver = min(vertices[model["receiver"]])
    return {"rotations": vertices, "mate": model["mate"],
            "incumbent": model["old"], "high": model["caps"], "low": [0] * len(model["old"]),
            "donor": donor, "receiver": receiver, "amount": model["amount"]}


def certify_residual(case, prediction):
    rotation, vertices, faces, v, f = incidence(case)
    source, sink = v[case["receiver"]], v[case["donor"]]
    directed = []
    for dart in rotation:
        now = case["incumbent"][dart]
        if case["high"][dart] > now:
            directed.append((v[dart], f[dart], case["high"][dart] - now))
        if now:
            directed.append((f[dart], v[dart], now))
    if prediction["method"] == "unit":
        labels = prediction["distances"]
        assert len(labels) == len(vertices)+len(faces) and labels[source] == 0
        assert all(type(d) is int and d >= -1 for d in labels)
        for start, end, _ in directed:
            if labels[start] >= 0:
                assert 0 <= labels[end] <= labels[start]+1
        if prediction["status"] == "optimal":
            assert labels[sink] == prediction["objective"]
        else:
            assert labels[sink] == -1
        return "unit distance or reachability"
    if prediction["status"] == "infeasible":
        cut = set(prediction["reachable"])
        assert cut <= set(range(len(vertices)+len(faces))) and source in cut and sink not in cut
        assert sum(c for start, end, c in directed if start in cut and end not in cut) < case["amount"]
        return "bulk capacity cut"
    return "ordinary native exact objective"


def score_case(module, case):
    prediction = module.solve(researcher_case(case))
    assert prediction["status"] in ("optimal", "infeasible"), (case["id"], prediction)
    if case["expected"] is None:
        assert prediction["status"] == "infeasible"
    else:
        assert prediction["status"] == "optimal"
        changed = verify_native(case, prediction["counts"])
        assert changed == prediction["changed"]
        assert len(changed) == prediction["objective"] == case["expected"]
    row = {"id": case["id"], "family": case["family"], "expected": case["expected"],
           "certificate": certify_residual(case, prediction), "prediction": prediction}
    if case["family"] == "cover":
        universe, sets = case["universe_size"], case["cover_sets"]
        constructed = module.cover_case(sets, universe)
        original = recover_original(constructed)
        direct, exact_queries = exact_control(original)
        assert direct is not None and len(verify_native(original, direct)) == case["expected"]
        decoded = module.decode_cover(sets, universe, direct)
        assert len(decoded) == case["minimum_cover_size"]
        assert len(set().union(*(sets[k] for k in decoded))) == universe
        lifted = module.lift_cover(sets, universe, decoded)
        assert len(verify_native(original, lifted)) == case["expected"]
        row["researcher_reduction"] = {"darts": len(constructed["rotation"]),
                                       "decoded_cover": decoded, "lifted": lifted,
                                       "ordinary_queries": exact_queries}
    return row


def run(module, packet):
    rows = [score_case(module, case) for case in packet["configurations"]]
    uncovered = module.cover_case([[0], []], 2)
    refusal = module.solve(uncovered)
    assert refusal["status"] == "infeasible"
    uncovered_cut = certify_residual(recover_original(uncovered), refusal)
    sets = [[0], [1], [2], [0,2], [0,1,2]]
    gap_case = recover_original(module.cover_case(sets, 3))
    separate = verify_native(gap_case, module.lift_cover(sets, 3, [0,1,2]))
    together = verify_native(gap_case, module.lift_cover(sets, 3, [4]))
    assert len(separate) == 10 and len(together) == 8
    direct, exact_queries = exact_control(gap_case)
    assert direct is not None and len(verify_native(gap_case, direct)) == len(together)
    cut_rejections = 0
    for tampered_cut in ([], refusal["reachable"] + [1000]):
        try:
            certify_residual(recover_original(uncovered), refusal | {"reachable": tampered_cut})
        except AssertionError:
            cut_rejections += 1
    assert cut_rejections == 2
    distance_rejections = 0
    unit = next(row for row in rows if row["prediction"]["method"] == "unit"
                and row["prediction"]["status"] == "optimal")
    case = next(case for case in packet["configurations"] if case["id"] == unit["id"])
    _, _, _, vertex_ids, _ = incidence(case)
    labels = unit["prediction"]["distances"].copy()
    for dart in (case["donor"], case["receiver"]):
        bad = labels.copy()
        bad[vertex_ids[dart]] += 1
        try:
            certify_residual(case, unit["prediction"] | {"distances": bad})
        except AssertionError:
            distance_rejections += 1
    assert distance_rejections == 2
    disconnected = {"rotation":[0,1,2,3], "mate":[1,0,3,2],
                    "old":[0]*4, "caps":[1]*4, "donor":0, "receiver":1, "amount":1}
    guard_rejections = 0
    for invalid in (disconnected, researcher_case(case) | {"amount": True},
                    researcher_case(case) | {"receiver": researcher_case(case)["donor"]}):
        try:
            module.solve(invalid)
        except ValueError:
            guard_rejections += 1
    assert guard_rejections == 3
    return {"seed": packet["seed"], "configurations": len(rows), "rows": rows,
            "certificate_types": dict(Counter(row["certificate"] for row in rows)),
            "strict_support_gap": {"feasible_support": len(separate),
                                   "minimum_support": len(together), "ordinary_queries": exact_queries},
            "tamper_rejections": cut_rejections + distance_rejections,
            "guard_rejections": guard_rejections,
            "uncovered_element_case": {"prediction": refusal, "certificate": uncovered_cut}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--candidate", required=True, type=Path)
    cli.add_argument("--packet", required=True, type=Path)
    args = cli.parse_args()
    spec = importlib.util.spec_from_file_location("map_revision", args.candidate)
    candidate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(candidate)
    print(json.dumps(run(candidate, json.loads(args.packet.read_text())), indent=2, sort_keys=True))
