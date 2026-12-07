"""Check native witnesses and independently exhaust small native leg assignments."""

import argparse
from itertools import combinations, product
import json
from math import prod
import sys
from time import process_time_ns


ASSIGNMENT_LIMIT = 300_000
EXPANSION_LIMIT = 30_000


def orbits(permutation):
    remaining = set(range(len(permutation)))
    walks = []
    for start in range(len(permutation)):
        if start not in remaining:
            continue
        remaining.remove(start)
        walk = [start]
        dart = permutation[start]
        while dart != start:
            if dart not in remaining:
                raise ValueError("invalid orbit")
            remaining.remove(dart)
            walk.append(dart)
            dart = permutation[dart]
        walks.append(walk)
    return walks


def native_walks(rotation, mate):
    # Walking around a face crosses the edge following the current dart.
    return orbits(rotation), orbits(tuple(mate[rotation[i]] for i in range(len(rotation))))


def expanded_walks(case, counts):
    rotation = list(case["rotation"])
    mate = list(case["mate"])
    for slot, count in enumerate(counts):
        following = rotation[slot]
        for _ in range(count):
            leg = len(rotation)
            rotation[slot] = leg
            rotation.append(following)
            mate.append(leg)
            slot = leg
    remaining = set(range(1, len(rotation)))
    pending = [0]
    while pending:
        dart = pending.pop()
        for following in rotation[dart], mate[dart]:
            if following in remaining:
                remaining.remove(following)
                pending.append(following)
    if remaining:
        raise ValueError("expanded map is disconnected")
    vertices, faces = native_walks(rotation, mate)
    return vertices, faces


def targets(case):
    vertices, faces = native_walks(case["rotation"], case["mate"])
    old = case["old"]
    degrees = [sum(1 + old[dart] for dart in walk) for walk in vertices]
    degrees[case["donor"]] -= case["amount"]
    degrees[case["receiver"]] += case["amount"]
    perimeters = [sum(1 + old[dart] for dart in walk) for walk in faces]
    return vertices, faces, degrees, perimeters


def check_witness(case, counts):
    old = case["old"]
    if type(counts) is not list or len(counts) != len(old):
        raise ValueError("wrong witness length")
    if any(type(count) is not int or not 0 <= count <= cap for count, cap in zip(counts, case["caps"])):
        raise ValueError("count outside native bounds")
    vertices, faces, degrees, perimeters = targets(case)
    if [sum(1 + counts[dart] for dart in walk) for walk in vertices] != degrees:
        raise ValueError("wrong native degrees")
    if [sum(1 + counts[dart] for dart in walk) for walk in faces] != perimeters or sum(counts) != sum(old):
        raise ValueError("wrong native perimeters or leg total")
    expanded = len(counts) + sum(counts) <= EXPANSION_LIMIT
    if expanded:
        native_vertices, native_faces = expanded_walks(case, counts)
        if list(map(len, native_vertices)) != degrees or list(map(len, native_faces)) != perimeters:
            raise ValueError("explicit walk disagrees with native counts")
    return [slot for slot, (a, b) in enumerate(zip(old, counts)) if a != b], expanded


def certify(case, result):
    status = result["status"]
    if status == "limit":
        raise ValueError("search did not finish")
    if status == "optimal":
        changed, expanded = check_witness(case, result["counts"])
        if result["objective"] != len(changed) or result["changed"] != changed:
            raise ValueError("wrong reported changed slots")
    elif status == "infeasible":
        changed, expanded = [], False
    else:
        raise ValueError("unknown result")
    amount = case["amount"]
    if amount == 0:
        if status != "optimal" or changed:
            raise ValueError("wrong zero-amount decision")
        return expanded
    vertices, faces, _, _ = targets(case)
    offset = len(vertices)
    vertex_of = {dart: i for i, walk in enumerate(vertices) for dart in walk}
    face_of = {dart: offset + i for i, walk in enumerate(faces) for dart in walk}
    directed = []
    for dart, (old, cap) in enumerate(zip(case["old"], case["caps"])):
        if old < cap:
            directed.append((vertex_of[dart], face_of[dart], cap - old))
        if old:
            directed.append((face_of[dart], vertex_of[dart], old))
    source, sink = case["receiver"], case["donor"]
    nodes = len(vertices) + len(faces)
    if amount == 1:
        label = result["distances"]
        if len(label) != nodes or any(type(x) is not int or not -1 <= x < nodes for x in label):
            raise ValueError("bad distance label")
        if label[source] != 0 or any(
            0 <= label[a] and (label[b] < 0 or label[b] > label[a] + 1)
            for a, b, _ in directed
        ):
            raise ValueError("invalid unit lower bound")
        expected = -1 if status == "infeasible" else len(changed)
        if label[sink] != expected:
            raise ValueError("missing unit lower bound")
    elif status == "infeasible":
        reachable = set(result["reachable"])
        if source not in reachable or sink in reachable or not reachable <= set(range(nodes)):
            raise ValueError("invalid cut sides")
        if sum(cap for a, b, cap in directed if a in reachable and b not in reachable) >= amount:
            raise ValueError("insufficient cut certificate")
    return expanded


def exhaustive_native(case):
    """Direct cardinality optimum from all bounded named gap vectors."""
    vertices, faces, degrees, perimeters = targets(case)
    caps = case["caps"]
    assignments = prod(cap + 1 for cap in caps)
    if assignments > ASSIGNMENT_LIMIT:
        raise ValueError("independent assignment guard")
    partitions = vertices + faces
    leg_targets = [
        target - len(walk) for target, walk in zip(degrees + perimeters, partitions)
    ]
    incident = [[] for _ in caps]
    for index, walk in enumerate(partitions):
        for slot in walk:
            incident[slot].append(index)
    best = None
    visited = 0
    for counts in product(*(range(cap + 1) for cap in caps)):
        visited += 1
        totals = [0] * len(partitions)
        for count, groups in zip(counts, incident):
            if count:
                for group in groups:
                    totals[group] += count
        if totals == leg_targets:
            cost = sum(a != b for a, b in zip(case["old"], counts))
            best = cost if best is None else min(best, cost)
    return best, visited


def exact_cover(sets, elements):
    universe = set(range(elements))
    if len(sets) > 20:
        raise ValueError("independent cover guard")
    for size in range(len(sets) + 1):
        for indices in combinations(range(len(sets)), size):
            if set().union(*(set(sets[i]) for i in indices)) == universe:
                return list(indices)
    return None


def check_case(item):
    # The implementation is imported only for the candidate's side of a replay.
    from map_revision import cover_case, decode_cover, lift_cover, solve

    case = item.get("case")
    if "cover" in item:
        spec = item["cover"]
        sets, elements = spec["sets"], spec["elements"]
        case = cover_case(sets, elements)
    t0 = process_time_ns()
    result = solve(case)
    t1 = process_time_ns()
    expanded = certify(case, result)
    objective = result.get("objective")
    visits = 0
    if item.get("native", True):
        expected, visits = exhaustive_native(case)
        if objective != expected or (result["status"] == "optimal") != (expected is not None):
            raise ValueError(f"original-space optimum mismatch: {objective} vs {expected}")
    if "cover" in item:
        cover = exact_cover(sets, elements)
        predicate = None if cover is None else 2 * elements + 1 + len(cover)
        if objective != predicate or (result["status"] == "optimal") != (cover is not None):
            raise ValueError("cover optimum mismatch")
        if cover is not None:
            decoded = decode_cover(sets, elements, result["counts"])
            if len(decoded) != len(cover) or set().union(*(set(sets[i]) for i in decoded)) != set(range(elements)):
                raise ValueError("invalid decoded cover")
            lifted = lift_cover(sets, elements, cover)
            if len(check_witness(case, lifted)[0]) != objective:
                raise ValueError("invalid lifted optimum")
    if "alternative" in item:
        changed, _ = check_witness(case, item["alternative"])
        if objective is None or len(changed) <= objective:
            raise ValueError("expected strictly worse native alternative")
    if result["status"] == "optimal":
        corrupted = list(result["counts"])
        corrupted[0] += case["caps"][0] + 1
        try:
            check_witness(case, corrupted)
        except ValueError:
            pass
        else:
            raise ValueError("invalid counts were accepted")
    return {
        "id": item["id"], "status": result["status"], "objective": objective,
        "expanded": expanded, "native_assignments": visits, "support_queries": result["support_queries"],
        "solver_cpu_ns": t1 - t0, "checker_cpu_ns": process_time_ns() - t1,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    try:
        raw = sys.stdin.buffer.read(2**21 + 1)
        if len(raw) > 2**21:
            raise ValueError("packet too large")
        for item in json.loads(raw)["cases"]:
            print(json.dumps(check_case(item), sort_keys=True))
    except (KeyError, TypeError, ValueError, IndexError) as error:
        parser.exit(2, f"{error}\n")


if __name__ == "__main__":
    main()
