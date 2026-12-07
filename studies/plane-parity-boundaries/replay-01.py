"""Exact bounded replay of the admitted plane parity-dispatch theorem."""

import itertools
import json
import random
import resource
import sys
from dataclasses import dataclass


@dataclass(frozen=True)
class Instance:
    name: str
    rotation: tuple
    widths: tuple

    @property
    def tails(self):
        return tuple(
            vertex for dart, vertex in sorted(
                (dart, vertex) for vertex, darts in enumerate(self.rotation)
                for dart in darts
            )
        )


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def memory_checkpoint():
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak *= 1024
    require(peak < 128 * 1024**2, "peak RSS reached the stop threshold")
    return peak


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def components(tails, edge_ids, vertex_count):
    neighbors = [[] for _ in range(vertex_count)]
    for edge in edge_ids:
        u, v = tails[2 * edge:2 * edge + 2]
        neighbors[u].append(v)
        neighbors[v].append(u)
    labels = [-1] * vertex_count
    count = 0
    for root in range(vertex_count):
        if labels[root] >= 0:
            continue
        vertices = [root]
        labels[root] = count
        for u in vertices:
            for v in neighbors[u]:
                if labels[v] < 0:
                    labels[v] = count
                    vertices.append(v)
        count += 1
    return labels, count


def plane_faces(instance):
    n, q = len(instance.rotation), len(instance.widths)
    require(1 <= n <= 8 and q % 2 == 0 and q <= 20, "fixture size")
    require(all(0 < width <= 9 and width % 2 for width in instance.widths),
            "width domain")
    darts = [dart for order in instance.rotation for dart in order]
    require(sorted(darts) == list(range(q)), "rotation dart domain")
    require(components(instance.tails, range(q // 2), n)[1] == 1,
            "disconnected rotation")
    if q == 0:
        return [], 1
    successor = {
        dart: order[(i + 1) % len(order)]
        for order in instance.rotation for i, dart in enumerate(order)
    }
    face = [-1] * q
    nfaces = 0
    for start in range(q):
        if face[start] != -1:
            continue
        dart = start
        while face[dart] == -1:
            face[dart] = nfaces
            dart = successor[dart ^ 1]
        require(dart == start, "face orbit failed to close")
        nfaces += 1
    if n - q // 2 + nfaces != 2:
        raise ValueError("nonspherical rotation")
    require(nfaces <= 12, "dual vertex bound")
    return face, nfaces


def cut_darts(tails, shore):
    return tuple(dart for dart, u in enumerate(tails)
                 if shore >> u & 1 and not shore >> tails[dart ^ 1] & 1)


def native_tables(instance, tails, cuts):
    """Control directly enumerates all assignments to the original arc bits."""
    incident = [0] * len(instance.rotation)
    for dart, u in enumerate(tails):
        incident[u] ^= 1 << dart
        incident[tails[dart ^ 1]] ^= 1 << dart
    tables = [
        (sum(1 << dart for dart in cut),
         sum(1 << (dart ^ 1) for dart in cut),
         sum(instance.widths[dart] - 1 for dart in cut))
        for cut in cuts
    ]
    minima = [float("inf")] * len(cuts)
    winners = [None] * len(cuts)
    admissible = 0
    for disclosure in range(1 << len(tails)):
        if disclosure % 4096 == 0:
            memory_checkpoint()
        if any((disclosure & mask).bit_count() % 2 for mask in incident):
            continue
        admissible += 1
        for shore, (outgoing, incoming, constant) in enumerate(tables):
            value = constant + (outgoing & disclosure).bit_count()
            value -= (incoming & disclosure).bit_count()
            if value < minima[shore]:
                minima[shore] = value
                winners[shore] = disclosure
    return minima, winners, admissible


def original_margin(instance, tails, shore, disclosure):
    balance = [0] * len(instance.rotation)
    margin = 0
    for dart, (u, cap) in enumerate(zip(tails, instance.widths)):
        v = tails[dart ^ 1]
        bit = disclosure >> dart & 1
        balance[u] += bit
        balance[v] -= bit
        if shore >> u & 1 and not shore >> v & 1:
            margin += cap - ((cap - bit) % 2)
        if shore >> v & 1 and not shore >> u & 1:
            margin -= bit
    require(all(value % 2 == 0 for value in balance),
            "lifted disclosure violates original parity")
    return margin


def quotient_control(tails, cut, n):
    crossing = {dart // 2 for dart in cut}
    labels, count = components(
        tails, (edge for edge in range(len(tails) // 2) if edge not in crossing),
        n,
    )
    columns = [(1 << labels[tails[dart]]) ^ (1 << labels[tails[dart ^ 1]])
               for dart in cut]
    defect = 0
    for column in columns:
        defect ^= column
    correction = len(columns)
    for subset in range(1 << len(columns)):
        if subset.bit_count() >= correction:
            continue
        parity = 0
        for i in bits(subset):
            parity ^= columns[i]
        if parity == defect:
            correction = subset.bit_count()
    return correction, count == 2


def dual_correction(cut, face, nfaces):
    equations = [(face[dart], face[dart ^ 1]) for dart in cut]
    marks = range(1 << (nfaces - 1))
    correction, colors = min(
        (sum(not ((mark >> left ^ mark >> right) & 1)
             for left, right in equations), mark)
        for mark in marks
    )
    return correction, colors


def lift(tails, cut, face, colors):
    crossing = {dart // 2: dart for dart in cut}
    disclosure = 0
    for edge in range(len(tails) // 2):
        dart = 2 * edge
        if (colors >> face[dart] ^ colors >> face[dart ^ 1]) & 1:
            if edge in crossing:
                dart = crossing[edge] ^ 1
            disclosure |= 1 << dart
    return disclosure


def dual_circuits(face, nfaces):
    outgoing = [[] for _ in range(nfaces)]
    for dart, source in enumerate(face):
        outgoing[source].append(dart)

    def extend(start, vertex, visited, edges, path):
        for dart in outgoing[vertex]:
            target = face[dart ^ 1]
            edge = 1 << (dart // 2)
            if edges & edge:
                continue
            if target == start:
                yield path + (dart,)
            elif target > start and not visited >> target & 1:
                yield from extend(start, target, visited | (1 << target),
                                  edges | edge, path + (dart,))

    for start in range(nfaces):
        yield from extend(start, start, 1 << start, 0, ())


def instance_result(instance):
    face, nfaces = plane_faces(instance)
    tails = instance.tails
    n = len(instance.rotation)
    cuts = [cut_darts(tails, shore) for shore in range(1 << n)]
    shores_by_cut = {frozenset(cut): shore for shore, cut in enumerate(cuts)}
    native, native_winners, disclosures = native_tables(instance, tails, cuts)
    result = {
        "name": instance.name,
        "rotation": instance.rotation,
        "named_arcs": [{"arc": f"a{dart}", "tail": u, "head": tails[dart ^ 1],
                        "lower": 0, "upper": instance.widths[dart]}
                       for dart, u in enumerate(tails)],
        "dual_faces_of_darts": face,
        "admissible_disclosures": disclosures,
        "shores": [],
        "circuits": [],
    }
    bond_minimum = 0
    for shore, cut in enumerate(cuts):
        imbalance = [0] * nfaces
        for dart in cut:
            imbalance[face[dart]] += 1
            imbalance[face[dart ^ 1]] -= 1
        require(not any(imbalance), "a shore was not a directed dual boundary")
        signed = sum(instance.widths[dart] - 2 for dart in cut)
        correction, colors = dual_correction(cut, face, nfaces)
        quotient, is_bond = quotient_control(tails, cut, n)
        disclosure = lift(tails, cut, face, colors)
        require(correction == quotient, f"quotient mismatch at shore {shore}")
        require(signed + correction == native[shore],
                f"original enumeration mismatch at shore {shore}")
        require(original_margin(instance, tails, shore, disclosure) == native[shore],
                f"dual lift mismatch at shore {shore}")
        if is_bond:
            require(quotient == len(cut) % 2, "bond correction mismatch")
            bond_minimum = min(bond_minimum, signed + len(cut) % 2)
        result["shores"].append({
            "shore_mask": shore, "crossing_outgoing_darts": cut,
            "signed": signed, "correction": correction, "native": native[shore],
            "lifted_disclosure_mask": disclosure,
            "control_disclosure_mask": native_winners[shore], "bond": is_bond,
        })
    for circuit in dual_circuits(face, nfaces):
        shore = shores_by_cut.get(frozenset(circuit))
        require(shore is not None, f"circuit has no original shore: {circuit}")
        row = result["shores"][shore]
        expected = sum(instance.widths[dart] - 2 for dart in circuit) + len(circuit) % 2
        require(row["native"] == expected, "simple circuit margin mismatch")
        result["circuits"].append({
            "darts": circuit, "shore_mask": shore, "margin": expected,
            "lifted_disclosure_mask": row["lifted_disclosure_mask"],
        })
    result["signed_minimum"] = min(row["signed"] for row in result["shores"])
    result["native_minimum"] = min(native)
    result["bond_minimum"] = bond_minimum
    result["circuit_minimum_including_empty"] = min(
        [0] + [row["margin"] for row in result["circuits"]]
    )
    require((min(native) < 0) == (bond_minimum < 0) ==
            (result["circuit_minimum_including_empty"] < 0),
            "universal decisions disagree")
    return result


def symmetric(widths):
    return tuple(width for width in widths for _ in range(2))


def fixtures():
    tree = ((0,), (1, 2), (3,))
    triangle = ((0, 5), (1, 2), (3, 4))
    theta = ((0, 4, 8), (11, 7, 3), (1, 2), (5, 6), (9, 10))
    review = ((0, 11, 9), (1, 2), (3, 4, 6), (5, 8, 10, 7))
    bundles = (tuple(range(0, 20, 2)), (5, 3, 1), (11, 9, 7), (19, 17, 15, 13))
    yield Instance("isolated", ((),), ())
    yield Instance("tree", tree, symmetric([1, 1]))
    yield Instance("triangle", triangle, symmetric([1, 1, 1]))
    yield Instance("asymmetric", triangle, (1, 3, 3, 1, 1, 5))
    yield Instance("primal-loop-and-bridge", ((0, 1, 2), (3,)), (1, 5, 1, 3))
    yield Instance("two-parallel", ((0, 2), (3, 1)), (1, 3, 3, 1))
    yield Instance("theta", theta, symmetric([1] * 6))
    yield Instance("review-mixed-circuits", review, symmetric([1] * 6))
    yield Instance("safe-bundles", bundles, symmetric([1, 1, 3, 1, 1, 3, 3, 3, 3, 3]))
    yield Instance("unsafe-bundles", bundles, symmetric([1, 3, 3, 3, 3, 3, 1, 1, 1, 3]))
    yield Instance("positive-genus-dipole", ((0, 2, 4, 6), (1, 3, 5, 7)),
                   symmetric([1] * 4))
    generator = random.Random(1801)
    templates = (tree, triangle, theta, review)
    for i, template in enumerate(itertools.islice(itertools.cycle(templates), 24)):
        widths = tuple(generator.choice((1, 1, 3, 5))
                       for order in template for _ in order)
        yield Instance(f"seed-1801-{i:02}", template, widths)


def decomposition_check(result, shore, pieces):
    by_darts = {frozenset(row["darts"]): row for row in result["circuits"]}
    selected = [by_darts[frozenset(piece)] for piece in pieces]
    joined = [dart for piece in pieces for dart in piece]
    row = result["shores"][shore]
    require(sorted(joined) == sorted(row["crossing_outgoing_darts"]),
            "listed circuits do not exactly partition the boundary")
    total = sum(circuit["margin"] for circuit in selected)
    require((row["native"], total) == (-4, -6), "strict decomposition gate")
    return {"instance": result["name"], "shore_mask": shore,
            "parts": selected, "parts_sum": total, "joint": row}


def named_dispatch(result):
    arcs = result["named_arcs"]
    amounts = [0] * len(arcs)
    amounts[0] = amounts[2] = 1
    amounts[5] = 2
    balance = [0] * len(result["rotation"])
    for amount, arc in zip(amounts, arcs):
        require(0 <= amount <= arc["upper"], "dispatch bound")
        balance[arc["tail"]] += amount
        balance[arc["head"]] -= amount
    require(not any(balance), "dispatch conservation")
    disclosure = {arc["arc"]: amount % 2 for arc, amount in zip(arcs, amounts)}
    require(sum(disclosure.values()) == 2 and amounts != list(disclosure.values()),
            "dispatch was meant to require a lift from the given bit amounts")
    return {"instance": result["name"], "bits": disclosure,
            "amounts": {arc["arc"]: amount for arc, amount in zip(arcs, amounts)}}


def main():
    require(resource.getrlimit(resource.RLIMIT_CPU)[1] <= 60, "missing hard CPU limit")
    checked = {}
    for index, instance in enumerate(fixtures()):
        require(index < 40, "fixture count bound")
        memory_checkpoint()
        try:
            result = instance_result(instance)
        except ValueError as error:
            print(json.dumps({"excluded": instance.name, "reason": str(error),
                              "rotation": instance.rotation, "widths": instance.widths}),
                  flush=True)
            require(instance.name == "positive-genus-dipole" and
                    str(error) == "nonspherical rotation", "unexpected exclusion")
            continue
        print(json.dumps(result), flush=True)
        require(instance.name != "positive-genus-dipole", "missed exclusion")
        checked[instance.name] = result
    pairs = [("tree", "triangle"), ("safe-bundles", "unsafe-bundles")]
    for a, b in pairs:
        require((checked[a]["signed_minimum"], checked[b]["signed_minimum"],
                 checked[a]["native_minimum"], checked[b]["native_minimum"]) ==
                (-2, -2, 0, -2), "matched-pair gate")
    require(checked["asymmetric"]["native_minimum"] < 0, "asymmetric gate")
    dual_parts = []
    theta = checked["theta"]
    digons = [row["darts"] for row in theta["circuits"]
              if set(row["darts"]) <= set(theta["shores"][3]["crossing_outgoing_darts"])
              and len(row["darts"]) == 2]
    dual_parts.append(decomposition_check(theta, 3, digons))
    dual_parts.append(decomposition_check(checked["review-mixed-circuits"], 5,
                                          [(0, 3), (4, 6, 11, 9)]))
    print(json.dumps({"summary": "pass", "instances": len(checked),
                      "shores": sum(len(x["shores"]) for x in checked.values()),
                      "circuits": sum(len(x["circuits"]) for x in checked.values()),
                      "disclosures": sum(x["admissible_disclosures"] for x in checked.values()),
                      "strict_decompositions": dual_parts,
                      "feasible_dispatch": named_dispatch(checked["safe-bundles"]),
                      "peak_rss_bytes": memory_checkpoint()}), flush=True)


if __name__ == "__main__":
    main()
