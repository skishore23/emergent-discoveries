"""Independently reconstruct frozen supports, feasible original actions and LP vertices."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from math import lcm
from pathlib import Path
import sys

CORE = ("L0", "L1", "p0", "h0", "p1", "h1", "p2", "R0", "R1")
REQUIRED = (("s", "b"), ("s", "t"), ("a", "t"))
BASE = (
    ("s", "L0"), ("s", "L1"), ("a", "h0"), ("a", "h1"),
    ("h0", "b"), ("h1", "b"), ("R0", "t"), ("R1", "t"),
    ("p0", "h0"), ("h0", "p1"), ("p1", "h1"), ("h1", "p2"),
    ("L0", "p0"), ("L0", "p1"), ("L1", "p1"), ("L1", "p2"),
    ("p0", "R0"), ("p1", "R0"), ("p1", "R1"), ("p2", "R1"),
)
SWITCHES = (
    ("L0", "p2"), ("L1", "p0"), ("p0", "R1"),
    ("p2", "R0"), ("p0", "h1"), ("h0", "p2"),
)
ALL = (1 << len(CORE)) - 1


def coordinates(mask):
    return tuple(i for i in range(len(CORE)) if (mask >> i) & 1)


def cut_predicate(attachment):
    arcs = BASE + tuple(SWITCHES[i] for i in range(6) if (attachment >> i) & 1)
    nodes = set(CORE) | {"s", "a", "b", "t"}
    outgoing = {node: {v for u, v in arcs if u == node} for node in nodes}

    def feasible(deletions):
        blocked = {CORE[i] for i in coordinates(deletions)}
        for source, target in REQUIRED:
            frontier = {source}
            seen = set()
            while frontier:
                if target in frontier:
                    return False
                seen.update(frontier)
                frontier = set().union(*(outgoing[u] for u in frontier)) - blocked - seen
        return True

    return feasible


def independent_supports(attachment):
    feasible = cut_predicate(attachment)
    covers = tuple(m for m in range(ALL + 1) if feasible(m))
    invalid_retained = set(range(ALL + 1)) - {ALL ^ m for m in covers}
    supports = tuple(sorted(
        coordinates(m) for m in invalid_retained
        if all(m ^ (1 << i) not in invalid_retained for i in coordinates(m))
    ))
    assert all(len(row) == 3 for row in supports), (attachment, supports)
    by_support = tuple(
        m for m in range(ALL + 1)
        if all(any(m & (1 << i) for i in row) for row in supports)
    )
    assert covers == by_support
    return supports, covers


@lru_cache(maxsize=None)
def exact_vertices(rows):
    """Use the number of vertices of the common face to recognize old edges."""
    vertices = sorted(product((Fraction(0), Fraction(1)), repeat=len(CORE)))
    active = [((i,), z) for i in range(len(CORE)) for z in (0, 1)]
    for row in rows:
        # Each active hyperplane stores the bitset of old vertices lying on it.
        vertex_faces = [[] for _ in vertices]
        for previous_row, bound in active:
            incident = [i for i, x in enumerate(vertices)
                        if sum(x[k] for k in previous_row) == bound]
            face = sum(1 << i for i in incident)
            for i in incident:
                vertex_faces[i].append(face)
        slack = [sum(x[k] for k in row) - 1 for x in vertices]
        outside = [i for i, s in enumerate(slack) if s < 0]
        inside = [i for i, s in enumerate(slack) if s > 0]
        clipped = {x for x, s in zip(vertices, slack) if s >= 0}
        vertex_faces = [set(faces) for faces in vertex_faces]
        for i in outside:
            for j in inside:
                ends = (1 << i) | (1 << j)
                meeting = vertex_faces[i] & vertex_faces[j]
                if not meeting:
                    continue
                face = (1 << len(vertices)) - 1
                for incident in meeting:
                    face &= incident
                if face != ends:
                    continue
                t = -slack[i] / (slack[j] - slack[i])
                clipped.add(tuple((1 - t) * a + t * b
                                  for a, b in zip(vertices[i], vertices[j])))
        active.append((row, 1))
        vertices = sorted(clipped)
    return tuple(vertices)


def build_inventory(output):
    with output.open("w") as stream:
        for attachment in range(64):
            rows, covers = independent_supports(attachment)
            vertices = exact_vertices(rows)
            stream.write(json.dumps({
                "attachment": attachment,
                "rows": rows,
                "valid_deletion_masks": covers,
                "vertices": [[str(x) for x in point] for point in vertices],
            }, separators=(",", ":")) + "\n")
            stream.flush()
            print(f"attachment {attachment}: {len(rows)} rows, {len(covers)} covers, "
                  f"{len(vertices)} vertices", flush=True)


def verify_certificates(inventory, evidence):
    certified = checked = tight_count = 0
    first_tight = None
    packing_by_denominator = defaultdict(Counter)
    for line in inventory.open():
        host = json.loads(line)
        attachment = host["attachment"]
        label = f"{attachment:02d}"
        status_file = evidence / f"{label}-status.json"
        if not status_file.exists():
            break
        status = json.loads(status_file.read_text())
        source = json.loads((evidence / f"{label}-source.json").read_text())
        assert source["mask"] == status["mask"] == attachment
        assert source["rows"] == host["rows"], attachment
        assert source["cover_masks"] == host["valid_deletion_masks"], attachment
        covers = set(host["valid_deletion_masks"])
        minimal = sorted(m for m in covers
                         if all(m ^ (1 << i) not in covers for i in coordinates(m)))
        assert sorted(source["minimal_cover_masks"]) == minimal
        order = source["minimal_cover_masks"]
        assert source["deletions_checked"] == status["deletions_checked"] == 512
        vertices = [tuple(map(Fraction, v)) for v in host["vertices"]]
        assert source["vertex_count"] == status["vertices"] == len(vertices)
        entries = [json.loads(line) for line in (evidence / f"{label}-vertices.jsonl").open()]
        assert status["vertices_checked"] == len(entries)
        for expected, entry in zip(vertices, entries):
            common_denominator = entry["vertex"][-1]
            assert common_denominator > 0
            x = tuple(Fraction(i, common_denominator) for i in entry["vertex"][:-1])
            assert x == expected, (attachment, x, expected)
            prices = tuple(Fraction(*q) for q in entry["weights"])
            assert len(prices) == len(CORE) and all(p >= 0 for p in prices)
            lower = min(sum(prices[i] for i in coordinates(m)) for m in covers)
            assert lower >= 1
            loads = [Fraction(0)] * len(CORE)
            total = Fraction(0)
            used = set()
            for pos, rational in entry["packing"]:
                assert 0 <= pos < len(order) and pos not in used
                used.add(pos)
                mass = Fraction(*rational)
                assert mass > 0
                total += mass
                for i in coordinates(order[pos]):
                    loads[i] += mass
            assert all(load <= cap for load, cap in zip(loads, x))
            fractional = sum(p * v for p, v in zip(prices, x))
            assert total == Fraction(*entry["value"]) == fractional
            checked += 1
            packing_by_denominator[lcm(*(f.denominator for f in x))][str(total)] += 1
            assert total >= Fraction(3, 4), (attachment, entry)
            assert entry["classification"] == "dominated"
            if total == Fraction(3, 4):
                assert lower == 1
                tight_count += 1
                if first_tight is None:
                    first_tight = {
                        "attachment": attachment,
                        "integer_optimum": str(lower),
                        "fractional_optimum": str(fractional),
                        "prices": [str(i) for i in prices],
                        "fractional_cover": [str(i) for i in x],
                        "distribution": [[
                            [CORE[i] for i in coordinates(order[pos])],
                            str(Fraction(*q) / total),
                        ] for pos, q in entry["packing"]],
                    }
        assert status["status"] == "dominated" and len(entries) == len(vertices)
        certified += 1
        print(f"attachment {attachment}: verified every one of {len(vertices)} "
              "exact vertex certificates and 512 original decisions", flush=True)
    print(json.dumps({"classified_patterns": certified, "checked_vertices": checked,
                      "tight_vertices": tight_count, "first_tight": first_tight,
                      "packing_by_denominator": packing_by_denominator},
                     sort_keys=True), flush=True)


if __name__ == "__main__":
    inventory = Path(sys.argv[1])
    if len(sys.argv) == 3:
        verify_certificates(inventory, Path(sys.argv[2]))
    else:
        build_inventory(inventory)
