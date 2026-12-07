"""Input and guarded expansion. Native records have a forward literal or are fixed."""
from dataclasses import dataclass
from itertools import accumulate

MAX_VERTICES = 2000
MAX_RECORDS = 6000
MAX_CONTROLS = 256
MAX_WIDTH = 16


@dataclass(frozen=True)
class Record:
    name: str
    tail: str
    head: str
    literal: tuple[str, int] | None = None


@dataclass(frozen=True)
class Instance:
    junctions: tuple
    stages: tuple
    baseline: dict
    budget: int
    vertices: tuple
    records: tuple
    expanded: dict
    occurrences: dict
    width: int


def require(condition, description):
    if not condition:
        raise ValueError(description)


def expand(raw):
    require(isinstance(raw, dict) and set(raw) == {"junctions", "stages", "baseline", "budget"},
            "expected junctions, stages, baseline and budget")
    junctions, stages, baseline, budget = (raw[k] for k in ("junctions", "stages", "baseline", "budget"))
    def valid_name(value):
        return isinstance(value, str) and 0 < len(value) <= 128 and "/" not in value

    require(isinstance(junctions, list) and len(junctions) >= 2
            and all(valid_name(j) for j in junctions), "invalid junctions")
    require(len(set(junctions)) == len(junctions), "repeated junction")
    require(isinstance(stages, list) and len(stages) == len(junctions) - 1, "invalid stage count")
    require(isinstance(baseline, dict) and len(baseline) <= MAX_CONTROLS
            and all(valid_name(k) and type(v) is int and v in (0, 1) for k, v in baseline.items()),
            "invalid baseline")
    require(type(budget) is int and 0 <= budget <= len(baseline), "invalid budget")
    vertices = list(junctions)
    records = []
    expanded = {}
    occurrences = {g: [] for g in baseline}
    parsed = []
    for index, stage in enumerate(stages):
        require(isinstance(stage, list) and bool(stage), "empty or invalid stage")
        parsed_stage = []
        for route in stage:
            require(isinstance(route, dict) and set(route) == {"name", "links"}, "invalid route")
            name, links = route["name"], route["links"]
            require(valid_name(name) and name not in expanded, "invalid or repeated route name")
            require(isinstance(links, list) and bool(links), "empty or invalid route links")
            route_records = []
            literals = []
            tail = junctions[index]
            for position, link in enumerate(links):
                prefix = f"{name}/{position}"
                head = junctions[index + 1] if position == len(links) - 1 else f"{prefix}/next"
                if head != junctions[index + 1]:
                    vertices.append(head)
                if link is None:
                    route_records.append(Record(f"{prefix}/fixed", tail, head))
                else:
                    require(isinstance(link, list) and len(link) == 2, "invalid literal")
                    control, polarity = link
                    require(valid_name(control) and control in baseline
                            and type(polarity) is int and polarity in (0, 1), "invalid literal")
                    pair = (control, polarity)
                    require(len(occurrences[control]) < 2, "control occurs more than twice")
                    occurrences[control].append((index, polarity))
                    literals.append(pair)
                    a, b = f"{prefix}/a", f"{prefix}/b"
                    vertices.extend((a, b))
                    route_records.extend((Record(f"{prefix}/in", tail, a),
                                          Record(f"{prefix}/compare", a, b, pair),
                                          Record(f"{prefix}/out", b, head)))
                tail = head
                require(len(vertices) <= MAX_VERTICES and len(records) + len(route_records) < MAX_RECORDS,
                        "native size cap")
            records.extend(route_records)
            expanded[name] = tuple(record.name for record in route_records)
            parsed_stage.append((name, tuple(literals)))
        parsed.append(tuple(parsed_stage))
    records.append(Record("system/return", junctions[-1], junctions[0]))
    require(all(occ and (len(occ) == 1 or occ[0][1] != occ[1][1])
                for occ in occurrences.values()), "unused control or repeated polarity")
    changes = [0] * len(stages)
    for occ in occurrences.values():
        if len(occ) == 2:
            changes[occ[0][0]] += 1
            changes[occ[1][0]] -= 1
    width = max(accumulate(changes), default=0)
    return Instance(tuple(junctions), tuple(parsed), dict(baseline), budget, tuple(vertices),
                    tuple(records), expanded, occurrences, width)
