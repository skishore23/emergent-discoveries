"""Exact named first-lap return for disjoint locked links."""
from collections import Counter, deque
from itertools import permutations
from time import process_time_ns

MAX_NAMES = 200
MAX_POSITIONS = 24
MAX_WIDTH = 12
CONTROL_LIMIT = 250_000


class OutsideGuard(ValueError):
    pass


class LimitReached(RuntimeError):
    pass


def parse(fixture):
    k = fixture["checkpoints"]
    positions = fixture["positions"]
    if type(k) is not int or not 3 <= k <= MAX_POSITIONS:
        raise ValueError("invalid checkpoint count")
    if not 1 <= len(positions) <= MAX_POSITIONS:
        raise ValueError("invalid position count")
    by_id = {row["id"]: row for row in positions}
    if len(by_id) != len(positions) or any(
        not isinstance(position, str) for position in by_id
    ):
        raise ValueError("invalid state position identity")
    owner = {}
    for position, row in by_id.items():
        phase, names = row["checkpoint"], row["names"]
        if type(phase) is not int or not 0 <= phase < k or len(names) > MAX_WIDTH:
            raise ValueError("invalid position")
        for name in names:
            if not isinstance(name, str) or name in owner:
                raise ValueError("invalid name")
            owner[name] = position
    if len(owner) > MAX_NAMES:
        raise ValueError("too many names")
    successors = {position: row["next"] for position, row in by_id.items()}
    if set(successors.values()) != set(by_id) or len(set(successors.values())) != len(by_id):
        raise ValueError("state transitions must be permutations")
    for position, successor in successors.items():
        source, target = by_id[position], by_id[successor]
        if (source["checkpoint"] + 1) % k != target["checkpoint"]:
            raise ValueError("state transition skips a checkpoint")
        if len(source["names"]) != len(target["names"]):
            raise ValueError("unequal size along state circuit")
    locks = {}
    targets = set()
    for source, target in fixture["locks"]:
        if source not in owner or target not in owner:
            raise ValueError("unknown locked name")
        if successors[owner[source]] != owner[target] or source in locks or target in targets:
            raise ValueError("locks are not a partial successor bijection")
        locks[source] = target
        targets.add(target)
    return k, by_id, owner, successors, locks


def circuits(successors):
    seen = set()
    for start in sorted(successors):
        if start in seen:
            continue
        ring = []
        position = start
        while position not in seen:
            seen.add(position)
            ring.append(position)
            position = successors[position]
        yield ring


def bipartite_colors(edges, n, width):
    """Pad each shore to the same size and peel regular matchings."""
    shore_size = (n + 1) // 2
    graph = [[deque() for _ in range(shore_size)] for _ in range(shore_size)]
    left_degree = [0] * shore_size
    right_degree = [0] * shore_size
    # An odd circuit has a missing edge. Rotate so the missing edge is last.
    offset = 0 if n % 2 == 0 else (next(i for i, group in enumerate(edges) if not group) + 1) % n
    for j in range(n):
        first, second = j, (j + 1) % n
        if first % 2:
            first, second = second, first
        left, right = first // 2, second // 2
        group = edges[(offset + j) % n]
        if not group:
            continue
        graph[left][right].extend(group)
        left_degree[left] += len(group)
        right_degree[right] += len(group)
    right = 0
    for left, degree in enumerate(left_degree):
        for _ in range(width - degree):
            while right_degree[right] == width:
                right += 1
            graph[left][right].append(None)
            right_degree[right] += 1

    def augment(left, seen, match):
        for right, entries in enumerate(graph[left]):
            if not entries or right in seen:
                continue
            seen.add(right)
            if match[right] is None or augment(match[right], seen, match):
                match[right] = left
                return True
        return False

    for _ in range(width):
        match = [None] * shore_size
        for left in range(shore_size):
            if not augment(left, set(), match):
                raise AssertionError("regular bipartite matching missing")
        color = []
        for right, left in enumerate(match):
            edge = graph[left][right].popleft()
            if edge is not None:
                color.append(edge)
        yield color


def lock_colors(edges, width):
    n = len(edges)
    while width and n % 2 and all(edges):
        skip = next(i for i in range(n) if len(edges[i - 1]) + len(edges[i]) < width)
        yield [edges[(skip + step) % n].pop() for step in range(1, n, 2)]
        width -= 1
    yield from bipartite_colors(edges, n, width)


def solve(fixture):
    started = process_time_ns()
    k, positions, owner, successors, locks = parse(fixture)
    if set(locks).intersection(locks.values()):
        raise OutsideGuard("a name has both an incoming and an outgoing lock")
    outgoing = {position: [] for position in positions}
    for source, target in sorted(locks.items()):
        outgoing[owner[source]].append((source, target))
    rings = list(circuits(successors))
    built = process_time_ns()
    assignments = {}
    summaries = []
    blocks = []
    for ring in rings:
        n, width = len(ring), len(positions[ring[0]]["names"])
        edges = [outgoing[position] for position in ring]
        total = sum(map(len, edges))
        excess = max(0, total - width * (n // 2)) if n % 2 else 0
        summaries.append({"positions": ring, "periods": n // k,
                          "short": width - 2 * excess, "double": excess})
        occupied = set()
        for _ in range(excess):
            block = [None] * (2 * n)
            for step in range(0, 2 * n, 2):
                source, target = edges[step % n].pop()
                block[step] = source
                block[step + 1] = target
            occupied.update(block)
            blocks.append(block)
        locked_names = {name for group in edges for edge in group for name in edge}
        free = {
            position: deque(name for name in sorted(positions[position]["names"])
                            if name not in occupied and name not in locked_names)
            for position in ring
        }
        for color in lock_colors(edges, width - 2 * excess):
            marked = {owner[name]: name for edge in color for name in edge}
            block = [marked[position] if position in marked else free[position].popleft()
                     for position in ring]
            blocks.append(block)
        if any(free.values()):
            raise AssertionError("unused original names")

    planned = process_time_ns()
    for block in blocks:
        assignments.update(zip(block, block[1:] + block[:1]))
    finished = process_time_ns()
    return {"score": sum(row["periods"] * row["short"] for row in summaries),
            "successors": assignments, "circuits": summaries,
            "cpu_ns": {"build": built - started, "construct": planned - built,
                       "replay_encoding": finished - planned}}


def check(fixture, witness, require_profile=True):
    """Recompute the native deadlines and orbit shape from original names."""
    k, positions, owner, next_position, locks = parse(fixture)
    mapping = witness["successors"]
    if set(mapping) != set(owner) or set(mapping.values()) != set(owner):
        raise ValueError("successor relation fails name bijectivity")
    if any(owner[mapping[name]] != next_position[position] for name, position in owner.items()):
        raise ValueError("wrong destination position")
    if any(mapping[source] != target for source, target in locks.items()):
        raise ValueError("lock violated")
    score = 0
    report = []
    seen_positions = set()
    for start, row in positions.items():
        if row["checkpoint"] != 0 or start in seen_positions:
            continue
        position = next_position[start]
        members = {start}
        while position != start:
            members.add(position)
            position = next_position[position]
        seen_positions.update(members)
        deadline = len(members) // k
        anchored = {name for name, vertex in owner.items() if vertex in members
                    and positions[vertex]["checkpoint"] == 0}
        census = Counter()
        while anchored:
            root = min(anchored)
            current = root
            length = 0
            while True:
                if current in anchored:
                    anchored.remove(current)
                current = mapping[current]
                length += 1
                if current == root:
                    break
            if length % (deadline * k):
                raise ValueError("incompatible orbit length")
            census[length // (deadline * k)] += 1
        score += deadline * census[1]
        if require_profile:
            if set(locks).intersection(locks.values()):
                raise OutsideGuard("checker requires name-disjoint locks")
            width = len(row["names"])
            count = sum(owner[source] in members for source in locks)
            n = len(members)
            bound = min(width, n * width - 2 * count) if n % 2 else width
            canonical = Counter({1: bound, 2: (width - bound) // 2})
            if +census != +canonical:
                raise ValueError("named orbit histogram fails the claimed optimal profile")
        report.append({"deadline_periods": deadline, "orbit_counts": dict(+census)})
    if score != witness["score"]:
        raise ValueError("reported native score differs")
    if require_profile:
        claimed = witness["circuits"]
        actual = {frozenset(ring): len(ring) // k for ring in circuits(next_position)}
        supplied = {frozenset(row["positions"]): row["periods"] for row in claimed}
        if actual != supplied or len(claimed) != len(actual):
            raise ValueError("wrong reported circuits or deadlines")
        for row in claimed:
            members = set(row["positions"])
            width = len(positions[row["positions"][0]]["names"])
            count = sum(owner[source] in members for source in locks)
            lap = len(members)
            expected = max(0, count - width * (lap // 2)) if lap % 2 else 0
            if (row["short"], row["double"]) != (width - 2 * expected, expected):
                raise ValueError("wrong reported counts")
    return {"score": score, "circuits": report, "named_links": len(owner)}


def named_control(fixture, limit=CONTROL_LIMIT):
    k, positions, owner, successors, locks = parse(fixture)
    spend = 0
    full_map = {}
    score = 0
    reachable = []
    for ring in circuits(successors):
        width = len(positions[ring[0]]["names"])
        if width > 5:
            raise LimitReached("native permutation width cap")
        names = [tuple(positions[position]["names"]) for position in ring]
        states = {tuple(range(width)): ()}
        for index, sources in enumerate(names):
            destinations = names[(index + 1) % len(names)]
            options = []
            for permutation in permutations(range(width)):
                spend += 1
                if spend > limit:
                    raise LimitReached("native permutation operation cap")
                if all(locks.get(source, destinations[permutation[i]]) ==
                       destinations[permutation[i]] for i, source in enumerate(sources)):
                    options.append(permutation)
            next_states = {}
            for current, history in states.items():
                for option in options:
                    spend += 1
                    if spend > limit:
                        raise LimitReached("native composition operation cap")
                    composed = tuple(option[j] for j in current)
                    if composed not in next_states:
                        next_states[composed] = history + (option,)
            states = next_states
        optimum = max(states, key=lambda p: sum(i == j for i, j in enumerate(p)))
        score += len(ring) // k * sum(i == j for i, j in enumerate(optimum))
        reachable.append(len(states))
        for i, option in enumerate(states[optimum]):
            destinations = names[(i + 1) % len(names)]
            full_map.update((source, destinations[option[j]]) for j, source in enumerate(names[i]))
    return {"score": score, "successors": full_map, "operations": spend,
            "reachable_returns": reachable}


def fragment_control(fixture, limit=CONTROL_LIMIT):
    k, positions, owner, successors, locks = parse(fixture)
    spend = 0

    def charge():
        nonlocal spend
        spend += 1
        if spend > limit:
            raise LimitReached("fragment enumeration and packing operation cap")

    full_map = dict(locks)
    score = 0
    cover_counts = []
    for ring in circuits(successors):
        indices = {position: i for i, position in enumerate(ring)}
        ring_names = [name for position in ring for name in positions[position]["names"]]
        unvisited = set(ring_names)
        paths = []
        closed_short = 0
        for root in sorted(set(ring_names) - set(locks.values())):
            path = []
            cursor = root
            while cursor is not None:
                unvisited.remove(cursor)
                path.append(cursor)
                cursor = locks.get(cursor)
            paths.append(path)
        while unvisited:
            root = min(unvisited)
            cursor = root
            length = 0
            while cursor in unvisited:
                unvisited.remove(cursor)
                length += 1
                cursor = locks[cursor]
            closed_short += length == len(ring)
        candidates = [[] for _ in ring]
        path_masks = []
        for j, path in enumerate(paths):
            distinct = {indices[owner[name]] for name in path}
            mask = sum(1 << i for i in distinct)
            path_masks.append(mask)
            if len(distinct) == len(path):
                for i in sorted(distinct):
                    candidates[i].append(j)

        covers = []
        target = (1 << len(ring)) - 1

        def enumerate_covers(used_positions, fragments):
            charge()
            if used_positions == target:
                covers.append(fragments)
                return
            missing = target ^ used_positions
            pos = (missing & -missing).bit_length() - 1
            for fragment in candidates[pos]:
                charge()
                mask = path_masks[fragment]
                if not mask & used_positions:
                    enumerate_covers(used_positions | mask, fragments | (1 << fragment))

        enumerate_covers(0, 0)
        cover_counts.append(len(covers))
        # Layer-by-layer exact set packing, deduplicating used fragment masks.
        best = {0: ()}
        for i, cover in enumerate(covers):
            additions = {}
            for used, selected in best.items():
                charge()
                if not used & cover:
                    union = used | cover
                    previous = additions.get(union, best.get(union, ()))
                    if len(selected) + 1 > len(previous):
                        additions[union] = selected + (i,)
            best.update(additions)
        selected = max(best.values(), key=len)
        score += (closed_short + len(selected)) * (len(ring) // k)
        for i in selected:
            by_position = {
                owner[name]: name
                for j, path in enumerate(paths) if covers[i] & (1 << j)
                for name in path
            }
            for position in ring:
                full_map[by_position[position]] = by_position[successors[position]]
        occupied_targets = set(full_map.values())
        for position in ring:
            sources = (name for name in positions[position]["names"] if name not in full_map)
            targets = (name for name in positions[successors[position]]["names"]
                       if name not in occupied_targets)
            full_map.update(zip(sources, targets, strict=True))
    return {"score": score, "successors": full_map, "operations": spend, "covers": cover_counts}
