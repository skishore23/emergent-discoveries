"""Exact hardening of pair-linear reserve catalogues, with native certificates."""

import itertools
import json
import sys
from collections import defaultdict

MAX_RECORDS = 5000
MAX_GRAPH_ORDER = 60
MAX_BUDGET = 20
MAX_CORE_STEPS = 2_000_000
MAX_SEARCH_STEPS = 3_000_000
MAX_LIFTED_CORES = 30_000
MAX_PROOF_NODES = 30_000
MAX_JSON_BYTES = 16_000_000
AXES = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


class LimitError(ValueError):
    """The exact computation exceeded a registered limit."""


def integer(value, maximum):
    return type(value) is int and 0 <= value <= maximum


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def first(mask):
    return (mask & -mask).bit_length() - 1


class Catalogue:
    def __init__(self, records):
        require(type(records) is list, "records must be an array")
        if len(records) > MAX_RECORDS:
            raise LimitError("record limit")
        self.ids, self.points, self.indices = [], [], {}
        self.lines = [defaultdict(int) for _ in range(3)]
        pairs = [set() for _ in AXES]
        for index, record in enumerate(records):
            require(type(record) is list and len(record) == 4, "invalid record")
            name, *point = record
            require(type(name) is str and 0 < len(name) <= 128
                    and name not in self.indices, "invalid or duplicate record ID")
            require(all(integer(value, 2**31 - 1) for value in point), "invalid label")
            for pair_seen, (x, y, _) in zip(pairs, AXES):
                pair = (point[x], point[y])
                require(pair not in pair_seen, "catalogue is not pair-linear")
                pair_seen.add(pair)
            self.ids.append(name)
            self.indices[name] = index
            self.points.append(tuple(point))
            for axis, value in enumerate(point):
                self.lines[axis][value] |= 1 << index
        self.full = (1 << len(records)) - 1

    def named_mask(self, names):
        require(type(names) is list, "withdraw must be an array")
        mask = 0
        for name in names:
            require(type(name) is str and name in self.indices, "unknown record ID")
            bit = 1 << self.indices[name]
            require(not mask & bit, "duplicate record ID")
            mask |= bit
        return mask

    def names(self, mask):
        return [self.ids[i] for i in bits(mask)]

    def hits(self, query):
        return (self.lines[0].get(query[0], 0)
                | self.lines[1].get(query[1], 0)
                | self.lines[2].get(query[2], 0))

    def native_menu(self, menu, active):
        require(type(menu) is dict and set(menu) == {"queries", "witnesses"}, "invalid menu")
        queries, witnesses = menu["queries"], menu["witnesses"]
        require(type(queries) is list and len(queries) == 8
                and type(witnesses) is list and len(witnesses) == 8, "invalid menu length")
        mask = self.named_mask(witnesses)
        require(mask & active == mask, "withdrawn witness")
        for query, name in zip(queries, witnesses):
            require(type(query) is list and len(query) == 3, "invalid query")
            require(all(value is None or (integer(value, 2**31 - 1) and value in line)
                        for line, value in zip(self.lines, query)), "invalid query label")
            bit = 1 << self.indices[name]
            matches = self.hits(query)
            require(not matches & bit, "query rejects its own witness")
            mask ^= bit
            require(matches & mask == mask, "query accepts a later witness")

    def find_cores(self):
        """Join the two equal-symbol pairs through the shared row and column."""
        steps = 0
        for x, y, z in AXES:
            exact = {}
            by_row, by_symbol = defaultdict(list), defaultdict(list)
            for idx, native in enumerate(self.points):
                r, c, s = native[x], native[y], native[z]
                exact[r, c] = idx, s
                by_row[r].append((c, s, idx))
                by_symbol[s].append((r, c, idx))
            by_column_symbol = {
                (c, s): (r, idx)
                for s, entries in by_symbol.items() for r, c, idx in entries
            }
            inverse = tuple((x, y, z).index(axis) for axis in range(3))

            def lift(query):
                return tuple(query[k] for k in inverse)

            for i, entries in by_row.items():
                eligible = [entry for entry in entries if len(by_symbol[entry[1]]) > 1]
                for (c, t, d_idx), (v, s, f_idx) in itertools.permutations(eligible, 2):
                    for r, j, b_idx in by_symbol[t]:
                        steps += 1
                        if steps > MAX_CORE_STEPS:
                            raise LimitError("core enumeration limit")
                        if r == i:
                            continue
                        other = by_column_symbol.get((j, s))
                        if other is None:
                            continue
                        u, e_idx = other
                        if u == i or u == r:
                            continue
                        a, cross = exact.get((r, v)), exact.get((u, c))
                        if a is None or cross is None:
                            continue
                        a_idx, symbol_a = a
                        c_idx, symbol_c = cross
                        if len({s, t, symbol_a, symbol_c}) != 4:
                            continue
                        order = (c_idx, d_idx, e_idx, f_idx, a_idx, b_idx)
                        core = sum(1 << k for k in order)
                        queries = tuple(map(lift, (
                            (r, c, s), (u, v, t), (i, j, symbol_a), (r, v, s),
                            (r, v, t), (r, c, t), (u, c, t), (u, c, s),
                        )))
                        hit_q, hit_next = self.hits(queries[0]), self.hits(queries[1])
                        p, q = self.full ^ hit_q, hit_q & ~hit_next
                        if p and q:
                            yield core, p, q, queries, order

    def menu(self, core_info, active):
        _, p, q, queries, order = core_info
        indices = (first(p & active), first(q & active), *order)
        return {"queries": [list(query) for query in queries],
                "witnesses": [self.ids[i] for i in indices]}


def branch_moves(catalogue, menu, active, budget):
    """Every successful continuation disables the displayed obstruction."""
    witnesses = menu["witnesses"]
    query, following = menu["queries"][:2]
    hit = catalogue.hits(query)
    moves = [1 << catalogue.indices[name] for name in witnesses[2:]]
    for pool in (active & ~hit, active & hit & ~catalogue.hits(following)):
        if pool.bit_count() <= budget:
            moves.append(pool)
    return moves


class Hardening:
    def __init__(self, catalogue):
        self.catalogue = catalogue
        self.cores = []
        for core in catalogue.find_cores():
            if len(self.cores) >= MAX_LIFTED_CORES:
                raise LimitError("lifted core limit")
            self.cores.append(core)
        self.steps = 0
        self.nodes = []
        self.failures = {}

    def obstruction(self, active):
        if active.bit_count() < 8:
            return None
        for item in self.cores:
            self.steps += 1
            if self.steps > MAX_SEARCH_STEPS:
                raise LimitError("obstruction scan limit")
            core, p, q, _, _ = item
            if core & active == core and p & active and q & active:
                return self.catalogue.menu(item, active)
        return None

    def decide(self, active, budget):
        key = (active, budget)
        if key in self.failures:
            return None, self.failures[key]
        menu = self.obstruction(active)
        if menu is None:
            return self.catalogue.full ^ active, None
        children = []
        if budget:
            for move in branch_moves(self.catalogue, menu, active, budget):
                answer, ref = self.decide(active ^ move, budget - move.bit_count())
                if answer is not None:
                    return answer, None
                children.append(ref)
        ref = len(self.nodes)
        if ref >= MAX_PROOF_NODES:
            raise LimitError("proof node limit")
        self.nodes.append({"menu": menu, "children": children})
        self.failures[key] = ref
        return None, ref

    def lower_proof(self, root):
        if root is None:
            return None
        reachable, todo = set(), [root]
        while todo:
            ref = todo.pop()
            if ref not in reachable:
                reachable.add(ref)
                todo.extend(self.nodes[ref]["children"])
        remap = {old: new for new, old in enumerate(sorted(reachable))}
        return [
            {"menu": self.nodes[ref]["menu"],
             "children": [remap[child] for child in self.nodes[ref]["children"]]}
            for ref in sorted(reachable)
        ]

    def optimize(self, max_budget):
        previous_failure = None
        for budget in range(max_budget + 1):
            withdrawn, ref = self.decide(self.catalogue.full, budget)
            if withdrawn is not None:
                return {"status": "optimal", "withdraw": self.catalogue.names(withdrawn),
                        "optimum": budget, "lower_proof": self.lower_proof(previous_failure)}
            previous_failure = ref
        return {"status": "over_budget", "budget": max_budget,
                "lower_proof": self.lower_proof(previous_failure)}


def no_obstruction(catalogue, active):
    """Complete positive check on the active original records."""
    records = [[catalogue.ids[i], *catalogue.points[i]] for i in bits(active)]
    return next(Catalogue(records).find_cores(), None) is None


def verify_lower(catalogue, proof, budget):
    require(type(proof) is list and 0 < len(proof) <= MAX_PROOF_NODES, "invalid proof size")
    seen = {}

    def visit(ref, active, remaining):
        if ref in seen:
            require(seen[ref] == (active, remaining), "proof node reused for different state")
            return
        node = proof[ref]
        require(type(node) is dict and set(node) == {"menu", "children"}, "invalid proof node")
        catalogue.native_menu(node["menu"], active)
        seen[ref] = (active, remaining)
        moves = branch_moves(catalogue, node["menu"], active, remaining) if remaining else []
        children = node["children"]
        require(type(children) is list and len(children) == len(moves), "incomplete proof branch")
        for child, mask in zip(children, moves):
            require(integer(child, ref - 1), "invalid proof reference")
            visit(child, active ^ mask, remaining - mask.bit_count())

    visit(len(proof) - 1, catalogue.full, budget)
    require(len(seen) == len(proof), "unreachable proof node")


def verify(catalogue, answer, max_budget):
    require(type(answer) is dict, "invalid answer")
    status = answer.get("status")
    if status == "optimal":
        require(set(answer) == {"status", "withdraw", "optimum", "lower_proof"},
                "invalid optimal response")
        budget = answer["optimum"]
        require(integer(budget, max_budget), "invalid optimum")
        withdrawn = catalogue.named_mask(answer["withdraw"])
        require(withdrawn.bit_count() == budget, "wrong withdrawal count")
        require(no_obstruction(catalogue, catalogue.full ^ withdrawn), "withdrawal leaves an eight-menu")
        if budget == 0:
            require(answer["lower_proof"] is None, "zero optimum needs no lower proof")
        else:
            verify_lower(catalogue, answer["lower_proof"], budget - 1)
    elif status == "over_budget":
        require(set(answer) == {"status", "budget", "lower_proof"}
                and integer(answer["budget"], max_budget) and answer["budget"] == max_budget,
                "invalid over-budget response")
        verify_lower(catalogue, answer["lower_proof"], max_budget)
    else:
        raise ValueError("unknown answer status")
    return {"verified": True}


def graph_catalogue(order, edges):
    require(integer(order, MAX_GRAPH_ORDER) and type(edges) is list, "invalid graph")
    require(len(edges) <= order * (order - 1) // 2, "too many graph edges")
    unique = set()
    for edge in edges:
        require(type(edge) is list and len(edge) == 2
                and all(integer(x, order - 1) for x in edge)
                and edge[0] != edge[1], "invalid graph edge")
        key = tuple(sorted(edge))
        require(key not in unique, "duplicate graph edge")
        unique.add(key)
    if (order + 1) ** 2 + order + 4 * len(edges) > MAX_RECORDS:
        raise LimitError("translated catalogue record limit")
    records = [[f"v-{v}", v, v, v] for v in range(order)]
    for edge_index, (a, b) in enumerate(sorted(unique)):
        i, j = order + edge_index, order + edge_index
        s, t = order + 2 * edge_index, order + 2 * edge_index + 1
        records.extend([
            [f"e-{a}-{b}-B", a, j, t], [f"e-{a}-{b}-D", i, b, t],
            [f"e-{a}-{b}-E", b, j, s], [f"e-{a}-{b}-F", i, a, s],
        ])
    next_row = next_col = order + len(edges)
    next_sym = order + 2 * len(edges)
    for vertex in range(order):
        for g in range(order + 1):
            records.append([f"guard-{vertex}-{g}", vertex, next_col, next_sym])
            next_col += 1
            next_sym += 1
    for g in range(order + 1):
        records.append([f"isolated-{g}", next_row, next_col, next_sym])
        next_row += 1
        next_col += 1
        next_sym += 1
    return {"records": records}


def graph_witness(mode, request):
    key = "cover" if mode == "graph-lift" else "withdraw"
    require(set(request) == {"mode", "order", "edges", key}, "invalid graph witness request")
    order, edges = request["order"], request["edges"]
    graph = graph_catalogue(order, edges)
    supplied = request[key]
    if mode == "graph-lift":
        require(type(supplied) is list and all(integer(v, order - 1) for v in supplied)
                and len(set(supplied)) == len(supplied), "invalid vertex cover IDs")
        cover = set(supplied)
    else:
        catalogue = Catalogue(graph["records"])
        mask = catalogue.named_mask(supplied)
        require(mask.bit_count() <= order, "projection requires at most graph order withdrawals")
        cover = set()
        for name in catalogue.names(mask):
            parts = name.split("-")
            if parts[0] in ("v", "e"):
                cover.add(int(parts[1]))
    require(all(a in cover or b in cover for a, b in edges), "projected vertices leave an uncovered edge")
    if mode == "graph-lift":
        return {"withdraw": [f"v-{v}" for v in sorted(cover)]}
    # A valid projected cover alone does not establish that the supplied mask worked.
    require(no_obstruction(catalogue, catalogue.full ^ mask), "withdrawal leaves an eight-menu")
    return {"cover": sorted(cover)}


def run(request):
    require(type(request) is dict, "request must be an object")
    mode = request.get("mode")
    if mode == "graph-to-catalogue":
        require(set(request) == {"mode", "order", "edges"}, "invalid graph request")
        return graph_catalogue(request["order"], request["edges"])

    if mode in ("graph-lift", "graph-project"):
        return graph_witness(mode, request)

    catalogue = Catalogue(request.get("records"))
    if mode == "find-eight":
        require(set(request) <= {"mode", "records", "withdraw"}, "unknown find field")
        active = catalogue.full ^ catalogue.named_mask(request.get("withdraw", []))
        if active.bit_count() < 8:
            return {"menu": None}
        records = [[catalogue.ids[i], *catalogue.points[i]] for i in bits(active)]
        live = Catalogue(records)
        core = next(live.find_cores(), None)
        return {"menu": live.menu(core, live.full) if core else None}
    if mode == "verify-menu":
        require(set(request) <= {"mode", "records", "withdraw", "menu"}, "unknown menu field")
        active = catalogue.full ^ catalogue.named_mask(request.get("withdraw", []))
        catalogue.native_menu(request.get("menu"), active)
        return {"verified": True}
    max_budget = request.get("max_budget")
    require(integer(max_budget, MAX_BUDGET), "invalid max_budget")
    if mode == "optimize":
        require(set(request) == {"mode", "records", "max_budget"}, "invalid optimize request")
        return Hardening(catalogue).optimize(max_budget)
    if mode == "verify":
        require(set(request) == {"mode", "records", "max_budget", "answer"}, "invalid verify request")
        return verify(catalogue, request["answer"], max_budget)
    raise ValueError("unknown mode")


def main():
    try:
        data = sys.stdin.buffer.read(MAX_JSON_BYTES + 1)
        if len(data) > MAX_JSON_BYTES:
            raise LimitError("input byte limit")
        value = json.dumps(run(json.loads(data)), separators=(",", ":"))
        if len(value) > MAX_JSON_BYTES:
            raise LimitError("output byte limit")
        print(value)
    except LimitError as err:
        print(json.dumps({"status": "limit", "message": str(err)}))
        sys.exit(2)
    except (ValueError, RecursionError) as err:
        print(json.dumps({"status": "invalid", "message": str(err)}))
        sys.exit(1)


if __name__ == "__main__":
    main()
