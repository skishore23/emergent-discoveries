"""Exact controls: native incremental SMT and compiled ordered BDD."""
from collections import deque
from functools import lru_cache

class ControlLimit(RuntimeError):
    pass


def answer(instance, setting, cycle, **stats):
    minimum = None if setting is None else sum(setting[g] != b for g, b in instance.baseline.items())
    return {"minimum": minimum, "setting": setting, "cycle": cycle,
            "within_budget": minimum is not None and minimum <= instance.budget, **stats}


def native_smt(instance, timeout_ms=12_000):
    import z3

    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    controls = {name: z3.Bool(f"control_{i}") for i, name in enumerate(instance.baseline)}
    incoming = {v: [] for v in instance.vertices}
    outgoing = {v: [] for v in instance.vertices}
    arcs = []
    for i, edge in enumerate(instance.records):
        orientations = [(edge.tail, edge.head)]
        if edge.literal is not None:
            orientations.append((edge.head, edge.tail))
        for sign, (u, v) in enumerate(orientations):
            used = z3.Bool(f"arc_{i}_{sign}")
            if edge.literal is not None:
                control, literal = edge.literal
                forward = controls[control] if literal else z3.Not(controls[control])
                solver.add(z3.Implies(used, forward if sign == 0 else z3.Not(forward)))
            outgoing[u].append(used)
            incoming[v].append(used)
            arcs.append((used, u, v, edge.name))
    solver.add(z3.Or(*(used for used, _, _, _ in arcs)))
    for vertex in instance.vertices:
        ins, outs = incoming[vertex], outgoing[vertex]
        if len(ins) > 1:
            solver.add(z3.AtMost(*ins, 1))
        if len(outs) > 1:
            solver.add(z3.AtMost(*outs, 1))
        solver.add(z3.Or(*ins) == z3.Or(*outs))
    edits = [z3.Not(controls[g]) if bit else controls[g] for g, bit in instance.baseline.items()]
    probes = 0

    def check(bound):
        nonlocal probes
        probes += 1
        assumptions = [z3.AtMost(*edits, bound)] if bound < len(edits) else []
        result = solver.check(*assumptions)
        if result == z3.unknown:
            raise ControlLimit(solver.reason_unknown())
        return solver.model() if result == z3.sat else None

    model = check(len(edits))
    if model is None:
        return answer(instance, None, None, probes=probes)
    lo = 0
    hi = sum(z3.is_true(model.eval(edit, model_completion=True)) for edit in edits)
    while lo < hi:
        bound = (lo + hi) // 2
        other = check(bound)
        if other is None:
            lo = bound + 1
        else:
            model = other
            hi = sum(z3.is_true(other.eval(edit, model_completion=True)) for edit in edits)
    setting = {g: int(z3.is_true(model.eval(var, model_completion=True))) for g, var in controls.items()}
    selected = {u: (v, name) for used, u, v, name in arcs
                if z3.is_true(model.eval(used, model_completion=True))}
    start = at = next(iter(selected))
    cycle = []
    while True:
        at, name = selected[at]
        cycle.append(name)
        if at == start:
            break
    return answer(instance, setting, cycle, probes=probes)


class BDD:
    def __init__(self, cap):
        self.nodes = [None, None]
        self.unique = {}
        self.cache = {}
        self.cap = cap

    def node(self, variable, low, high):
        if low == high:
            return low
        key = (variable, low, high)
        if key not in self.unique:
            if len(self.nodes) >= self.cap:
                raise ControlLimit("BDD node cap")
            self.unique[key] = len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    def combine(self, conjunction, left, right):
        if left == right:
            return left
        if left < 2:
            return right if left == conjunction else left
        if right < 2:
            return left if right == conjunction else right
        low_id, high_id = sorted((left, right))
        key = (conjunction, low_id, high_id)
        if key not in self.cache:
            if len(self.cache) >= self.cap * 4:
                raise ControlLimit("BDD operation cache cap")
            vl, ll, lh = self.nodes[left]
            vr, rl, rh = self.nodes[right]
            variable = min(vl, vr)
            low = self.combine(conjunction, ll if vl == variable else left,
                               rl if vr == variable else right)
            high = self.combine(conjunction, lh if vl == variable else left,
                                rh if vr == variable else right)
            self.cache[key] = self.node(variable, low, high)
        return self.cache[key]


def native_bfs_cycle(instance, setting):
    start, goal = instance.junctions[0], instance.junctions[-1]
    outgoing = {v: [] for v in instance.vertices}
    for edge in instance.records:
        if edge.name == "system/return":
            continue
        u, v = edge.tail, edge.head
        if edge.literal is not None and setting[edge.literal[0]] != edge.literal[1]:
            u, v = v, u
        outgoing[u].append((v, edge.name))
    parents = {start: None}
    queue = deque([start])
    while queue and goal not in parents:
        u = queue.popleft()
        for v, name in outgoing[u]:
            if v not in parents:
                parents[v] = (u, name)
                queue.append(v)
    cycle = []
    current = goal
    while current != start:
        current, name = parents[current]
        cycle.append(name)
    return list(reversed(cycle)) + ["system/return"]


def compiled_bdd(instance, cap=60_000):
    first_occurrence = list(dict.fromkeys(g for stage in instance.stages
                                         for _, literals in stage for g, _ in literals))
    numbers = {g: i for i, g in enumerate(first_occurrence)}
    bdd = BDD(cap)
    root = 1
    for stage in instance.stages:
        disjunction = 0
        for _, literals in stage:
            conjunction = 1
            for g, bit in literals:
                literal = bdd.node(numbers[g], 1 - bit, bit)
                conjunction = bdd.combine(True, conjunction, literal)
            disjunction = bdd.combine(False, disjunction, conjunction)
        root = bdd.combine(True, root, disjunction)
        if root == 0:
            return answer(instance, None, None, bdd_nodes=len(bdd.nodes) - 2)

    @lru_cache(maxsize=None)
    def cheapest(node):
        if node < 2:
            return (0 if node == 1 else float("inf"), 0, 0)
        var, low, high = bdd.nodes[node]
        baseline = instance.baseline[first_occurrence[var]]
        return min((cheapest(low)[0] + baseline, 0, low),
                   (cheapest(high)[0] + 1 - baseline, 1, high))

    setting = dict(instance.baseline)
    node = root
    while node >= 2:
        var = bdd.nodes[node][0]
        _, value, node = cheapest(node)
        setting[first_occurrence[var]] = value
    assert node == 1
    return answer(instance, setting, native_bfs_cycle(instance, setting), bdd_nodes=len(bdd.nodes) - 2)
