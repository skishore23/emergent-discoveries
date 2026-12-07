#!/opt/homebrew/bin/python3.13
"""Exact modular affine continuation, with native witnesses and replay."""

import argparse
from dataclasses import dataclass
from itertools import combinations
import json
from math import isqrt
import sys
from time import perf_counter


def integer(value, minimum=0, maximum=None):
    return (type(value) is int and value >= minimum
            and (maximum is None or value <= maximum))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def object_fields(value, names):
    return type(value) is dict and value.keys() == set(names)


def equations(value, n):
    require(type(value) is list, "equations must be a list")
    for row in value:
        require(type(row) is list and len(row) == 2
                and integer(row[0]) and row[0].bit_length() <= n
                and integer(row[1], 0, 1), "invalid equation")
    return tuple(map(tuple, value))


@dataclass(frozen=True)
class Request:
    withdrawn: frozenset
    common: tuple
    continuation: tuple


@dataclass(frozen=True)
class Case:
    n: int
    m: int
    k: int
    p: int
    b: int
    records: dict
    requests: tuple

    @property
    def layer_count(self):
        return min(self.b + 1, len(self.records))

    def request(self, value):
        require(object_fields(value, ("withdrawn", "common", "continuation")),
                "invalid request fields")
        withdrawn = value["withdrawn"]
        require(type(withdrawn) is list and len(withdrawn) <= self.b
                and all(type(name) is str and name in self.records
                        for name in withdrawn)
                and len(set(withdrawn)) == len(withdrawn), "invalid withdrawals")
        return Request(frozenset(withdrawn), equations(value["common"], self.n),
                       equations(value["continuation"], self.n))


def parse_case(value):
    require(object_fields(value, ("n", "m", "k", "p", "b", "records", "requests")),
            "invalid case fields")
    n, m, k, p, b = (value[key] for key in ("n", "m", "k", "p", "b"))
    require(integer(n) and integer(b) and integer(p, 3) and p % 2 == 1
            and integer(m, 2, p - 1) and integer(k, 1, m - 1), "invalid parameters")
    require(all(p % divisor for divisor in range(3, isqrt(p) + 1, 2)),
            "p must be prime")
    residue = 1
    for exponent in range(1, m + 1):
        residue = 2 * residue % p
        if residue == 1:
            break
    require(residue == 1 and exponent == m, "incorrect multiplicative order")
    require(type(value["records"]) is list and type(value["requests"]) is list,
            "records and requests must be lists")
    records = {}
    for record in value["records"]:
        require(object_fields(record, ("id", "equations")), "invalid record fields")
        name = record["id"]
        require(type(name) is str and name and name not in records, "invalid record ID")
        records[name] = equations(record["equations"], n)
    case = Case(n, m, k, p, b, records, ())
    return Case(n, m, k, p, b, records, tuple(map(case.request, value["requests"])))


def reduce_binary(rows, basis=()):
    """Use least significant variable pivots. None denotes contradiction."""
    pivots = {mask & -mask: (mask, rhs) for mask, rhs in basis}
    for mask, rhs in rows:
        while mask:
            pivot = mask & -mask
            if pivot not in pivots:
                pivots[pivot] = mask, rhs
                break
            other_mask, other_rhs = pivots[pivot]
            mask ^= other_mask
            rhs ^= other_rhs
        else:
            if rhs:
                return None
    return tuple(pivots[pivot] for pivot in sorted(pivots, reverse=True))


def native_solution(n, rows):
    pivot_mask = 0
    point = 0
    for mask, rhs in rows:
        pivot = mask & -mask
        pivot_mask |= pivot
        if ((point & mask).bit_count() & 1) != rhs:
            point ^= pivot
    basis = []
    for index in range(n):
        vector = 1 << index
        if vector & pivot_mask:
            continue
        for mask, _ in rows:
            if (vector & mask).bit_count() & 1:
                vector ^= mask & -mask
        basis.append(vector)
    return point, basis


def span(vectors):
    points = [0]
    for vector in vectors:
        points.extend(point ^ vector for point in points[:])
    return points


def flat_keys(point, basis, k):
    """Enumerate each contained k-flat by local RREF and canonical cosets."""
    d = len(basis)
    if d < k:
        return
    native = span(basis)
    # span enumerates coefficients in increasing binary order.
    for pivot_columns in combinations(range(d), k):
        pivot_mask = sum(1 << column for column in pivot_columns)
        nonpivots = ((1 << d) - 1) ^ pivot_mask
        options = [span([1 << column for column in range(pivot + 1, d)
                         if nonpivots & (1 << column)]) for pivot in pivot_columns]
        selections = [0] * k
        while True:
            directions = span([native[(1 << pivot) ^ options[row][selections[row]]]
                               for row, pivot in enumerate(pivot_columns)])
            offset = nonpivots
            while True:
                origin = point ^ native[offset]
                yield tuple(sorted(origin ^ direction for direction in directions))
                if offset == 0:
                    break
                offset = (offset - 1) & nonpivots
            for row in range(k - 1, -1, -1):
                selections[row] += 1
                if selections[row] < len(options[row]):
                    break
                selections[row] = 0
            else:
                break


def incidence(case, reduced):
    if reduced is None or case.n - len(reduced) < case.k:
        return {}
    point, basis = native_solution(case.n, reduced)
    return dict.fromkeys(flat_keys(point, basis, case.k), 1)


def field_residual(row, pivots, p, choose_pivot):
    row = row.copy()
    while row:
        pivot = choose_pivot(row)
        value = row[pivot]
        if pivot not in pivots:
            inverse = pow(value, -1, p)
            return pivot, {key: coefficient * inverse % p
                           for key, coefficient in row.items()}
        for key, coefficient in pivots[pivot].items():
            residue = (row.get(key, 0) - value * coefficient) % p
            if residue:
                row[key] = residue
            else:
                row.pop(key, None)
    return None


def compile_layers(case, reduced):
    layers = [[] for _ in range(case.layer_count)]
    pivots = [{} for _ in layers]
    for name, rows in reduced.items():
        feature = incidence(case, rows)
        for layer, store in zip(layers, pivots):
            if not feature:
                break
            residual = field_residual(feature, store, case.p, min)
            if residual is not None:
                pivot, row = residual
                store[pivot] = row
                layer.append(name)
                break
    return layers


def check_layers(case, reduced, layers):
    require(type(layers) is list and len(layers) == case.layer_count
            and all(type(layer) is list for layer in layers), "invalid layers")
    assignments = {}
    order = {name: index for index, name in enumerate(case.records)}
    for index, layer in enumerate(layers):
        previous = -1
        for name in layer:
            require(type(name) is str and name in order and name not in assignments
                    and order[name] > previous, "layer IDs must be unique and ordered")
            assignments[name] = index
            previous = order[name]
    pivots = [{} for _ in layers]
    for name, rows in reduced.items():
        feature = incidence(case, rows)
        if name in assignments:
            store = pivots[assignments[name]]
            residual = field_residual(feature, store, case.p, max)
            require(residual is not None, "dependent retained record")
            pivot, row = residual
            store[pivot] = row
        elif feature:
            for store in pivots:
                require(field_residual(feature, store, case.p, max) is None,
                        "omission lacks an earlier span in a layer")


class Prepared:
    """Reuse compiled layers across new validated requests in this catalogue."""

    def __init__(self, case, reduced, layers):
        self.case = case
        self.layers = layers
        retained = {name for layer in layers for name in layer}
        self.rows = {name: rows for name, rows in reduced.items() if name in retained}
        self.common = {}
        self.contexts = {}

    def answer(self, request):
        context_key = request.common, request.continuation
        if context_key not in self.contexts:
            if request.common not in self.common:
                self.common[request.common] = reduce_binary(request.common)
            common = self.common[request.common]
            self.contexts[context_key] = (None if common is None else
                                          reduce_binary(request.continuation, common))
        return native_answer(self.case, self.rows, request, self.contexts[context_key])


def native_answer(case, reduced, request, context):
    if context is not None:
        for name, rows in reduced.items():
            if name in request.withdrawn or rows is None or case.n - len(rows) < case.k:
                continue
            joint = reduce_binary(rows, context)
            if joint is not None and (case.n - len(joint)) % case.m >= case.k:
                point, basis = native_solution(case.n, joint)
                return {"id": name, "point": point, "basis": basis}
    return None


def native_catalogue(case):
    return {name: reduce_binary(rows) for name, rows in case.records.items()}


def compile_catalogue(case):
    reduced = native_catalogue(case)
    return Prepared(case, reduced, compile_layers(case, reduced))


def verify_binary(rows):
    """Independent highest-variable elimination for rank and consistency."""
    basis = {}
    for mask, rhs in rows:
        augmented = (mask << 1) | rhs
        while augmented > 1:
            pivot = augmented.bit_length()
            if pivot not in basis:
                basis[pivot] = augmented
                break
            augmented ^= basis[pivot]
        if augmented == 1:
            return None
    return len(basis)


def check_witness(case, retained, request, answer):
    context = request.common + request.continuation
    winner = None
    for name in retained:
        if name in request.withdrawn:
            continue
        rows = case.records[name] + context
        rank = verify_binary(rows)
        if rank is not None and (case.n - rank) % case.m >= case.k:
            winner = name
            break
    if winner is None:
        require(answer is None, "claimed a winner for an infeasible request")
        return
    require(object_fields(answer, ("id", "point", "basis")) and answer["id"] == winner,
            "wrong original winner")
    point, basis = answer["point"], answer["basis"]
    require(integer(point) and point.bit_length() <= case.n and type(basis) is list
            and len(basis) == case.n - rank
            and all(integer(vector, 1) and vector.bit_length() <= case.n
                    for vector in basis), "invalid native point or basis encoding")
    require(verify_binary((vector, 0) for vector in basis) == len(basis),
            "dependent native kernel basis")
    for mask, rhs in rows:
        require((point & mask).bit_count() % 2 == rhs
                and all((vector & mask).bit_count() % 2 == 0 for vector in basis),
                "point or kernel vector violates an original equation")


def verify(case, result):
    require(object_fields(result, ("layers", "answers")), "invalid result fields")
    require(type(result["answers"]) is list
            and len(result["answers"]) == len(case.requests), "incorrect answer count")
    check_layers(case, native_catalogue(case), result["layers"])
    kept = {name for layer in result["layers"] for name in layer}
    retained = [name for name in case.records if name in kept]
    for request, answer in zip(case.requests, result["answers"]):
        check_witness(case, retained, request, answer)


def matched_native(case):
    """Native scan with common-prefix reductions and exact semantic deduplication."""
    compiled = native_catalogue(case)
    reduced = {}
    multiplicities = {}
    for name, rows in compiled.items():
        if rows is None or case.n - len(rows) < case.k:
            continue
        canonical = []
        for mask, rhs in rows:
            for other, other_rhs in canonical:
                if mask & (other & -other):
                    mask ^= other
                    rhs ^= other_rhs
            canonical.append((mask, rhs))
        key = tuple(canonical)
        seen = multiplicities.get(key, 0)
        if seen <= case.b:
            reduced[name] = key
            multiplicities[key] = seen + 1
    common_cache = {}
    context_cache = {}

    def answer(request):
        key = request.common, request.continuation
        if key not in context_cache:
            if request.common not in common_cache:
                common_cache[request.common] = reduce_binary(request.common)
            common = common_cache[request.common]
            context_cache[key] = (None if common is None else
                                  reduce_binary(request.continuation, common))
        return native_answer(case, reduced, request, context_cache[key])

    return answer, len(reduced)


def solve(case):
    prepared = compile_catalogue(case)
    return {"layers": prepared.layers, "answers": list(map(prepared.answer, case.requests))}


def profile(case):
    start = perf_counter()
    prepared = compile_catalogue(case)
    compiled = perf_counter()
    result = {"layers": prepared.layers, "answers": list(map(prepared.answer, case.requests))}
    answered = perf_counter()
    verify(case, result)
    checked = perf_counter()
    control, control_size = matched_native(case)
    control_compiled = perf_counter()
    control_answers = [control(request) for request in case.requests]
    control_answered = perf_counter()
    for request, answer in zip(case.requests, control_answers):
        check_witness(case, case.records, request, answer)
    require([None if item is None else item["id"] for item in result["answers"]]
            == [None if item is None else item["id"] for item in control_answers],
            "matched native control discrepancy")
    return {
        "records": len(case.records),
        "requests": len(case.requests),
        "retained": len(prepared.rows),
        "native_deduplicated": control_size,
        "seconds": {
            "compile": compiled - start,
            "answer": answered - compiled,
            "verify": checked - answered,
            "native_compile": control_compiled - checked,
            "native_answer": control_answered - control_compiled,
            "native_verify": perf_counter() - control_answered,
        },
    }


def unique_object(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON field")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("solve", "verify", "control", "profile"))
    args = parser.parse_args()
    try:
        payload = json.load(sys.stdin, object_pairs_hook=unique_object)
        if args.mode == "verify":
            require(object_fields(payload, ("case", "result")), "expected case and result")
            verify(parse_case(payload["case"]), payload["result"])
            result = {"verified": True}
        else:
            case = parse_case(payload)
            if args.mode == "solve":
                result = solve(case)
            elif args.mode == "control":
                answer, _ = matched_native(case)
                result = {"answers": list(map(answer, case.requests))}
            else:
                result = profile(case)
    except (ValueError, TypeError) as error:
        print(json.dumps({"error": str(error)}), file=sys.stderr)
        return 2
    print(json.dumps(result, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
