"""Guarded exact affine kernel optimizer and original witness replay."""

import itertools
import json
import math
import sys

LIMITS = {"width": 4, "period": 32, "prime": 31, "field_size": 49, "schedules": 100000,
          "records": 256, "queries": 256, "equations": 64, "input_bytes": 2000000}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def bounded(value, low, high):
    return type(value) is int and low <= value <= high


def counts(length):
    gaussian = [[1]]
    for d in range(1, length):
        previous = [0] + gaussian[-1] + [0]
        gaussian.append([previous[j] + (1 << j) * previous[j + 1] for j in range(d + 1)])
    return [[value << (d - j) for j, value in enumerate(row)]
            for d, row in enumerate(gaussian)]


class Field:
    def __init__(self, p, modulus):
        check(isinstance(modulus, list) and 2 <= len(modulus) <= 4
              and all(bounded(x, 0, p - 1) for x in modulus) and modulus[-1] == 1,
              "invalid monic field polynomial")
        degree = len(modulus) - 1
        self.p, self.size = p, p ** degree
        check(self.size <= LIMITS["field_size"], "field size guard")
        digits = [tuple((value // p ** j) % p for j in range(degree))
                  for value in range(self.size)]

        def encode(vector):
            return sum((value % p) * p ** j for j, value in enumerate(vector))

        def multiply(left, right):
            product = [0] * (2 * degree - 1)
            for i, a in enumerate(left):
                for j, b in enumerate(right):
                    product[i + j] += a * b
            for i in range(len(product) - 1, degree - 1, -1):
                for j, c in enumerate(modulus[:-1]):
                    product[i - degree + j] -= product[i] * c
            return encode(product[:degree])

        self.sub = [[encode(a - b for a, b in zip(left, right)) for right in digits]
                    for left in digits]
        self.mul = [[multiply(left, right) for right in digits] for left in digits]
        check(all(1 in row for row in self.mul[1:]), "field polynomial is reducible")


def invert(values, rows, field):
    coefficients = []
    for d, value in enumerate(values):
        for j, c in enumerate(coefficients):
            value = field.sub[value][field.mul[rows[d][j] % field.p][c]]
        coefficients.append(value)
    return coefficients


def optimize(bits, field, objective):
    total = (field.size - 1) ** sum(bits)
    check(total <= LIMITS["schedules"], "amplitude enumeration guard")
    rows = counts(len(bits))

    def score(coefficients):
        active = [j for j, c in enumerate(coefficients) if c]
        if objective == "degree":
            return max(active, default=-1)
        return sum(rows[-1][j] for j in active)

    best = None
    choices = [range(1, field.size) if bit else (0,) for bit in bits]
    for values in itertools.product(*choices):
        coefficients = invert(values, rows, field)
        candidate = (score(coefficients), values, coefficients)
        if best is None or candidate < best:
            best = candidate
    return {"objective": best[0], "amplitudes": list(best[1]), "coefficients": best[2],
            "indicator_objective": score(invert(bits, rows, field)), "schedules_examined": total}


def predicate(spec):
    prefix, word = spec["prefix"], spec["word"]
    check(isinstance(prefix, list) and isinstance(word, list) and word
          and len(prefix) + len(word) <= LIMITS["period"]
          and all(bounded(bit, 0, 1) for bit in prefix + word), "invalid predicate")
    length = next(k for k in range(1, len(word) + 1) if len(word) % k == 0
                  and all(bit == word[i % k] for i, bit in enumerate(word)))
    pure = all(bit == word[(i - len(prefix)) % length] for i, bit in enumerate(prefix))

    def bit_at(d):
        return prefix[d] if d < len(prefix) else word[(d - len(prefix)) % length]

    return bit_at, length, pure


def classify(bit_at, length, pure, field):
    p = field.p
    order = next(m for m in range(1, p) if pow(2, m, p) == 1)
    coprime, power = length, 1
    while coprime % p == 0:
        coprime //= p
        power *= p
    if not pure or order % coprime:
        return {"singly_exponential": False, "least_tail_period": length}
    period = order * power
    check(period <= LIMITS["period"], "classification period guard")
    result = optimize([bit_at(d) for d in range(period)], field, "degree")
    degree = result["objective"]
    result.update(singly_exponential=True, least_tail_period=length, period_checked=period,
                  exponential_base=2 ** (degree + 1) if degree >= 0 else None)
    return result


def validated_equations(system, width):
    check(isinstance(system, list) and len(system) <= LIMITS["equations"], "equation list guard")
    check(all(isinstance(row, list) and len(row) == 2 and bounded(row[0], 0, (1 << width) - 1)
              and bounded(row[1], 0, 1) for row in system), "invalid binary equation")
    return system


def native(system, width):
    pivots = {}
    for mask, rhs in system:
        for index in sorted(pivots, reverse=True):
            if mask & (1 << index):
                old_mask, old_rhs = pivots[index]
                mask ^= old_mask
                rhs ^= old_rhs
        if not mask:
            if rhs:
                return None
            continue
        index = mask.bit_length() - 1
        for other, (old_mask, old_rhs) in list(pivots.items()):
            if old_mask & (1 << index):
                pivots[other] = (old_mask ^ mask, old_rhs ^ rhs)
        pivots[index] = (mask, rhs)
    point = sum(rhs << index for index, (_, rhs) in pivots.items())
    basis = [(1 << free) | sum(1 << index for index, (mask, _) in pivots.items()
                               if mask & (1 << free))
             for free in range(width) if free not in pivots]
    return point, basis


def expand(witness):
    if witness is None:
        return frozenset()
    point, basis = witness
    points = [point]
    for direction in basis:
        points += [x ^ direction for x in points]
    return frozenset(points)


def affine_flats(width):
    points = range(1 << width)
    level = {frozenset([x]) for x in points}
    for d in range(width + 1):
        yield sorted(level, key=lambda flat: tuple(sorted(flat)))
        if d < width:
            level = {flat | frozenset(y ^ shift for y in flat) for flat in level
                     for shift in points if (min(flat) ^ shift) not in flat}


def insert(row, pivots, p):
    residual = row.copy()
    while residual:
        column = min(residual)
        leading = residual[column]
        if column not in pivots:
            scale = pow(leading, -1, p)
            pivots[column] = {j: value * scale % p for j, value in residual.items()}
            return True
        for j, value in pivots[column].items():
            replacement = (residual.get(j, 0) - leading * value) % p
            if replacement:
                residual[j] = replacement
            else:
                residual.pop(j, None)
    return False


def prepare(original, width, budget, p, coefficients):
    active = [flat for d, level in enumerate(affine_flats(width))
              if coefficients[d] for flat in level]
    layers = [[] for _ in range(min(budget + 1, len(original)))]
    pivots = [{} for _ in layers]
    kept, deduplicated, seen = [], {}, {}
    for name, system in original.items():
        points = expand(native(system, width))
        if points and seen.get(points, 0) < budget + 1:
            deduplicated[name] = sum(1 << x for x in points)
            seen[points] = seen.get(points, 0) + 1
        row = {j: 1 for j, flat in enumerate(active) if flat <= points}
        for layer, layer_pivots in enumerate(pivots):
            if insert(row, layer_pivots, p):
                layers[layer].append(name)
                kept.append(name)
                break
    return active, layers, kept, deduplicated


def direct_answer(original, context, drops, width, bit_at, visits):
    for name, system in original.items():
        if name in drops:
            continue
        visits["full_replay"] += 1
        points = frozenset(x for x in range(1 << width)
                           if all((x & mask).bit_count() % 2 == rhs for mask, rhs in system + context))
        if points and bit_at(len(points).bit_length() - 1):
            return name, points
    return None


def catalogue(data, width, p, bit_at, kernel):
    records, queries, budget = data["records"], data["queries"], data["withdrawal_budget"]
    check(isinstance(records, list) and len(records) <= LIMITS["records"]
          and isinstance(queries, list) and len(queries) <= LIMITS["queries"]
          and bounded(budget, 0, LIMITS["records"]), "catalogue guard")
    original = {}
    for record in records:
        name = record["id"]
        check(isinstance(name, str) and name and name not in original, "invalid record ID")
        original[name] = validated_equations(record["equations"], width)
    active, layers, kept, deduplicated = prepare(original, width, budget, p, kernel["coefficients"])
    cache, compiled_cache, answers = {}, {}, []
    visits = {"compiled": 0, "native_deduplicated": 0, "full_replay": 0}
    for query in queries:
        drops = query.get("withdraw", [])
        check(isinstance(drops, list) and all(isinstance(name, str) and name in original for name in drops)
              and len(set(drops)) == len(drops) <= budget, "invalid withdrawal")
        context = (validated_equations(query.get("common", []), width)
                   + validated_equations(query.get("continuation", []), width))
        context_key = tuple(tuple(row) for row in context)
        if context_key not in cache:
            context_points = expand(native(context, width))
            context_mask = sum(1 << x for x in context_points)
            cache[context_key] = context_mask
        context_mask = cache[context_key]
        compiled_context = compiled_cache.setdefault(context_mask, {})

        def compiled_answer():
            for name in kept:
                if name in drops:
                    continue
                visits["compiled"] += 1
                if name not in compiled_context:
                    compiled_context[name] = native(original[name] + context, width)
                witness = compiled_context[name]
                if witness is not None and bit_at(len(witness[1])):
                    return {"id": name, "point": witness[0], "basis": witness[1]}
            return None

        control = None
        for name, record_mask in deduplicated.items():
            if name in drops:
                continue
            visits["native_deduplicated"] += 1
            mask = record_mask & context_mask
            if mask and bit_at(mask.bit_count().bit_length() - 1):
                control = (name, frozenset(x for x in range(1 << width) if mask & (1 << x)))
                break
        answer = compiled_answer()
        direct = direct_answer(original, context, drops, width, bit_at, visits)
        actual = None if answer is None else (answer["id"], expand((answer["point"], answer["basis"])))
        check(actual == control, "native comparator disagreement")
        check(actual == direct and (answer is None or len(actual[1]) == 2 ** len(answer["basis"])),
              "original replay disagreement")
        answers.append(answer)
    return {"answers": answers, "layers": layers, "native_deduplicated": list(deduplicated),
            "feature_count": len(active), "visits": visits, "kernel": kernel}


def run(data):
    p = data["prime"]
    check(bounded(p, 3, LIMITS["prime"]) and p % 2 == 1
          and all(p % d for d in range(2, math.isqrt(p) + 1)), "odd prime required")
    field = Field(p, data.get("modulus", [0, 1]))
    bit_at, length, pure = predicate(data["predicate"])
    operation = data["operation"]
    if operation == "classify":
        return classify(bit_at, length, pure, field)
    check(operation in ("rank", "catalogue"), "unknown operation")
    width = data["width"]
    check(bounded(width, 0, LIMITS["width"]), "width guard")
    kernel = optimize([bit_at(d) for d in range(width + 1)], field, "rank")
    return kernel if operation == "rank" else catalogue(data, width, p, bit_at, kernel)


def main():
    try:
        source = sys.stdin.buffer.read(LIMITS["input_bytes"] + 1)
        check(len(source) <= LIMITS["input_bytes"], "input size guard")
        print(json.dumps(run(json.loads(source)), sort_keys=True))
    except (ValueError, KeyError, TypeError, AttributeError, IndexError) as error:
        print(json.dumps({"error": str(error)}))
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
