"""Exact scoring and independent capacity certificates for the frozen outage roster."""

from collections import Counter
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import sys


def pair(x, upper):
    return (isinstance(x, list) and len(x) == 2 and all(type(v) is int for v in x)
            and 0 <= x[0] < x[1] < upper)


def check_input(case):
    assert set(case) == {'n', 'outages'}
    n, outages = case['n'], case['outages']
    assert type(n) is int and 0 <= n <= 100_000
    assert len(outages) <= (18 if n <= 28 else 300_000)
    assert all(pair(outage, n) for outage in outages)
    assert len(set(map(tuple, outages))) == len(outages)


def check_answer(case, answer):
    assert isinstance(answer, dict) and set(answer) == {'capacity', 'plans', 'witness_outages'}
    n = case['n']
    cap = answer['capacity']
    assert type(cap) is int and 0 <= cap <= 6
    plans, witnesses = answer['plans'], answer['witness_outages']
    assert isinstance(plans, list) and isinstance(witnesses, list)
    assert len(plans) == len(witnesses) == cap
    assert all(pair(plan, n + 2) for plan in plans)
    assert all(pair(edge, n) for edge in witnesses)
    assert len(set(map(tuple, plans))) == len(set(map(tuple, witnesses))) == cap
    assert set(map(tuple, witnesses)) <= set(map(tuple, case['outages']))
    for index, edge in enumerate(witnesses):
        assert set(edge).isdisjoint(plans[index])
        assert all(not set(edge).isdisjoint(previous) for previous in plans[:index])


def exact(case):
    """Native subset search. Keep only outage pairs rejected by the chosen plan."""
    n, outages = case['n'], list(map(tuple, case['outages']))
    vertices = sorted({v for edge in outages for v in edge} | {n, n + 1})
    incident = {v: 0 for v in vertices}
    for index, (a, b) in enumerate(outages):
        incident[a] |= 1 << index
        incident[b] |= 1 << index
    reject = {}
    for a, b in combinations(vertices, 2):
        reject.setdefault(incident[a] | incident[b], (a, b))

    @cache
    def best(remaining):
        if not remaining:
            return ()
        children = {remaining & mask: plan for mask, plan in reject.items() if remaining & ~mask}
        answer = ()
        for tail in sorted(children, key=int.bit_count, reverse=True):
            if 1 + tail.bit_count() <= len(answer):
                break
            candidate = best(tail)
            if len(candidate) + 1 > len(answer):
                newly_served = remaining ^ tail
                index = (newly_served & -newly_served).bit_length() - 1
                answer = ((children[tail], outages[index]), *candidate)
            if len(answer) == min(remaining.bit_count(), 6):
                break
        return answer

    chain = best((1 << len(outages)) - 1)
    return {'capacity': len(chain), 'plans': [list(p) for p, _ in chain],
            'witness_outages': [list(e) for _, e in chain]}


def structural(case, proof):
    """Independent upper check on a specified stress graph, with a native lower witness."""
    edges, n = case['outages'], case['n']
    if not edges:
        return {'capacity': 0, 'plans': [], 'witness_outages': []}
    degree = Counter(v for e in edges for v in e)
    if proof['upper'] == 'universal-six':
        upper = 6
    elif proof['upper'] == 'degree-sum':
        # After a productive plan, every still-unassigned outage meets one of
        # its endpoints. Distinct later winners need distinct such outages.
        upper = 1 + sum(sorted(degree.values(), reverse=True)[:2])
    elif proof['upper'] == 'star':
        # A productive plan omits the center. Its two resources can meet at
        # most two remaining edges of the star.
        center = proof['center']
        assert all(center in edge for edge in edges)
        upper = 3
    else:
        raise ValueError(proof['upper'])
    indices = sorted(set(proof['kernel_vertices']))
    id_of = {vertex: index for index, vertex in enumerate(indices)}
    kernel_edges = [sorted((id_of[a], id_of[b])) for a, b in edges if a in id_of and b in id_of]
    assert len(kernel_edges) <= 18
    lower = exact({'n': len(indices), 'outages': kernel_edges})
    assert lower['capacity'] == upper, (len(edges), lower['capacity'], upper)
    lift = [*indices, n, n + 1]
    for key in ('plans', 'witness_outages'):
        lower[key] = [sorted(lift[i] for i in p) for p in lower[key]]
    return lower


def main():
    manifest, answers_file = map(Path, sys.argv[1:])
    result = []
    for row in json.loads(manifest.read_text())['cases']:
        case = json.loads((manifest.parent / row['file']).read_bytes())
        check_input(case)
        answer = exact(case) if row['upper'] == 'exact' else structural(case, row)
        check_answer(case, answer)
        result.append(dict(id=row['id'], group=row['group'], upper=row['upper'], **answer))
    answers_file.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'verified_cases': len(result), 'capacities': Counter(r['capacity'] for r in result)}))


if __name__ == '__main__':
    main()
