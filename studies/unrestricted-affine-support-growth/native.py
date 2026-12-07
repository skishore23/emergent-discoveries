"""Binary equation interface and point-set replay."""
def uint(value, maximum):
    if type(value) is not int or not 0 <= value <= maximum:
        raise ValueError(f"expected integer in [0, {maximum}]")
    return value


def equations(rows, n):
    if not isinstance(rows, list) or len(rows) > 256:
        raise ValueError("expected at most 256 equations per system")
    result = []
    for row in rows:
        if not isinstance(row, list) or len(row) != 2:
            raise ValueError("expected [mask, rhs] equation")
        result.append((uint(row[0], (1 << n)-1), uint(row[1], 1)))
    return result


def reduce_system(rows, n):
    pivots = {}
    for mask, rhs in rows:
        while mask:
            i = mask.bit_length()-1
            if i not in pivots:
                pivots[i] = mask, rhs
                break
            old_mask, old_rhs = pivots[i]
            mask, rhs = mask ^ old_mask, rhs ^ old_rhs
        if not mask and rhs:
            return None

    def complete(point, homogeneous):
        for i, (mask, rhs) in sorted(pivots.items()):
            bit = ((mask & point).bit_count() & 1) ^ (0 if homogeneous else rhs)
            point |= bit << i
        return point

    return complete(0, False), [complete(1 << i, True) for i in range(n) if i not in pivots]


def points(rows, n):
    return {x for x in range(1 << n)
            if all((x & mask).bit_count() % 2 == rhs for mask, rhs in rows)}


def affine_sets(n):
    all_flats = layer = {(x,) for x in range(1 << n)}
    for _ in range(n):
        next_layer = set()
        for flat in layer:
            for shift in range(1, 1 << n):
                if flat[0] ^ shift not in flat:
                    next_layer.add(tuple(sorted((*flat, *(x ^ shift for x in flat)))))
        all_flats = all_flats | next_layer
        layer = next_layer
    return sorted(all_flats, key=lambda flat: (len(flat), flat))


def native_catalogue(data, mask, n):
    records, queries = data["records"], data["queries"]
    if (not isinstance(records, list) or len(records) > 1024
            or not isinstance(queries, list) or len(queries) > 1024
            or len(records)*len(queries) > 20000):
        raise ValueError("catalogue or query work exceeds limit")
    parsed = {}
    for record in records:
        name = record["id"]
        if not isinstance(name, str) or not 1 <= len(name) <= 128 or name in parsed:
            raise ValueError("expected unique nonempty original IDs")
        parsed[name] = equations(record["equations"], n)
    replay = data.get("point_replay", False)
    if type(replay) is not bool or (replay and (n > 10 or len(parsed)*len(queries)*(1 << n) > 200000)):
        raise ValueError("invalid point replay or work exceeds limit")
    results = []
    visits = 0
    for query in queries:
        common = equations(query["common"], n) + equations(query["continuation"], n)
        exclusions = query["withdrawn"]
        if (not isinstance(exclusions, list) or len(exclusions) > len(parsed)
                or any(not isinstance(name, str) or name not in parsed for name in exclusions)
                or len(set(exclusions)) != len(exclusions)):
            raise ValueError("withdrawn IDs must be distinct original names")
        withdrawn = set(exclusions)
        winner = None
        for name, rows in parsed.items():
            if name in withdrawn:
                continue
            visits += 1
            solution = reduce_system(rows + common, n)
            if solution is not None and mask[len(solution[1])]:
                point, basis = solution
                winner = {"id": name, "point": point, "basis": basis, "dimension": len(basis)}
                break
        if replay:
            expected = None
            for name, rows in parsed.items():
                if name not in withdrawn:
                    accepted = points(rows + common, n)
                    if accepted and mask[len(accepted).bit_length()-1]:
                        expected = name
                        break
            if expected != (winner["id"] if winner else None):
                raise RuntimeError("original winner mismatch")
            if winner:
                reconstructed = {winner["point"]}
                for direction in winner["basis"]:
                    reconstructed |= {x ^ direction for x in reconstructed}
                if reconstructed != accepted or len(reconstructed) != 1 << winner["dimension"]:
                    raise RuntimeError("original affine set mismatch")
        results.append(winner)
    return {"winners": results, "native_visits": visits, "point_replay": replay}
