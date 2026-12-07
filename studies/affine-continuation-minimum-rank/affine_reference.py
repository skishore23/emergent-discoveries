"""Independent original-assignment and modular rank controls."""

from itertools import product


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def shift(mask, point):
    return sum(1 << (x ^ point) for x in set_bits(mask))


def affine_spaces(width):
    linear = {1}
    affine = {0:0}
    for d in range(width+1):
        for mask in linear:
            for point in range(1 << width):
                affine[shift(mask,point)] = d+1
        if d<width:
            linear = {mask | shift(mask,point) for mask in linear
                      for point in range(1 << width) if not mask & (1 << point)}
    return {mask:d-1 for mask,d in affine.items()}


def affine_model(width, equations):
    return sum(1 << point for point in range(1 << width) if
               all(((point & row).bit_count() & 1) == rhs for row,rhs in equations))


def representative_equations(width, mask):
    if not mask:
        return [[0,1]]
    points = list(set_bits(mask))
    orthogonal = [(row,(row & points[0]).bit_count()%2)
                  for row in range(1,1<<width)
                  if len({(row & point).bit_count()%2 for point in points})==1]
    pivots = {}
    result = []
    for row,rhs in orthogonal:
        remaining = row
        while remaining:
            pivot = remaining.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = remaining
                result.append([row,rhs])
                break
            remaining ^= pivots[pivot]
    assert affine_model(width,result)==mask
    return result


def dimension(mask):
    return mask.bit_count().bit_length()-1


def accepts(mask, modulus, threshold):
    return bool(mask) and dimension(mask)%modulus >= threshold


def evaluate_original(width, records, continuation, common, withdrawn, modulus, threshold):
    attached = affine_model(width,[*continuation,*common])
    for record in records:
        if record["id"] not in withdrawn:
            kept = attached & affine_model(width,record["equations"])
            if accepts(kept,modulus,threshold):
                return {"id":record["id"],"point_mask":kept,"dimension":dimension(kept)}
    return None


def binary_rank(boolean_rows):
    pivots = {}
    for row in boolean_rows:
        remaining = row
        while remaining:
            pivot = remaining.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = remaining
                break
            remaining ^= pivots[pivot]
    return len(pivots)


def modular_rank(matrix, prime):
    basis = {}
    for raw in matrix:
        row = [value%prime for value in raw]
        for col,pivot in sorted(basis.items()):
            if row[col]:
                multiplier = row[col]
                row = [(x - multiplier*y)%prime for x,y in zip(row,pivot,strict=True)]
        first = next((i for i,value in enumerate(row) if value),None)
        if first is not None:
            inverse = pow(row[first],-1,prime)
            basis[first] = [value*inverse%prime for value in row]
    return len(basis)


def full_support_audit(width, modulus, threshold, prime):
    spaces = affine_spaces(width)
    ordered = sorted(spaces)
    flats = [mask for mask in ordered if spaces[mask]==threshold]
    counts = {mask: sum(mask & flat == flat for flat in flats) for mask in ordered}
    expected_rows = []
    counts_matrix = []
    for a,b in product(ordered,repeat=2):
        overlap = a & b
        expected_rows.append(accepts(overlap,modulus,threshold))
        counts_matrix.append(counts[overlap]%prime)
    assert [x!=0 for x in counts_matrix] == expected_rows
    width_matrix = len(ordered)
    binary = [sum(1<<i for i,x in enumerate(expected_rows[offset:offset+width_matrix]) if x)
              for offset in range(0,len(expected_rows),width_matrix)]
    modular = [counts_matrix[offset:offset+width_matrix] for offset in range(0,len(counts_matrix),width_matrix)]
    rank_p = modular_rank(modular,prime)
    binary_count = binary_rank(binary)
    assert rank_p==len(flats)
    assert all(accepts(a & b,modulus,threshold) == (a==b) for a,b in product(flats,repeat=2))
    return {"width":width,"modulus":modulus,"threshold":threshold,"prime":prime,"spaces":width_matrix,
            "pairs":len(expected_rows),"flats":len(flats),"indicator_binary_rank":binary_count,
            "native_modular_rank":rank_p}
