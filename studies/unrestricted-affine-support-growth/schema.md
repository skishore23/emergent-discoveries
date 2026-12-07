# Executable interface and limits

Run `/opt/homebrew/bin/python3.13 -B affine_rank.py` with one JSON object on standard input. Successful output is one JSON object. Invalid input exits 2 and writes a JSON error to standard error. An internal certificate contradiction fails the process.

## Input

- `width` is an integer from 0 to 128.
- `field` has an odd prime `p` at most 79 and optional `modulus`, a monic irreducible polynomial given by coefficients in ascending order. The default `[0,1]` represents the prime field. Degree is at most four and total field size at most 81. A field element is an integer in `[0,p^degree)` encoding its polynomial by base-p digits.
- Provide precisely one of `mask`, a list of integer bits of length width plus one, and `period`, an object with `prefix` and `word` bit lists. The prefix can be empty and the word must be nonempty. Both are limited to 512 bits. The first copy of the word starts immediately after the prefix.
- Optional `direct: true` requests whole-matrix native point enumeration at width at most four. Optional `matrix` triggers the same enumeration and supplies a square array of field elements in order of increasing flat cardinality, then lexicographic order of increasing point tuples. Both axes use this order. Include every nonempty flat. An inconsistent system is not an axis in this representation. A point is a binary vector encoded as a nonnegative integer, with bit zero as the first variable.
- Optional `records` and `queries` must appear together. Each record has a distinct nonempty string `id` of at most 128 characters and an `equations` array. Each query has `common` and `continuation` equation arrays and a `withdrawn` list of distinct original IDs. An equation is `[mask,rhs]` with mask in `[0,2^width)` and integer rhs in `[0,1]`. It means the parity of the masked binary vector equals rhs. Each array has at most 256 equations. Both record and query count are at most 1,024 and their product is at most 20,000.
- Optional `point_replay: true` with a catalogue independently verifies the winner and solution set. It requires width at most ten and at most 200,000 as the product of record count, query count and number of points.
- Input limit is 2,000,000 bytes. Invariant schedule enumeration is enabled at width at most 16 with at most 20,000 choices. No unrestricted optimization search is performed. The witnessed coincidence of lower and upper bounds certifies an exact unrestricted minimum.

## Output

- `affine_flat_counts[j]` counts all native j-flats. `boolean_coefficients[j]` is the prime-subfield incidence coefficient. `boolean_rank` is the exact rank of the literal zero-one matrix.
- `point_or_flat_diagonal_lower` is the diagonal from the smallest accepted dimension. `power_lower` inverts the Frobenius-refined power bound and `power_bound_at_lower` records that bound at the reported inverse. The larger lower bound is `unrestricted_lower`.
- `upper_amplitudes` witnesses an invariant encoding. `invariant_exact_rank` gives the best invariant rank if certified and is null otherwise. `invariant_schedules_visited` counts schedule enumeration steps. `unrestricted_upper` is at most the rank of the invariant witness and may improve if a supplied matrix has lower rank. `unrestricted_exact_rank` is populated only when lower and upper bounds coincide.
- `period_classification` is null for finite masks and otherwise reports the asymptotic classification, least tail period, characteristic's order of 2 and first incompatible prefix dimension or null. This field describes the infinite predicate.
- `direct`, when requested, reports the number of native flats, checked native pairs, exact literal rank and the supplied candidate's rank if a matrix is supplied.
- `catalogue.winners` has one entry per original query. Null means infeasible. A non-null entry has the original `id`, a native integer `point`, integer masks of a full `basis` for the homogeneous kernel, and `dimension`. The catalogue reports surviving-record visits and whether independent point replay ran.

## Costs

Incidence generation uses O(n²) integer operations on counts of O(n²) bits. Coordinate transforms use O(n²) field operations per schedule, and inversion uses O(log R) integer comparisons with binomial/power work on integers whose lengths depend on n and the guarded field. The table field implementation builds O(Q²) entries with O(a²) schoolbook arithmetic operations per product. Native flat enumeration is exponential in the width in general and explicitly guarded. The literal intersection control constructs an F-by-F matrix for F nonempty flats and direct elimination takes O(F³) field operations in the worst case. Catalogue replay can exhaust points while the equation solver uses binary elimination with n-bit masks and at most 768 joint equations per record. No cost advantage is inferred from these counts.
