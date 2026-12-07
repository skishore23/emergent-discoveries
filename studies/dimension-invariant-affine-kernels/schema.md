# Reference interface and limits

Run `/opt/homebrew/bin/python3.13 -B affine_period.py` from the workspace and pass one UTF-8 JSON object on stdin. Success writes a JSON object and exits zero. Guarded refusal writes `{"error": "reason"}` and exits two. All list ordering is significant when it specifies first-winner priority or polynomial coefficient indices. Numbers in the schema are JSON integers.

All operations take `operation`, `prime`, and `predicate`. The prime is odd and at most 31. An optional `modulus` gives monic polynomial coefficients in ascending order, with degree 1 through 3 and field cardinality at most 49. The default `[0,1]` gives the prime field. The quotient must be a field, which the reference validates by checking that each nonzero element has a multiplicative inverse. Field elements are integers encoding polynomial digits in base `prime`. The predicate has `prefix` and nonempty `word` arrays of zeroes and ones whose combined length is at most 32. The word repeats immediately after the prefix. An empty affine intersection always rejects.

| Operation | Additional input | Output |
| --- | --- | --- |
| `classify` | None | `singly_exponential` and `least_tail_period`. For a positive classification, also `period_checked`, `exponential_base`, and the optimization fields. A zero predicate has objective −1 and null base. |
| `rank` | `width` from 0 through 4 | Optimization fields for the minimum rank at that width. |
| `catalogue` | `width`, `withdrawal_budget`, `records`, `queries` | Optimal rank `kernel`, greedy `layers`, `feature_count`, ordered control IDs in `native_deduplicated`, `visits`, and query `answers`. |

Optimization fields are `objective`, `amplitudes`, `coefficients`, `indicator_objective`, and `schedules_examined`. The objectives are maximum active degree for `classify` and integer rank for `rank` and `catalogue`. The lexicographically first amplitude assignment wins any tie. Coefficients are in affine containment coordinates. Positive classification optimizes across a full permitted period of length at most 32. Each optimization checks at most 100,000 schedules. Periodicity can be mathematically established for inputs whose finite optimization exceeds those limits, in which case the reference returns a guard refusal.

Catalogue records have a unique nonempty string `id` and an `equations` list. Each equation is `[mask,rhs]` with `0≤mask<2^width` and `rhs` zero or one. It constrains the parity of `mask & x`. A query has optional `common`, `continuation`, and `withdraw` lists, all defaulting to empty. The withdrawal list names distinct existing records and is bounded by `withdrawal_budget`. Each equation list is capped at 64, records and queries at 256 each, the withdrawal budget at 256, and stdin at two million bytes. Each answer is null or an object with original `id`, integer `point`, and integer `basis` masks. The point plus every subset XOR of basis masks is precisely the original affine solution set. `layers` carry original IDs. `visits` count surviving record probes, including repeated cached probes, independently of the cost of each probe.

Example input for the field extension separation

```json
{"operation":"classify","prime":3,"modulus":[1,0,1],"predicate":{"prefix":[],"word":[0,1,1,1,1,1]}}
```

## Verification and scoped costs

Write q for field size and t for the optimized dimension count. Field table generation takes O(q²) operations at fixed extension-degree guard. Integer triangular count construction takes O(t²) arithmetic operations on counts with O(t²) bits. Exhaustive optimization takes O(t²(q−1)^a) field operations for a accepted positions. Its assignment enumeration streams. The catalogue reference generates all affine flats at the guarded width by growing flats through cosets, then restricts to active dimensions. Generation tests at most 2^n shifts per generated flat, with set work up to O(2^n) per shift. Record feature construction does set containment for each active flat. Sparse elimination has at most b+1 attempted layers per row, with at most R pivot steps per attempt for R active flats and up to R scalar updates per step. Incidence feature rows are over the prime subfield. Linear independence is unchanged in the extension because the minors remain the same field elements, so the reference uses prime-field elimination for these rows.

The native control canonicalizes reduced record solution sets to point masks and keeps the first b+1 copies of each nonempty set. It shares canonical context reduction and uses one bitwise intersection per surviving candidate visit, with exact cardinality and a full-mask winner. The candidate preserves native equation solving and caches its reconstructed affine basis by canonical context and original ID. The independent replay scans the full original order and enumerates native points by parity on original equations regardless of either kept list. It also verifies the returned basis spans exactly the point set and is independent by cardinality. At larger widths, the ordinary control can use cached binary reduction in place of point masks and can apply the same theorem and layer algorithm. The exposed visit counts concern sample cardinality. They do not include compilation, certificate replay or equal-budget held-out measurements.

Reproduce exposed development with `/opt/homebrew/bin/python3.13 -B develop_01.py`. It compares to integer Gaussian products, direct tiny affine incidence ranks with literal intersections, independent coefficient-enumeration optima, and full original query replay. A deterministic seed is recorded in the script. The executable uses standard-library Python, a single process, and no external resources.
