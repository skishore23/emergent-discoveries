# Shipment CLI schema and finite execution limits

Run `/opt/homebrew/bin/python3.12 -B shipment.py` with one UTF-8 JSON object on standard input. The solver writes one JSON object and a newline. No dependencies besides the Python standard library. Lane, supplier and customer labels are their respective zero-based input indices.

## Input

| Field | Type and meaning |
| --- | --- |
| supply | Array of nonnegative integer unit totals by supplier |
| demand | Array of nonnegative integer unit totals by customer |
| lanes | Array of triples [supplier index, customer index, nonnegative integer capacity] |
| k | Nonnegative integer count of original endpoint requirements |
| cost or costs | Optional array, one unit price per lane, defaults to zero, only one spelling allowed |
| weighted | Optional array of objects with exactly id, vector, weight |

A price or weight is a JSON integer, an exact decimal JSON number, or a string containing a signed integer or a signed numerator followed by a slash and unsigned positive denominator. The accepted input numerator and denominator each have at most 96 bits after reduction. Decimal JSON numbers have at most 100 characters and exponent magnitude at most 100. Prices are minimized. Original plan ties are lexicographically compared in lane index order. Weighted rows minimize weight and break ties by input index. The ID is a unique integer of at most 96 bits or a unique string of at most 128 characters. A vector is a nonnegative integral lane vector and must be a feasible vertex. Different IDs may name the same vector. Reject unexpected keys, duplicate object keys, Boolean integers and out-of-range lane endpoints.

## Output

The successful record fields are:

| Field | Meaning |
| --- | --- |
| status | The string ok |
| dimension | Relative dimension of the original feasible polytope |
| f | Counts of nonempty faces by increasing codimension; starts at one |
| h | Coefficients from degree zero through relative dimension |
| capacity | Sharp h-prefix with the given k |
| facets | One canonical endpoint requirement per distinct facet, in first occurrence order |
| vertices | Lexicographically ordered objects with vector, cost, exposure |
| scenarios | All named requirement combinations of size at most k, including infeasible ones, ordered by size then lexicographically by endpoint labels |
| retained | Present only when weighted is supplied, even if empty; original IDs in ranked order |

A requirement is [lane index, side], with side zero closing the lane and side one setting it to capacity. Both named clauses exist for a zero-capacity lane. A vertex cost is a reduced rational string, with integers written without a denominator. Its exposure is a list of canonical requirements of minimum possible size, which may exceed input k. Scenario objects contain requirements and winner, the index into vertices or null. If weighted was supplied they additionally contain weighted_winner, an original ID or null. A vertex vector is complete and can be replayed without the auxiliary support points.

An empty base polytope yields `{"status":"infeasible"}` unless any weighted row is supplied, in which case such a row is refused as not_extreme. Invalid data, an exceeded work limit or a failed structural guard yields status refused with a reason string. In particular nonfacet indicates an endpoint locus that is nonempty, proper and has codimension greater than one. Nonsimple indicates failure of the simple-relative-polytope guard. If both guards fail, nonfacet can be reported first. Always-true and impossible clauses are retained in scenario replay but create no facets.

## Exact limits

| Bound | Limit |
| --- | ---: |
| Input bytes | 65,536 |
| Total suppliers and customers | 24 |
| Lanes | 16 |
| Magnitude bits of integer input quantities | 96 |
| Spanning-forest/bound setting trial bound | 200,000 |
| Distinct vertices | 256 |
| Total possible facet-subset visits, counting duplicates | 100,000 |
| Named scenarios | 10,000 |
| Supplied weighted rows | 256 |
| Weighted rows times the square of the filtered basis size | 24,000,000 |

The forest trial bound is binom(p,r) times 2^(p−r) for p positive-capacity lanes and incidence rank r. Each trial uses O(n+m) integer operations, following a traversal for its proposed forest. The face trial bound is V times 2^d for V vertices and dimension d. Scenario enumeration uses the sum of binom(2m,j) through min(k,2m) and then O(k+V+W) work per scenario for W weighted rows, including comparison against the retained family. Exposure uses O(V²d) set operations. The support-point solver uses O(Vd³) rational operations if there are weighted rows. Elimination uses O(WK²) rational operations for K basis columns. Cramer minors have at most factorial magnitude before multiplying by the bounded target. Evaluation heights add when multiplying at most d support coordinates, and elimination heights are controlled by minors of the bounded integer evaluation matrix. Costs and balances use exact integer and rational operations, with initial magnitudes capped as above. Output contains bounded arrays of at most 10,000 scenarios, 256 vertex records and 256 retained IDs, with bounded label lengths. The reference solver deliberately enumerates; this is no polynomial-time claim in unbounded input.

Run the development checks with `/opt/homebrew/bin/python3.12 -B development.py`. A verifier can impose a 60-second process limit per CLI case. The software separately enforces the deterministic operation and size guards in the table.
