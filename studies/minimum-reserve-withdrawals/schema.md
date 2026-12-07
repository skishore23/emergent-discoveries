# Reserve hardening JSON interface

Run with the supplied `/opt/homebrew/bin/python3.13 -B reserve_hardening.py`. It reads a single UTF-8 JSON object from standard input and writes a single JSON object. There are no dependencies beyond Python's standard library.

Each record is `[id, ingress, egress, risk]`. IDs are nonempty unique strings of at most 128 characters. Each coordinate is an integer in [0, 2³¹−1] in its own type. No two records may match in two coordinates. A query is an array of three catalogue labels, with `null` allowed in each coordinate for its fresh label. A menu object has eight `queries` and eight native `witnesses` in the same order.

| Mode | Fields besides mode | Successful output |
| --- | --- | --- |
| find-eight | records, optional withdraw (default empty) | menu, either a native menu object or null |
| verify-menu | records, menu, optional withdraw (default empty) | verified true |
| optimize | records, max_budget | optimal with optimum, withdraw and lower_proof, or over_budget with budget and lower_proof |
| verify | records, max_budget, answer from optimize | verified true |
| graph-to-catalogue | order, edges | records |
| graph-lift | order, edges, cover | withdraw |
| graph-project | order, edges, withdraw | cover |

A graph's vertices are integers from zero through order minus one. Edges are arrays of two distinct endpoints, with no duplicate undirected edge. A cover is a duplicate-free array of vertex IDs. Withdrawals are duplicate-free arrays of original record IDs. Graph projection requires a successful withdrawal of size at most graph order. The verifier checks the supplied catalogue and treats every route as withdrawable.

A positive optimum b carries a lower proof at b−1. Zero optimum carries null. An over-budget result carries a lower proof at its declared budget. A proof is an array of nodes, root last, each with a native menu and an ordered array children of lower integer node indices. At zero remaining budget there are no children. Otherwise the first six children each withdraw one tail witness in witness order, positions three through eight. They are followed, when affordable, by deleting the entire first-prefix pool P and then the entire second-prefix pool Q. The active routes in P avoid the first query. Those in Q are hit by the first query and avoid the second. Child budgets decrease by the actual deletion counts. The verifier reconstructs node states. Certificate IDs are original input strings.

Exit 0 means the request completed, including over-budget and absence of a menu. Exit 1 returns status invalid, including malformed or rejected certificates. Exit 2 returns status limit, which does not assert any result. Registered limits are 16,000,000 bytes in either direction, 5,000 records, 60 graph vertices subject to record limit, optimization budgets from 0 to 20, 2,000,000 join steps, 30,000 stored lifted cores, 3,000,000 optimization obstruction scan steps and 30,000 proof nodes. Proof verification may return a limit when success checking hits the core-enumeration bound. Pair-index searches and counts apply to the explicit input only.

For independent replay use a fresh process per request, with a proposed per-request wall allowance of 30 seconds and process memory allowance of 512 MiB when the runner supports it. These allowances are separate from the executable's deterministic guards. The supplied development replay runs with `/opt/homebrew/bin/python3.13 -B development-01.py`.
