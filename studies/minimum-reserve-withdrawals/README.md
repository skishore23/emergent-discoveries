# Minimum withdrawals to rule out eight winners

A reserve catalogue lists named routes, each with an ingress, an egress and a risk class. A query forbids one label of each type. A route first accepted by a query makes that query productive. The operator can withdraw routes before the ordered queries are chosen and wants every menu to have at most seven productive queries.

In the worked triangle, each of the three vertices supplies one original interface route and each edge supplies four private routes. Replicated guards and isolated routes bring the catalogue to 31 records. Withdrawing any two interface routes leaves no eight-winner menu. Every single withdrawal leaves one. The two optimal original withdrawals correspond to a minimum vertex cover of the triangle. [Native example](development-results.json)

## Exact complexity and algorithm

For any catalogue in which no two routes agree in two coordinates, checking a proposed withdrawal set is polynomial. Any eight-winner menu leaves the six-cell pattern from the Latin study after its first two queries. Those six routes alone are insufficient. There must also be a living route accepted by the first query and a living route first accepted by the second. All three groups are disjoint. The solver identifies the six routes and the two prefix pools and reconstructs a complete original menu. [Six-cell criterion](../latin-witness-capacity/README.md) · [Proof](proof.md)

Choosing a smallest withdrawal set is NP-hard, and deciding whether a given budget suffices is NP-complete. The reduction maps each graph edge to a six-cell pattern on its two endpoints. Every remaining pattern has sufficient live prefixes within the relevant budget. A vertex cover lifts to withdrawals of its interface routes. Any successful withdrawal set within that budget projects to a graph cover of at most its cardinality, even though all guards and private routes cost the same and can be withdrawn.

To search exactly, expose a surviving eight-menu. Each valid continuation must remove a selected tail route or exhaust one of its two prefix pools. Branch on those choices, respecting the remaining budget. A complete lower-budget branch proof carries actual original menus at every node, including a surviving menu at each zero-budget leaf. The checker reconstructs every branch from the native records and queries.

## Independent evidence

The replay checked 11 original pair-linear catalogues and 11 graph-derived catalogues. Direct native optimum enumeration also agreed in 17 of those cases. The checker independently replayed 203 lower-proof nodes, rejected 44 certificate mutations and confirmed all seven malformed or over-limit refusals. The two-way reduction preserved original graph and route identities. [Verification summary](heldout-summary.json)

Exact hitting-set search is a strong ordinary comparator. On the encoded graph family, ordinary vertex cover already gives the optimum. The study establishes a harder inverse decision and an exact executable representation. Comparative speed, external priority and research-procedure advantage remain open. [Query resilience](https://arxiv.org/abs/1507.00674) · [Self-join resilience](https://arxiv.org/abs/1907.01129) · [Resilience via integer programming](https://arxiv.org/abs/2212.08898)

## Reproduce

With Python 3.10 or later, run from this directory.

```sh
scratch=$(mktemp -d)
python3 -B withdrawal_cases.py "$scratch/packet.json"
python3 -B withdrawal_score.py reserve_hardening.py "$scratch/packet.json" "$scratch/verification.json"
```

The program takes a single JSON request on standard input. The frozen packet is available for direct replay. [Schema](schema.md)
