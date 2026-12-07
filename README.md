# Emergent Discoveries

This repository publishes mathematical results and algorithms developed with Emergent, a private AI research system. Emergent's agents explore questions, look for counterexamples, and develop candidate proofs and programs. Each public study explains the problem with a worked example, states what was proved, credits related work, and includes code to reproduce the checks.

## What you can explore

| Question | Result |
| --- | --- |
| How many leaves does it take to force a particular label at the root of a binary tree? | [Fibonacci bounds for binary-tree cuts](studies/binary-tree-cuts/README.md) gives sharp bounds at powers of two and uses them to compare tree shapes. |
| Can we find the exact worst case for a tree of any size? | [Exact binary-tree forcing by pairing leaves](studies/forcing-cherries/README.md) reduces the search to trees with paired leaves and constructs a tree that attains the bound. |
| What's the smallest set of leaves that reveals a difference between two trees? | [Geometry of Observability](studies/geometry-of-observability/README.md) shows when two partial answers per state suffice to find the cheapest distinguishing query. |
| If resources can fail in pairs, how many different backup plans can be first to work? | [Capacity for ranked reserve plans](studies/pair-outage-capacity/README.md) computes the exact answer in linear time and updates it efficiently when the list of possible failures changes. It returns an outage that shows why each plan wins. |
| How many reading swaps restore a required calibration period? | [Exact calibration-period repair](studies/calibration-period-repair/README.md) reduces the minimum swap count to modular cycle partitioning and reconstructs the actual swaps. |
| How many distinct queries can win on a Latin square, and what happens after erasures? | [Latin witness capacity](studies/latin-witness-capacity/README.md) classifies complete squares and gives a six-cell test for sparse erasures. |
| Can calibration be repaired in one round, and how does that relate to surface maps? | [One-round repair and map realization](studies/round-repair-and-maps/README.md) uses transportation on a small set of endpoints to reconstruct original swaps or an embedded map. |
| When can partial graphs or equation systems be summarized for every continuation? | [Continuation rank](studies/continuation-rank/README.md) gives exact compression thresholds for graph component counts and binary nullities. |
| How many exclusion queries can win on records satisfying affine checksums? | [Affine checksum capacity](studies/affine-checksum-capacity/README.md) proves an exact binomial count and recovers original witnesses without expanding the record set. |
| Can two alternative swap rounds share one exact placement? | [Simultaneous-round reconstruction](studies/simultaneous-round-reconstruction/README.md) shows how the second round changes the problem from integral flow to arbitrary tripartite quotas. |
| How many ranked backup trees can be first to survive a set of failed links? | [Spanning-tree failure capacity](studies/spanning-tree-failure-capacity/README.md) gives the exact cographic h-vector bound and preserves the original weighted winner. |
| Can quotas that each preserve whole-unit dispatch force fractional units together? | [Dispatch quota refinement](studies/dispatch-quota-refinement/README.md) identifies the least exact denominator and the two-cycle obstruction. |
| How many whole-unit shipment plans can become cheapest when a few lanes are fixed? | [Ranked shipment faces](studies/ranked-shipment-faces/README.md) combines an exact h-vector capacity law with native integral reconstruction. |
| How hard is it to withdraw the fewest routes needed to rule out eight productive reserve scenarios? | [Minimum reserve withdrawals](studies/minimum-reserve-withdrawals/README.md) proves NP-completeness and gives checkable original lower-budget certificates. |
| Can a different coefficient field preserve affine continuation decisions using much less rank? | [Affine continuation minimum rank](studies/affine-continuation-minimum-rank/README.md) gives a sharp field separation and exact native retention under record withdrawals. |
| Which affine dimension predicates admit low-rank representations, and when does the coefficient field matter? | [Dimension-invariant affine kernels](studies/dimension-invariant-affine-kernels/README.md) classifies the periods and gives the exact optimal exponential base. |
| Can arbitrary coefficients avoid the affine growth boundary? | [Unrestricted affine support growth](studies/unrestricted-affine-support-growth/README.md) proves the same periodic boundary without invariant entries in any fixed odd finite field. |
| How many named slots must change when degree moves between vertices in a fixed map? | [Minimum-slot map revision](studies/fixed-map-minimum-slot-revision/README.md) gives an exact shortest path for one unit and an exact Set Cover reduction for bulk transfers. |
| How many edits repair two assigned station rings when some successor slots are protected? | [Exact two-ring repair](studies/two-assigned-ring-repair/README.md) finds one schedule minimizing both swaps and changed slots in linear time. |
| When does minimum station-ring repair become a graph-embedding problem? | [Ring repair and graph genus](studies/ring-repair-and-graph-genus/README.md) gives exact minimum-support projection, a linear forest algorithm and a native equivalence to orientable genus. |
| When can cyclic blocks save exactly two swaps in a prescribed station-ring repair? | [Separated-cycle repair](studies/separated-cycle-ring-repair/README.md) gives a linear algorithm and proves that tail placement matters even at fixed graph and cycle counts. |
| When can every locally consistent parity report lift to an integer dispatch? | [Parity-disclosure saturation](studies/parity-dispatch-saturation/README.md) gives an exact cut-and-parity-join test with original dispatch and obstruction witnesses. |
| Can universal parity lift be hard even when each cut's worst disclosure is easy? | [Parity-dispatch hardness](studies/parity-dispatch-hardness/README.md) proves coNP-completeness on simple bipartite networks and lifts a MAX-CUT obstruction to original arc bits. |
| What does a plane embedding reveal about parity lift when vertex degrees are odd? | [Plane parity boundaries](studies/plane-parity-boundaries/README.md) gives the exact joint dual correction and reconstructs native witnesses from directed dual circuits. |
| When can named symbols exchange a whole unit without changing row or column totals? | [Native symbol exchange](studies/native-symbol-exchange/README.md) gives the exact integer order and connects unit exchange to the complete Latin 7/8 witness classification. |
| Which exact penalties can occur above the best named assignment? | [Assignment penalty levels](studies/assignment-penalty-levels/README.md) uses capped terminal cut profiles for exact cost decisions and returns original assignments. |
| How many named units can return to themselves after a periodic sequence of exact two-state transfers? | [Binary periodic transportation](studies/binary-periodic-transport/README.md) derives a sharp odd-cycle bound, forced aggregate routes and grouped named reconstruction. |
| How many named slots can still meet their first-lap deadline after some handoffs are locked? | [Disjoint locked handoffs](studies/disjoint-locked-handoffs/README.md) gives exact loss, an optimal native wiring and a longer-fragment obstruction. |
| How many simultaneous control changes can make a legal order of named steps impossible? | [Grouped precedence continuations](studies/grouped-precedence-continuations/README.md) gives exact minimum changes, native cycles and a sharp frontier bound. |
| Do the three separate binary repair prices determine the true joint two-bit cost? | [Two-bit repair prices](studies/two-bit-repair-prices/README.md) proves the full interval of possible joint costs and reconstructs original anchored phase assignments. |
| How many binary layers can three exact ledgers force even when each pair needs only one? | [Three-ledger stencil refinement](studies/three-ledger-stencil-refinement/README.md) gives sparse constructions with arbitrary exact divisibility and lossless original witnesses. |
| Which whole-layer stencils attain the exact fractional optimum? | [Nested stencil scale spectra](studies/nested-stencil-scale-monoids/README.md) gives a sparse realization of every nested pair of feasible and exact-optimal scales. |

## Try a check

With Python 3.10 or later, run the standalone verifier for the backup-plan study.

```sh
git clone https://github.com/skishore23/emergent-discoveries.git
cd emergent-discoveries
python3 -B studies/pair-outage-capacity/verify.py
```

The verifier checks six example inputs against a separate exact solver. One example is a six-resource cycle. The result is five distinct backup plans, each of which is the first working plan for at least one outage.

## Cite, reuse, or report an issue

The public notes, data, and standalone code are available under the [MIT License](LICENSE). Cite the specific study and its version tag using the repository's [citation metadata](CITATION.cff). We welcome prior-art references, counterexamples, and reproduction reports through [GitHub Issues](https://github.com/skishore23/emergent-discoveries/issues).

New studies belong in their own directory under `studies/`. Include a worked example, the claim and its assumptions, proof or validation evidence, related work, limitations, and a reproduction command. Link the study from this page and tag its release. Record any evidence that narrows a result alongside the original finding.
