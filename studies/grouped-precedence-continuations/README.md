# Exact precedence under grouped controls

A runbook has two stages and a fixed precedence link from the last step back to the first. One route in the first stage requires x=1, and another requires y=1. The second stage requires x=0. Starting from x=y=0, the contradictory x route can never form a cycle. The y route closes a genuine cycle after one change, with x=0 and y=1. Removing the y route leaves every setting safe.

The planner knows every named step and record, the jointly oriented comparisons, and the baseline. It returns the minimum number of control changes that make a legal order impossible. A failing answer supplies the full setting and an actual simple directed cycle of named records. A safe setting can be checked by ordering every original step.

## Exact transport and its limit

Use stages of private parallel routes and the single original return. A disabled comparison is a dead end for forward travel. Every original directed cycle therefore chooses one route per stage and requires mutually compatible literals. Under the guard that a bit occurs at most twice and with opposite polarities when repeated, a compatible route choice pays once per selected changed bit. Its unmatched selected occurrences can be carried across each stage cut, with one cheapest prefix retained per subset. Expand the winning routes to recover the original native cycle.

The native decision is NP-complete in the unbudgeted case by transporting a known forbidden-pair path construction for 3-SAT. If (w) pairs cross a stage cut, every one of the (2^w) prefix behaviors can be required when the task asks for every original continuation. Their acceptance matrix is a disjointness matrix, with rank (2^w) over every field. This lower bound concerns the stated continuation interface. Exact scalar solvers that keep the original information can do much less work. The frozen 12-pair example uses 4,096 candidate states with all pairs separated, and two with pairs interleaved, with the same exact optimum zero. [Proof](PROOF.md)

## Independent evidence

The independent frozen packet contains 35 cases, 6,065 settings checked by complete original enumeration, 87 exact warm native-solver calls, 26 named cycles, 59 safe named orders, six SAT transfers and 272 complete prefix/suffix checks. All agreed, and 26 damaged cycles were rejected.

In the researcher's separate frozen transfer packet, warm original SMT and compiled BDD controls solved all 24 cases. The candidate agreed on its 20 in-scope cases. Four cases exceeded its registered width cap of 16 and are retained as guard refusals with the raw source-failure labels. The theoretical recurrence assumes indexed masks. The frozen implementation also scans controls at each stage; this work is charged in the complete run. The retained timing ledger uses conservative 20-second reservations for failed processes. These are budget reservations. The evidence gives an exact guarded algorithm and a sharp continuation limit with no comparative research advantage claim. [Checks](heldout-summary.json) · [Full replay](verification.json) · [Compressed transfer record](researcher-transfer.json.gz)

The transfer record expands to the original JSON with `gzip -dc researcher-transfer.json.gz`. The [raw record at the original release](https://github.com/skishore23/emergent-discoveries/blob/v0.30.0/studies/grouped-precedence-continuations/researcher-transfer.json) retains its original citation path.

Forbidden-pair paths, ordered BDDs and the rank of the disjointness matrix are established. The study transports those mechanisms to named precedence records and the original Hamming objective. [Forbidden-pair complexity](https://doi.org/10.1016/j.dam.2009.03.018) · [Ordered BDDs](https://doi.org/10.1109/TC.1986.1676819) · [Disjointness rank](https://web.cs.ucla.edu/~sherstov/pdf/mfcs-disjointness.pdf)

## Reproduce

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/grouped-precedence-continuations
python3.13 -B precedence_score.py --candidate-dir . --packet frozen-packet.json
```

The independent score uses Z3 for original exact decisions. The frontier candidate has no external dependency. [Freeze](freeze-review.json)
