# Exact return in binary periodic transportation

Six named units visit three checkpoints in a repeating loop. At the first two transitions, three units stay in state zero and three stay in state one. At the final transition, two units from each state must switch and one from each state may stay. The planner knows the full table of required counts and is free to assign named successors within those counts. At most two slots can return to themselves in one period because they need the two available stay links on the final transition. Giving those links to one slot of each state attains two fixed slots. The other four slots return in two transpositions. The verifier checks the original transition counts and the named successor map.

**Status.** The original universal claim about named return periods is withdrawn. The computational replay still covers the objective and its constructed witnesses. [Counterexample and correction](ERRATUM.md)

## Exact objective and reconstruction

Each checkpoint has two named states. Incoming and outgoing whole-unit counts agree in each state. A switching word specifies a preferred stay or switch at each checkpoint. For every **odd** word, a one-period return must take at least one nonpreferred link. The maximum number of original slots fixed after one period is exactly the smaller of the batch size and the minimum nonpreferred count among odd words.

The constructive proof peels short circulation types and exchanges strands while preserving every original count. Distinct odd orbit types can be paired into fixed routes. When a remaining odd type meets a route with at least three discrepancies, a three-strand exchange creates more fixed routes. The output is a list of whole-unit interval bijections on named original slots. It can be checked without expanding an individual link for each unit.

If the optimum leaves a deficit, there is exactly one violating odd word. Each nonpreferred link is used by a uniquely determined one-period state route. The remaining slots follow the same alternating state sequence, which admits a two-period realization. Their original names can also form longer even return cycles. In width three, a deterministic three-cycle can force a three-period orbit in every realization. [Proof](cycle21/theorem.md) · [Named orbit correction](ERRATUM.md)

## Computational replay and related mathematics

The independent frozen replay covers 32 configurations, 30 exact integer flow checks, 27 rational cross-checks, and 19 full named enumerations. It verifies 346 explicit named links, 284 grouped interval blocks, 14 forced state-route aggregates in the constructed witnesses and 100 rejected witness mutations. A 63-checkpoint case with a 60-digit batch size is reconstructed with 14 interval blocks. Its exact value uses the ordinary odd-cycle criterion and the original lower witness.

For a nonzero batch, the normalized deficit is the established contextual fraction of the corresponding binary cycle. The scalar therefore agrees with the known contextuality inequalities and an ordinary linear-time value computation. Binary cycle marginal normality is also established mathematics. This study gives an explicit grouped integer construction, a forced state-route aggregate description and an exact original transportation witness. Research-procedure advantage and mathematical priority remain open. [Cycle inequalities](https://arxiv.org/abs/1206.3212) · [Contextual fraction](https://arxiv.org/abs/1705.07918) · [Cyclic contextual fraction](https://arxiv.org/abs/2110.07113) · [Binary marginal normality](https://arxiv.org/abs/0906.1784)

## Reproduce

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/binary-periodic-transport
python3.13 -B periodic_score.py --candidate cycle21/grouped.py --packet frozen-packet.json
```

The independent replay uses Z3 for the original exact transport controls. The grouped candidate has no external Python dependencies. [Freeze](freeze-review.json) · [Summary](heldout-summary.json) · [Full checks](verification.json)
