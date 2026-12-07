# Exact repair for two assigned station rings

Eight numbered stations initially form the cycle \((0\;1\;2\;3\;4\;5\;6\;7)\). Each station belongs to one of two required rings. The operator knows the current successor of each station, its ring assignment and whether its outgoing slot can be changed. One operation swaps the two current successors at distinct editable stations.

With membership sequence `AAAABBBB`, exchanging successors at stations 3 and 7 makes the two rings using one swap. With sequence `ABABABAB`, the following sequence of five swaps is necessary and sufficient: `(0,1), (1,2), (2,5), (4,7), (6,3)`. It returns the two required rings with successor array `[2,3,6,7,0,1,4,5]`. The verifier applies all the swaps to the original array, checks the write protection at each step and walks the returned rings. The two inputs have the same initial cycle lengths and requested sizes.

## The result

**Review status.** This is an archived proof argument and computational replay. The Lean target includes exact mixed and unmixed feasibility, simultaneous minima and the touched-slot claim.

Suppose the initial permutation has \(t>0\) cycles meeting both rings, \(m\) cycles contained in one ring and \(2r\) outgoing slots that point across rings. A repair exists exactly when every cross-ring slot is editable and each initial monochromatic cycle has an editable slot. One schedule simultaneously attains both minima:

\[
\text{swaps}=m+r+((r-t)\bmod 2),\qquad
\text{changed slots}=2r+m.
\]

The schedule touches exactly the slots it ultimately changes. If there are no mixed cycles, each ring with \(k>1\) initial cycles needs one editable slot on every constituent cycle. It contributes \(k-1\) swaps and \(k\) changes. An already correct ring contributes zero.

The solver compresses each maximal run of stations from the same ring to its original entry and exit. It rearranges the runs by factoring an even permutation into two full cycles, then joins the remaining monochromatic cycles. The lower bound charges cross-ring edges and the cost of connecting the initial components, with a final parity condition. The full construction and the original named output take linear time and space in the number of stations in the word model. [Proof](PROOF.md)

This specifies which information the earlier cycle-length reduction must retain when the target station assignments are fixed. The cycle-count bound alone is one on both eight-station examples. The cross-ring order accounts for the difference. The result applies to repair and rewiring tasks that permit arbitrary swaps of editable successors and require exactly two prescribed cycles. [Sequential calibration study](../calibration-period-repair/README.md)

## Independent checks

The original-domain replay checked 36 configurations. It verified both optima and one shared native schedule on all 23 feasible inputs and verified the write-protection obstruction on the other 13. The exact endpoint control checked 11,824 compatible endpoints. Literal legal-swap search also checked 26 configurations. The replay applied 70 named swaps and rejected four malformed inputs and four corrupted witnesses. Relative performance and research-procedure advantage remain open. [Frozen review](freeze-review.json) · [Summary](heldout-summary.json) · [Full results](verification.json)

## Reproduce

The solver, development audit and independent replay use the Python 3.13 standard library.

```sh
cd studies/two-assigned-ring-repair
python3.13 -B heldout_score.py --candidate two_ring.py --packet frozen-packet.json
python3.13 -B audit_two_ring.py
```

The full-cycle factorization is a classical result of Bertram. Cejtin and Rivin give a linear-time algorithm. The present construction uses it to achieve both objectives in the protected original station model. [Bertram](https://doi.org/10.1016/0097-3165(72)90102-1) · [Cejtin and Rivin](https://arxiv.org/abs/math/0303036)
