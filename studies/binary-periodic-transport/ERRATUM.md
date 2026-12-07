# Named return-cycle correction

At three checkpoints with two slots per state, let the first two transitions preserve state and the last switch every slot. Both original state tables for the first two links are diagonal with counts two. The final table has off-diagonal counts two. The optimal fixed count is zero. The same tables permit both two transpositions and one four-period cycle of named slots. The executable replay gives both original realizations.

The original release correctly proved existence of an optimum with one- and two-period orbits, and correctly forced the one-period state routes and residual state link counts at a tight odd word. It also asserted that every optimum's remaining named orbits have period two. That assertion is false. Within any optimum the residual named permutation alternates two equally sized state classes at checkpoint zero. Its cycles can have any even periods that sum to the deficit across a choice of optimal wiring. Indeed the residual bijections in the two directions can compose into any permutation of either class, by varying the last layer's residual bijection while preserving all transition counts. This gives every partition of the half-deficit into half-periods.

The objective theorem, the constructed interval certificate, and the independent results for those constructed certificates are unchanged. The freeze attaches to the original [v0.28.0 theorem wording](https://github.com/skishore23/emergent-discoveries/blob/v0.28.0/studies/binary-periodic-transport/cycle21/theorem.md). Version 0.28.1 corrected the proof text and added a regression. The current [status record](heldout-summary.json) marks the claim withdrawn and links the original replay receipt.

```sh
python3.13 -B check-named-orbit-boundary.py
```
