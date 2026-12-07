# First-lap return with disjoint locked handoffs

Five checkpoints each carry four named slots. Nine handoffs are locked in advance, with edge counts 2, 2, 2, 2, and 1. No name appears in two locks. An orbit that closes after one lap can contain at most two locks. It is impossible to realize all nine locks using four such orbits. The optimum has two one-lap orbits and one double-lap orbit, and the construction names every original handoff.

The planner knows the deterministic next state of each checkpoint position, its named slots, and every locked source-target pair. It must complete a full bijection on names at each transition. First-lap means the first full circuit of the state permutation, which can take several checkpoint periods. The verifier checks names, locked links, successor positions and actual return durations.

## Exact theorem

Consider one state circuit of length (n) with (m) original names at each position. Let (S) be the total number of locked handoffs on the circuit. If (n) is even, every name can be assigned to a one-lap orbit. If (n=2s+1), put (e=max(0,S-ms)). Then the maximum number of one-lap orbits is (m-2e). A native optimum has exactly (e) double-lap orbits and no longer ones.

The proof sums the maximum lock density of each return orbit. It then reserves (e) original locks on every position edge and turns them into (e) named double laps. Standard multicycle edge coloring allocates all remaining locked endpoints to actual one-lap routes. Accounting by state-circuit length gives the total first-deadline score when different circuits have different lap durations. [Proof](PROOF.md)

The disjoint-endpoint guard is substantive. An even ten-position circuit with capacity two can have five overlapping locked paths that conflict in an odd cycle. Its exact native optimum has no one-lap return. A different overlapping-path fixture on eight positions permits both named slots to return in one lap. The guarded theorem refuses both, and the unrestricted native controls check their respective answers.

## Independent checks

The frozen evaluation covers 31 guarded inputs and two outside-guard fixtures. It verifies 1,000 named successor links, rejects 31 corrupted wires, and compares 33 state-circuit controls using independent original named-bijection enumeration and exact packing of original one-lap trajectories. Larger guarded examples use the original odd-capacity bound and verify every named successor. Independent ordinary methods agree throughout the checked scope.

The exact multicycle coloring bound and the relation between longer fragments and circular-arc conflicts belong to established graph theory. The theorem connects those bounds to the exact native loss and reconstructs the locks. Equal-information ordinary structural controls may use the same construction. Mathematical priority and comparative research advantage remain open. [Multicycle coloring](https://www.sciencedirect.com/science/article/pii/S0166218X09001954) · [Circular-arc path-coloring comparison](https://www.sciencedirect.com/science/article/pii/S1389128602004486)

## Reproduce

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/disjoint-locked-handoffs
python3.13 -B handoff_score.py --candidate return_lift.py --packet frozen-packet.json
```

The candidate uses the Python standard library. The independent original trajectory-packing control uses Z3. [Freeze](freeze-review.json) · [Summary](heldout-summary.json) · [Full checks](verification.json)
