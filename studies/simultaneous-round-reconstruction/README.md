# Two alternative swap rounds realize arbitrary tripartite quotas

Start with two cycles of three named stations, `(0 1 2)(3 4 5)`. Place slots a and b on the first cycle and c and d on the second. The first slots are anchored at a=0 and c=3. The solver chooses b from {1,2} and d from {4,5}. On that same original placement, one proposed round exchanges pairs (a,d) and (b,c). A separate proposed round exchanges (a,c) and (b,d). Each must produce two cycles of length three. Both solver and verifier receive the same slots, pairing tables, and prescribed cycle lengths. [Original six-station instance](data/six-station.json)

A direct check of the four anchored placements gives the following results.

| Placement (b,d) | First round | Second round |
| --- | --- | --- |
| (1,4) | Fails | Passes |
| (1,5) | Passes | Fails |
| (2,4) | Passes | Fails |
| (2,5) | Fails | Passes |

Both rounds have feasible placements on their own. Their simultaneous linear equations require every residual gap to be one-half, so the shared rational assignment cannot describe named stations. For example, the first round on (b,d)=(1,5) gives `(0 3 2)(1 4 5)`, while the second gives `(0 4 5 2)(1 3)). [Proof and named walkthrough](PROOF.md)

## Why the change from one round to two matters

Each positive gap counts the stations in a segment between successive slots on an original cycle. The segment follows a specific edited cycle after the paired exchanges. For one round, each gap contributes once to an original cycle and once to an edited cycle. After subtracting the required unit gap, the constraints are bipartite incidence equations. An integral flow can construct an original placement whenever the margins are feasible.

For two alternative rounds, each gap contributes to three labelled partitions. The theorem embeds every finite tripartite quota system with no isolated vertices using four darts per original hyperedge. The first layer represents the hyperedges. Three auxiliary layers let both alternative edits pair every dart. Original margins force all auxiliary residual gaps to zero. The orbit equations on the base layer then reproduce the three prescribed quota families exactly.

The construction preserves rational and integer feasible vectors in both directions. For integer inputs, cumulative original gaps give a bijection to anchored placements. Unit quotas encode perfect three-dimensional matching, so the fixed-skeleton problem with two alternatives is NP-complete, even with explicit station lists. The result concerns fixed pairings applied separately to one common original placement, with labelled target orbit lengths. [Theorem and reduction](PROOF.md)

## Independent reproduction

The frozen independent packet has 18 quota systems. Exact source and native checks agreed on 13 integral cases, two rational-only cases, and three infeasible cases. Both individual flows passed in the two rational-only cases. Enumeration inspected 10,400 anchored placements on 14 cases and matched all 76 feasible placements to direct quota assignments. More general transportation hardness and single-round incidence integrality already supply strong controls. The new result is the exact realization of those constraints by the stated permutation model. A runtime advantage or research-procedure advantage was outside the proved claim. [Independent summary](data/heldout-summary.json) · [Original and lifted results](data/verification.jsonl)

Use Python 3.10 or later from the repository root.

```sh
cd studies/simultaneous-round-reconstruction
work=$(mktemp -d)
python3 -m venv "$work/venv"
"$work/venv/bin/python" -m pip install -r requirements.txt
"$work/venv/bin/python" -B cycle04.py data/six-station.json
"$work/venv/bin/python" -B quota_cases.py "$work/quota-packet.json"
"$work/venv/bin/python" -B quota_score.py cycle04.py "$work/quota-packet.json" "$work/quota-replay.jsonl"
```

The exact joint solver uses Z3. The native replay expands station labels when it verifies an integer witness. The proof also gives a succinct certificate whose verification depends on the bit size of the input, using the segment equations directly. External priority for the simultaneous realization remains open. [Annotated-relation transportation](https://arxiv.org/abs/2312.02023) · [Multiway transportation complexity](https://arxiv.org/abs/math/0207200) · [Permutation and map correspondence](https://arxiv.org/abs/1407.7568)
