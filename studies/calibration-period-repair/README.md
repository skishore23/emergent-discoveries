# Exact swaps to restore a calibration period

Two channels report the same eight possible readings at eight named stations. Each channel uses each reading once. The arrays are `A = [2,7,4,0,5,6,3,1]` and `B = [0,2,6,7,3,4,1,5]`. You can exchange two station readings in B for one unit of cost. The repaired readings must admit an additive calibration whose channel offsets differ by an element of order four. Both solvers receive A, B, and the required order. [Worked input](data/worked-example.json)

The independent verifier can search the actual named swaps. It first reaches a valid calibration in three steps. The arithmetic solver forms the relative permutation from B readings back to station names through A. Its cycle lengths are 2, 3, and 3. Modulo four, multiplication by three gives positive prices 2, 1, and 1. Every feasible block of original cycles has positive price divisible by four, so all three cycles must form one block. The solver uses the block to recover swaps of stations `(7,5)`, `(5,1)`, and `(2,1)`. The new B is `[0,6,5,7,3,2,1,4]`. Offsets zero and two in the integers modulo eight have the required difference. The checker replays the swaps and tests every original calibration equation.

## Exact reduction

Let A and B be bijections and let their original readings differ at every station. Write `P = A⁻¹B`, let `c` be its number of cycles, and let `L ≥ 2` divide the number `N` of stations. Let `b` be the maximum number of blocks into which the original cycles can be partitioned with each block's total length divisible by L. The minimum number of swaps is

```text
c + N/L − 2b
```

The calibration equations force every cycle of the repaired relative permutation to have length L. In the lower bound, the swaps connect original cycles into components. A component with p original cycles and q final cycles requires at least p−1 merges and therefore at least p+q−2 swaps. The converse merges and splits each optimal block using exactly that many swaps, with an explicit lift to the original station names and calibration coordinates. The reduction also yields strong NP-hardness for variable L on explicit arrays. [Proof](PROOF.md)

The search can keep just a histogram of cycle lengths modulo L. The solver first tries to certify an optimal partition using positive residues under a common unit multiplier. If that fails, an exact residue-count dynamic program finds the maximum number of balanced blocks. The original cycle lists supply the names and cyclic order for reconstructing the answer. The two channels, distinct initial readings, arbitrary station pairs, sequential swaps, and freely chosen calibration group delimit the result.

## Independent checks and controls

The frozen synthetic packet contains 27 original cases. A separate exact integer model enumerated minimal zero-sum configurations and checked the optimum in each case. Four of those cases also had a shortest-path search over the native swaps. All 52 answer mutations and four invalid inputs were rejected. The fast certificate succeeded on 18 cases. Nine used the exact fallback. [Frozen packet](data/repair-packet.json) · [Independent optima](data/expected.jsonl) · [Verification and benchmark summary](data/heldout-summary.json)

| Frozen workload | Groups won | Aggregate exact-control CPU / candidate CPU |
| --- | ---: | ---: |
| Constructed index-one cold | 3 of 4 | 15.09× |
| Unconditioned cold | 1 of 6 | 0.96× |
| Known index-two fallback | 0 of 3 | 0.82× |
| Shared seeds and changed summaries | 3 of 3 | 1.67× |
| Changed-summary requests only | 2 of 3 | 0.55× |
| Exact-repeat requests | 2 of 3 | 0.94× |

The fastest matched conventional method per group is drawn from a complementary-pair residue DP and an exact configuration solver with the same unit upper bound. The stream evaluates exact summary caching and model-pattern reuse. The erasure arm disables the certificate attempt and retains the exact fallback. Timed paths include representation, construction, native lift, and checking. The largest conditional win comes from the constructed order-23 case. Unconditioned and changed-only workloads failed the aggregate advantage gate. These synthetic tests support an exact algorithm and a conditional speed result. Lifetime advantage and real-world calibration utility remain open. [Raw timing and erasure measurements](data/measurements.json)

## Reproduce

Python 3.10 or later suffices for the worked example and its checker. Run from the repository root.

```sh
cd studies/calibration-period-repair
work=$(mktemp -d)
python3 -B solve_repair.py < data/worked-example.json > "$work/answer.json"
python3 - "$work/answer.json" <<'CASE' | python3 -B verify_repair.py
import json
import sys
from pathlib import Path

case = json.loads(Path("data/worked-example.json").read_text())
case["answer"] = json.loads(Path(sys.argv[1]).read_text())
print(json.dumps(case))
CASE
```

The independent replay and full comparison also use the pinned Z3 Python package. The replay writes one checked answer and mutation result per case. Timing will vary by host.

```sh
python3 -m venv "$work/venv"
"$work/venv/bin/python" -m pip install -r requirements.txt
"$work/venv/bin/python" -B independent_replay.py audit data/repair-packet.json "$work/audit.jsonl"
"$work/venv/bin/python" -B certify_repair.py data/repair-packet.json --repeats 5 > "$work/timing.json"
```

## Related work

The positive-price certificate uses the established index of a cyclic zero-sum sequence. Published index-two examples supply an explicit failure mode for the certificate attempt. The exact residue-count recurrence is a standard approach to maximizing zero-sum prefixes. The maximum zero-sum partition problem over integers is closely related, with integer equality in place of modular equality. The result here is the original swap-cost identity and its executable calibration reconstruction. Priority for the combination remains open. [Chapman and Smith](https://www.maths.tcd.ie/EMIS/journals/INTEGERS/papers/f27/f27.pdf) · [Peng and Li](https://arxiv.org/abs/1303.1676) · [Residue batching problem](https://leetcode.com/problems/maximum-number-of-groups-getting-fresh-donuts/) · [Fertin, Fontaine, Jean, and Vialette](https://doi.org/10.1016/j.tcs.2024.114811)
