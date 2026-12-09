# Supporting evidence for the structural rounding programme

This bundle preserves original-semantics checkers and selected development evidence for [sharp rounding](../../studies/structural-rounding/README.md) and [phase-state obstructions](../../studies/phase-quotient-obstruction/README.md). All fixtures in the structural replay are synthetic mathematical constructions. The named original variables, exact prices and deletion identities are retained. The reproduction uses Python 3.9 or later and standard-library arithmetic.

## Original sharpness and boundary checks

Run from this directory.

```sh
python3 -B methods37/verify_literal_example.py
python3 -B structural-laws-boundary/check-typed-cycles.py
python3 -B representation/check_reduced_grid.py
python3 -B representation/mark-count-check.py verify representation/inputs
```

The first checks the exact (2/(3/2)=4/3) tight example in 127 literal tokens. The second checks two order-free examples against original phase assignments. The reduced grid check uses the named 15-owner price vector, original phase tables and exact rational dual. It covers all 32,768 owner decisions by 29 minimal invalid and 144 maximal valid sets. Minimum true support cardinality is five, so mass (1/5) per owner supplies a feasible primal of cost (11/15). The exact repair costs 1. The last replay checks the paper mark-count bound's sharp series. It checks all 340 retained/identification combinations.

## Rounding synthesis

```sh
python3 -B rounding-synthesis/synthesize.py products /tmp/rounding-certificate.json
python3 -B rounding-synthesis/verify.py /tmp/rounding-certificate.json
```

The search program takes a supplied rounding geometry. Its existing finite grammar generates exact threshold candidates and attaches rational arrangement certificates. The separate checker reconstructs the subdivision and checks the bound. The established witness-retention ablation shows fewer chart checks without establishing lower total discovery cost than a strong ordinary method. The software is a supporting artifact.

## Representation recovery

```sh
python3 -B representation/replay_recovery.py
```

The eight anonymized native CSPs contain only original allowed phases, pairwise forbidden tuples, owner prices and a price cap. The replay recovers forbidden retained sets and typed product proposals. The raw phase oracle independently verifies all 832 deletions and the rounded atoms. Six proposals fit the certified consumer. The seventh has a two-owner forbidden support. The eighth is ternary but a valid original repair exposes a missing Cartesian corner.

Ordinary exact decomposition recovered the same supports. First disagreement and point retention each used 2,066 reachability checks across 19 witness rounds. Maximum-coverage selection used 22,900 checks across eight rounds with identical final quality. A direct symbolic obstruction method was cheaper than either loop in the recorded local diagnostic. The matched standalone and guided workflows both recovered exact supports on the same small blind packet. Previously frozen external energy instances gave exact answer reconstructions and equal-quality conventional controls. No broader comparative capability result is established.

## Unrelated archive studies

- [Directed-triangle reconstruction](directed-triangle/README.md) reproduces known finite results, with an alternate proof route on the regular branch at order 24.
- [Exact dictionary lookup](dictionary-retrieval/README.md) retains the failed radius-two performance hypothesis and original answer-set checks.
