# Cycle 24 frozen replay protocol

The admitted contract and nomination remain byte-identical to the hashes echoed by review 01. The freeze manifest binds the executable source, exact controls, original witness verifier, familiar data, and protocol. Unfamiliar input is supplied by the independent coordinator after freeze approval and is used byte for byte. The development generator is for familiar data only. No held-out optimization, seed inspection, or data-dependent implementation change precedes the freeze.

## Data schema

A UTF-8 JSON object holds a list named `cases`. Each case has unique string `id`, string `group`, integer `n` with sites numbered 0 through n−1, and string `kind` equal to `current` or `phase`. An edge is `[unique name, u, v, weight]`. A positive weight is an integer or exact rational string. Current cases have `defects` of length n, using integer words 0, 1, 2, 3. Word addition is XOR. Loops and parallel edges are supported in currents. Phase cases use simple primal graphs, an integer `anchor`, one `offsets` word per named edge, and `rotation` of length n, a list of cyclic outgoing dart IDs at each site. Edge i supplies dart 2i at u and 2i+1 at v. Face traversal applies dart reversal followed by successor in the vertex's cyclic order.

Optional metadata `reuse` labels cache experiments. Optional `expected` gives the independent exact optimum. `expected_binary` gives price order by character masks 1, 2, 3, each character being parity of the bits selected by its mask. `expected_guard` names a unique rejection reason from the loader/transform. Planned falsification groups include fixed-metric collisions, multi-defect currents, sphere phases beyond K4, changes of weights with fixed topology, changes of defects with fixed weighted graph, exact repeats, and separate scope/feasibility controls. Independent group choices, raw inputs, and any independent expectation values are coordinator-owned. There is no internal split of unfamiliar cases.

## Exact resources

One Python 3.13 process, Z3 4.16.0, single-thread ordinary solver defaults, no network. Run from this workspace using

```sh
ulimit -t 120
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../support /opt/homebrew/bin/gtimeout -k 5s 150s /opt/homebrew/bin/python3.13 experiment.py INPUT OUTPUT
```

The limit is per dataset, 120 CPU seconds and 150 wall seconds with a five-second kill grace. No separately imposed operating-system memory limit is available. Record peak RSS. Inputs are capped at 300,000 bytes and 80 cases, n≤24, m≤48, positive numerators and denominators of up to 40 bits, at most 24 dual faces and 10 nonzero defects. Edge names have at most 100 characters. Each exact Z3 invocation has eight seconds and success requires matching integral lower and upper bounds. Direct exhaustive control stops above 65,536 assignments, factor elimination above separator width seven, and all topology/metric/full-answer caches hold 32 entries. Z3, parsing, transform, reconstruction and independent verification all use exact arithmetic. Every timeout or disagreement is a run failure and is retained. No resource expansion on unfamiliar cases.

## Accounting and comparisons

Ordered cold pass clears caches per case, then an ordered warm pass starts from empty caches and retains entries across cases. Candidate shortest paths use the full weighted graph as a key. Whole-input exact Z3 answers use the serialized native case with only reporting metadata removed. The ordinary elimination-plan cache ignores weights and defects via original variable scopes. Ordinary three-terminal all-pairs distances use full weighted graphs. Every control's original named witness is replayed where returned. Ordinary three-terminal price verification uses an independently coded Floyd solver. The three binary min-pairing costs and their witnesses are checked by independent binary Z3. The two least expensive binary witnesses are combined and the resulting current is directly verified. Full-input controls receive exact tariffs, graph and original defects or phase offsets.

The runner logs input bytes, load and wall time, CPU and elapsed stage times, named optima and verification, cache hits, and peak RSS. Current optimization and its internal tree decoding are timed together. Phase transport has a separate integration stage. Warm and cold runs include verification and all applicable controls. Development generation time is recorded. Coordinator generation cost and account charges are reported unknown unless supplied. No timing or learning advantage is asserted.
