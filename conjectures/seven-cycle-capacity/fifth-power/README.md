# Research checkpoint · 368 words in five coordinates

Polak and Schrijver constructed 367 pairwise nonconfusable words in
$C_7^{\boxtimes 5}$. The open target here is a code of size 368.
A codeword pair must differ by one of $2,3,4,5$ modulo seven in
at least one coordinate. The exact comparison in the example
checker puts $368^{140}$ above both the pinned LaVerdi
700-coordinate cardinality and the separate pending candidate in
this repository. The search reached 367.
[Polak and Schrijver](https://arxiv.org/abs/1808.07438) ·
[Capacity ledger](https://teorth.github.io/optimizationproblems/constants/9a.html)

## Worked example

The first-coordinate counts of the supplied 367-word code are
`[55,52,53,52,55,50,50]`. A coordinate permutation, reflection
and translation of the supplied 357-word core can fit those
counts only with profile `[54,51,53,51,54,47,47]`. Deleting
packed word `14002` lowers the third count to 52. The remaining
366 words are independent and their counts fail to dominate
every core profile.

The argument uses a necessary condition for containment. Any image
of the core contained in the candidate would contribute at least
its own count to each level of the chosen axis. The replay lists
all profiles from all five source axes, both signs and all seven
shifts. It also checks every native pair, the single deletion, the
known translated core in the incumbent, and two corrupted inputs.
[Explicit word lists](example.json)

```sh
python3 conjectures/seven-cycle-capacity/fifth-power/check_example.py
```

The new contribution is the marginal-profile test and the
366-word construction outside the shared core. The incumbent
comes from the Polak–Schrijver construction.

## Search coverage

The internal replay excluded 368 in 78,102 geometric-release
trials spanning 77,691 distinct pinned configurations. A wider
adaptive block left 2,951 trials open, and 374 trials with paired
donors also remain open. The direct search subject to the
core-excluding profile condition reached its time limit. The
standalone example above replays the seed and its marginal
argument. The batch totals are internal search results.
