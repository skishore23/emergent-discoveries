# Independent review of the rebuilt cycle collision theorem

One vertex on either side knows one alphabet label. An edge reads its own left and right endpoints and uses the shared table. For a six-cycle the receiver observes three ordered pairs, with right vertex \(i\) observing left vertices \(i\) and \(i+1\) in that order. Using addition over the two-symbol alphabet as a worked example, the all-zero assignment and the all-one assignment both give the all-zero ordered output. Both count as distinct originals, and each also contributes one ordered identical assignment pair. The finite formal result bounds how many distinct pairs must agree for arbitrary tables and larger alphabets.

The specification fixed before proof work has SHA-256 `c77fd81aca8ce7a11c7a295d7cfad692fbb4ff16da9c59af6425e3487317b8b4`. The coordinator ran a clean build and separate `leanchecker` replay for all seven modules with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The verified theorem `CycleCollision.statement_proof` inhabits the unchanged proposition. The allowed axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Original semantics

The two `(Fin l → Fin n)` factors label the two disjoint sides. No restriction excludes repeated labels. `next` implements cyclic wraparound. `output` applies the same function with the same argument order at both incident edges of every right vertex. `collisionCount` compares the full arrays and counts ordered pairs of original assignments. The separately filtered identical assignments have cardinality exactly \(n^{2\ell}\), proved by the diagonal injection. The block injections recover the original two assignments componentwise. The subtraction in the conclusion counts precisely the nonidentical pairs. Since the mixed blocks and off-diagonal block have an off-diagonal pair at a vertex, their injections can contribute only nonidentical pairs. No rotating, relabeling or quotienting of the source enters the theorem.

The natural-number result holds for every \(n,\ell\ge2\), every table, and every majorant \(s\) with \(s^2\ge n-1\). It proves
\[
 M_2-n^{2\ell}\ge n^{2\ell}
 \left(\frac{(n-1-2s)_+}{n-1}\right)^{2\ell}.
\]
Set \(s=\lceil\sqrt{n-1}\rceil\) to get a lower factor \(2-O_\ell(n^{-1/2})\) for \(M_2/n^{2\ell}\). The sharper \(2-O_\ell(n^{-1})\) estimate, the singleton trade-off, and the higher-moment constants remain independent paper arguments. The formal result is a genuine improvement over the \(n^{2\ell}\) even-cycle bound because it retains the identical assignments and forces asymptotically another input count of nonidentical pairs.

[Generated formal claim](CLAIM.txt) · [Runtime-independent replay entry point](replay_lean.sh) · [Clean replay](replay.log) · [Strongest matched ordinary bound](https://extremalcombinatorics.com/notes/sec_evenCycles.html) · [Current term-coding frontier](https://arxiv.org/html/2602.08110v2#S5)
