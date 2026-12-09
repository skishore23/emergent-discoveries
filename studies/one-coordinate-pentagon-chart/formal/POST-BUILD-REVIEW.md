# Post-build review of the exact one-coordinate pentagon chart theorem

**Verdict.** Accept the checked claim for publication as a sharp finite theorem. For every integer \(n\ge1\), the largest induced domain in \(C_5^{\boxtimes n}\) admitting a strict real circle chart with one output has exactly \(2^{n+1}\) words. The output map may have collisions.

## Fidelity and verification

In the native pentagon, distinct letters are adjacent when they differ by \(\pm1\) modulo five. In a strong power, two distinct words are adjacent when every coordinate is equal or adjacent. Hence a source nonedge is exactly a pair with difference \(2\) or \(3\) modulo five in at least one original coordinate. Inducing on the chosen domain preserves this test for every retained pair. A graph cohomomorphism is a homomorphism on complements, so every original nonedge must map to a target nonedge. For representatives in \([0,1)\), the circular distance is \(\min(d,1-d)\) with \(d=|f(x)-f(y)|\). Strict separation above \(2/5\) is exactly \(2/5<d<3/5\). Both endpoints fail. The representation covers every circle point and the condition allows collisions within source cliques and separation of source edges. [Specification](OneCoordinateSpec.lean) · [Scope](SCOPE.md)

The specification SHA-256 matches the scope pin. The generated claim gives a universal upper bound over all finite domains and all real maps satisfying the strict predicate, together with existence of an attaining domain and map for every \(n\ge1\). The supplied log records kernel replay of the specification, separate scope check and all five proof modules under Lean 4.36.0 and Mathlib \(\texttt{fc4f59e577feb1a4956671bc04ac18aaaf8cd842}\). The reported dependencies are propext, Classical.choice and Quot.sound, and the allowlist passed. This review used the existing replay record and inspected the proof sources. [Generated claim](CLAIM.txt) · [Replay log](FULL-REPLAY.log)

## Why the bound is sharp

If a source coordinate uses all five labels, choose one word per label and take the cycle \(0,2,4,1,3,0\). Every step is a source nonedge. Each forward image difference modulo one must lie in \((2/5,3/5)\). They sum to an integer by telescoping, yet the sum lies strictly between 2 and 3. Thus every coordinate omits a label. Rotating away the omitted label leaves a four-vertex path. The formal path coding is injective on the retained domain, so it preserves word counts. [Circle proof](OneCoordinateCircle.lean) · [Assembly](OneCoordinateProof.lean)

Split the circle into five half-open bins of length \(1/5\). Each consecutive bin pair spans an arc of length \(2/5\), including the wraparound pair. Its preimage is a clique and fits into a box of size \(B=2^n\), with two adjacent labels per path coordinate. The ordinary fractional clique bound assigns weight \(1/2\) to each of the five pair preimages. Each word receives weight one, so \(|D|\le(5/2)B\). Those five cardinality inequalities alone allow \(B/2\) words per bin. The exact bound \(2B\) improves the fractional bound by a factor of \(4/5\). [Box counts and overlaps](OneCoordinateBoxes.lean)

An empty bin lets two boxes cover the rest. Equal consecutive box anchors likewise give a two-box cover by grouping three bins together. In the remaining cases each bin sits in the intersection of neighboring boxes, whose anchors differ by at most one in each coordinate since the intersection is occupied. One changed coordinate costs a factor of two in that bin and two changes cost a factor of four. Two transitions with at least two changes yield \(3B/2+2B/4=2B\). Five single-coordinate transitions are impossible since each flips the parity of the sum of the anchor coordinates. With exactly one large transition, rotate it to bin zero and pair the four single-coordinate transitions consecutively. If each pair changes its own axis twice, the two anchors at bin zero have the same parity coordinatewise. As they differ by at most one in each coordinate, they coincide, contradicting the large transition. Therefore at least one pair changes different axes. Its two bin preimages lie in two faces on different axes of a shared box, whose union has size \(3B/4\). Adding at most \(B\) for the other pair and \(B/4\) for bin zero gives \(2B\). The different-axis case only arises when \(n\ge2\). [Cyclic anchor bound](OneCoordinateAnchors.lean)

For equality take \(\{0,1,2,3\}\times\{0,1\}^{n-1}\). The two first-coordinate blocks \(\{0,1\}\) and \(\{2,3\}\) each define a clique of size \(2^n\). Map them to antipodes \(0,1/2\). Every original nonedge crosses the blocks and has output distance \(1/2\). This works also at \(n=1\). Deleting one label per input coordinate by itself allows \(4^n\) words, and the resulting full four-label box cannot have a one-output chart when \(n\ge2\). Restricting the output to the five equally spaced native positions is more severe. Their maximum distance is \(2/5\), so the entire domain would have to be a clique and could have at most \(2^n\) words. [Attaining construction](OneCoordinateLower.lean)

## Independent worked map

For \(n=1\), restrict the source to \(\{0,1,2,3\}\) and send the four labels in order to \(0,0,9/20,1/2\). The three source nonedges \(02,03,13\) have circular distances \(9/20,1/2,1/2\), all strictly above \(8/20\). The remaining pairs \(01,12,23\) are source edges and have distances \(0,9/20,1/20\), respectively. This example attains four words with three image points. It exhibits a permitted collision and a permitted separation of a confusable pair. Further restriction preserves the pair check, while restoring the fifth label makes a one-coordinate chart impossible by the five-step argument.

## Scope of the public claim

The verified theorem concerns exactly one output coordinate and arbitrary
finite induced domains. Separation in a joint chart may occur in different
coordinates for different pairs. The one-output estimate supplies no
asymptotic left-continuity result, which remains an open question.
[Original Problem 7.1](https://arxiv.org/html/2404.16763v2#S7)
