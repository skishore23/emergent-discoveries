# Fibonacci bounds for binary-tree forcing and terminal cuts

Two trees share 16 named terminals arranged in four perfect four-leaf branches, A through D. One tree pairs A with B and the other pairs A with C. A terminal-cut query gives a subset and asks how many edges must be deleted to separate it from the remaining terminals. Every query with at most five terminals gives the same answer on both trees. An internal research agent found the subset `{0,1,2,4,5,6}`, which requires three deletions in the first tree and four in the second. The ordinary solver received each whole tree and computed its minimum cut from scratch. The witness generator used the least-cost assignments at the branch roots, then reconstructed original edge deletions. A standalone max-flow verifier confirmed optimality and checked both deletion lists. [Witness packets](expected/witnesses.json) · [Independent flow results](expected/independent-cut-check.json)

## Statements

Let $T$ be a rooted full binary tree with $n$ leaves and unit edge costs. Given binary leaf labels, minimize the number of edges with different endpoint labels. Let $a(T)$ be the minimum number of 1-labelled leaves needed to make 1 the unique optimal root state. Let $b(T)$ be the minimum needed to include 1 among the optimal root states.

Write $F_0=0$, $F_1=1$, and $F_{j+2}=F_{j+1}+F_j$. Define $A$ and $B$ on $[1,\infty)$ as polygonal interpolants whose values at $2^k$ are $F_{k+2}$ and $F_{k+1}$, respectively. Then $a(T)\le A(n)$ and $b(T)\le B(n)$. At $n=2^k$, equality for $a(T)$ holds exactly when $T$ is perfect. The function $A$ is the least concave majorant of the maximum of $a(T)$ over shapes at each integer size.

Now let two unrooted unit-edge trees differ by a nearest-neighbor interchange of four common branches, each with $2^k$ leaves. Compare the smallest terminal subsets whose cut values distinguish the trees. The largest possible size of such a smallest subset is $2F_{k+2}$. Four perfect branches attain it.

## Proof

### Forcing a branch root

Suppose a subtree has conditional optimal costs $c_0,c_1$ for root labels 0 and 1. Joining it to a parent of label $s$ by a unit edge contributes $\min(c_s,1+c_{1-s})$. This equals $\min(c_0,c_1)$ plus one if $s$ is excluded from the optimal root-state set. Finite costs are integers, and the formula permits the forbidden state of a fixed leaf to have infinite cost. Thus each subtree contributes a constant and a penalty for an excluded state.

At a binary parent the two optimal child sets combine by intersection if the intersection is nonempty and by union otherwise. To force parent state 1, one child must force 1 and the other must allow 1. To allow parent state 1, either a child forces 1 or both children allow 1. In the first case of the latter condition the other child can use all zeros, because opposite singleton states tie at the parent. Consequently the exact recurrences for the parent are

$$a=\min(a_1+b_2,a_2+b_1),\qquad b=\min(a_1,a_2,b_1+b_2).$$

A single leaf has $a=b=1$. The recurrence lifts a minimum count to a named set of leaves by taking the child witnesses from a minimizing choice. All other leaves receive 0.

### Bounds and equality

Let $C=A+B$. The Fibonacci recurrence gives $A(n)=C(n/2)$ and $B(n)=A(n/2)$ for real $n\ge 2$, because the identities hold at powers of two and both sides interpolate linearly. The slopes of $A$ and $C$ on $[2^k,2^{k+1}]$ are $F_{k+1}/2^k$ and $F_{k+2}/2^k$. They are nonincreasing, and $C$ has a strict slope decrease at every breakpoint from four onward. The function $A$ is increasing.

Induct on leaf count. For child sizes $u,v$, take the average of the two choices for $a$. By induction and concavity,

$$a\le \frac{a_1+b_1+a_2+b_2}{2}\le \frac{C(u)+C(v)}{2}\le C((u+v)/2)=A(n).$$

The recurrence for $b$ gives $b\le A(\min(u,v))\le B(n)$. Perfect children of the same size attain both Fibonacci values at the parent, since the exact recurrence there reduces to $a=a_1+b_1$ and $b=a_1$. This also follows from the known perfect-tree formula. Each power-of-two breakpoint is therefore tight. Any concave majorant lies above the line joining consecutive tight points, which proves the least-majorant statement.

At a power of two $n\ge8$, unequal child sizes straddle a strict slope decrease of $C$ at $n/2$, so the concavity inequality is strict. With equal child sizes, equality requires both children to attain their strict bounds. Induction gives perfect children. At four leaves, the $1+3$ split gives $a\le 1+b_3\le 2$, since $B(3)=3/2$. The $2+2$ split is perfect. At sizes one and two there is only one shape.

### Returning to terminal cuts

A labelled extension gives a separating cut by deleting its disagreement edges. Conversely a separating cut lets every connected component receive a constant label consistent with its terminals. Thus binary parsimony scores equal minimum terminal deletion counts.

Contract each branch to its optimal root-state set plus its additive minimum cost. If the four sets admit a common state, the middle of either resolution adds zero. If at most three are singletons and they disagree, a common internal label contradicts at most one singleton, so either resolution adds one. Four singletons in a 3:1 pattern also add one on either resolution. In a 2:2 pattern a single deletion suffices exactly when the internal edge groups the two pairs. Otherwise two deletions suffice and one cannot. This is the published local interchange rule. [Proposition 1](https://link.springer.com/article/10.1007/s00026-024-00725-y)

For resolutions AB|CD and AC|BD, the smallest distinguishing shore has size $\min(a_A+a_B,a_C+a_D,a_A+a_C,a_B+a_D)$. By complement symmetry, mark the smaller shore 1. The local rule requires exactly one of those pairs to force 1, giving the lower bound. Conversely, take minimum strict witnesses on a minimizing pair and use all zeros on the other branches. The lower bound also applies to the complement, proving equality. If all branches have $2^k$ leaves, each pair costs at most $2F_{k+2}$ and perfect branches attain that value on every pair.

## Prior work and scope

| Closest result | What it already establishes |
| --- | --- |
| [Steel and Charleston, Theorem 2](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/five_surprising.pdf) | The Fibonacci forcing values for perfect trees |
| [Herbst and Fischer, recurrence (1) and discussion](https://arxiv.org/pdf/1702.01436) | The root-state minimization recurrence and the stated upper bound over shapes at powers of two |
| [On the Correctness of Maximum Parsimony, Proposition 1](https://link.springer.com/article/10.1007/s00026-024-00725-y) | The fixed-pair local interchange rule |

The contribution here is the all-size least concave envelope, the equality characterization at powers of two, and its application to the exact interchange extremum. A targeted search under parsimony root forcing, Fibonacci bounds across shapes, concave envelopes, and minimum-support interchange witnesses found no matching statement or proof in the sources examined. This is a literature finding open to correction. The first candidate, an analogous formula for four stars, was a direct consequence of prior work and was screened out.

The envelope is sharp as a concave bound. It can exceed the exact discrete maximum even after rounding down. With 11 leaves the exact maximum is 5 over all 207 shapes, while $A(11)=49/8$. The research result provides regression cases for terminal-cut compressors or reconstruction methods that only query small shores. The study does not establish a speed advantage, real-data transfer, or adoption. The proof assumes binary states, unit costs, and the named tree families throughout.

An internal research agent generated the candidate and built the witness generator. Codex reviewed the proof and ran distinct flow and shape verifiers. The archived research results are a development check. The proof supports the general statement. This note has not received external peer review.

## Reproduce

Run from the repository root, using Python 3.13 on Linux or macOS. The check uses the standard library and writes replay files to a temporary directory.

```sh
python3.13 -B studies/binary-tree-cuts/verify.py
```

The replay checks all 131,726 branch assignments in its original fixtures, exhausts every subset of the four quartet fixtures, checks ordinary attainable pairs through 64 leaves, and compares exact output with the archived reference. The independent checks use max flow on the original graphs and explicit shape enumeration through 11 leaves. A failed proof step, a smaller valid distinguishing subset, or a prior source proving the same claim would narrow or overturn the corresponding publication claim. [Source and procedure manifest](manifest.json) · [Exhaustive results](expected/results.json)
