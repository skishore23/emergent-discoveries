# Exact binary-tree forcing by pairing leaves

In an 11-leaf binary tree, marking leaves `{4,5,6,7,8}` makes an optimal labeling with root 1 cost two disagreeing edges. The cheapest labeling with root 0 costs three. The published concave bound only gave an integer upper bound of six. An internal research agent found a reduction proving that five is the exact worst-case number at 11 leaves. It also produced the named tree and the five-leaf witness. The ordinary solver enumerates attainable pairs of root forcing counts. The new representation first reduces to paired leaves and then constructs a tree from the least leaf count needed to meet a pair of forcing demands. The independent checker verifies both the cost comparison and the minimal support on the original tree. [11-leaf witness](demo-11.json) · [Previous bound](../binary-tree-cuts/README.md)

## Result

On a rooted full binary tree with unit edges, let $a(T)$ be the fewest 1-labelled leaves that make root 1 uniquely optimal under the number of disagreeing edges. Let $b(T)$ be the fewest that permit root 1 in an optimal extension. A cherry is a pair of leaves with the same parent.

For every original tree with $n\ge2$ leaves there is a tree with $2\lfloor n/2\rfloor$ leaves, all in cherries, whose $a$ and $b$ are at least as large. Hence the worst-case strict forcing count is the same at $2m$ and $2m+1$, for $m\ge1$. For every size, an exact threshold recurrence computes the worst-case strict count and reconstructs both an extremal tree and its minimum support. The reduction preserves inequalities between the forcing counts. Its construction may change topology, labels and individual cut answers.

## Proof

The ordinary binary Fitch rule gives the combining map

$$R((a,b),(x,y))=\bigl(\min(a+y,x+b),\,\min(a,x,b+y)\bigr).$$

A leaf has pair $(1,1)$. Each coordinate is monotone in its child counts. Replacing one leaf by a cherry changes that terminal pair to $(2,1)$ and cannot decrease either coordinate. In a tree with all leaves in cherries, replacing a cherry by two cherries changes $(2,1)$ to $(3,2)$ and adds two leaves while preserving the property.

Induct on $n$, beginning with the two-leaf tree. If both children have at least two leaves, replace them by their inductive all-cherry trees and join. For odd $n$ this gives $n-1$ leaves. For even $n$ it gives either $n$ or $n-2$, according to the parity of the two child sizes. In the latter case replace a cherry by two cherries. Monotonicity gives simultaneous domination.

For a root with one leaf child and another child $U$ of at least two leaves, the original pair is $(1+b(U),1)$. Every nonleaf tree has $a\ge b+1$: both mixed sums in the first coordinate of $R$ are at least $1+\min(a,x)$, while the second coordinate is at most $\min(a,x)$. By induction, normalize $U$ to $2\lfloor(n-1)/2\rfloor$ leaves, with inclusive count at least $b(U)$. Its strict count is at least $1+b(U)$ and its inclusive count is at least one. If $n$ is even, add two leaves by the cherry replacement. The result has the required size for either parity. Together with the fact that adding one leaf cannot decrease the maximum, this proves the odd-size equality.

Contract each cherry to one terminal with pair $(2,1)$ to obtain a skeleton. The internal combining map is still $R$. Write $L(p,q)$ for the least number of skeleton terminals needed for $a\ge p$ and $b\ge q$, with integers $p\ge q\ge1$. A single terminal meets $(1,1)$ and $(2,1)$. For any other demand let $t=\max(q,2)$. Allocate $x,y\in\{1,\ldots,p-1\}$ and $z\in\{1,\ldots,t-1\}$. Define the two child demands by

$$
\begin{aligned}
B_l&=\max(p-y,z), & B_r&=\max(p-x,t-z),\\
P_l&=\max(x,q,B_l), & P_r&=\max(y,q,B_r).
\end{aligned}
$$

Taking the minimum of $L(P_l,B_l)+L(P_r,B_r)$ over allocations is exact. Each allocation forces both cross sums to reach $p$, both strict child counts to reach $q$, and the inclusive child sum to reach $q$. Conversely, given any successful pair of children, split each required sum into two positive demands no greater than the corresponding child counts. The splits exist because the child counts are positive and each sum meets its target. These choices appear in the enumeration. Each child demand precedes the parent lexicographically. If $q<p$, its strict demand is smaller than $p$. If $q=p$, its inclusive demand is smaller than $q$. Thus the recurrence terminates.

At size $n\ge2$, find the largest $p$ for which $L(p,1)\le\lfloor n/2\rfloor$. The search terminates because a skeleton of at most $\lfloor n/2\rfloor$ terminals expands to at most $n$ leaves and cannot require more 1 labels than leaves. Recover the skeleton from its minimizing child demands. If needed, add weighted terminals by replacing a weighted terminal by a weighted cherry, which raises $(2,1)$ to $(3,2)$. Expand all weighted terminals into original cherries. For odd $n$, expand one original leaf once more. The maximum and resulting support are exact by the dominance theorem and the fixed-shape recurrence. The one-leaf case directly marks its only leaf.

## Scope, controls, and verification

The earlier literature supplies the root-state recurrence and the perfect-tree case. It leaves other sizes for further study. The cherry domination theorem addresses the maximum over shapes at a given binary leaf count. We found no matching statement in the primary sources checked. Related cherry reductions for maximum parsimony distance concern a different optimization problem on pairs of trees. The inverse threshold table is an exact construction. On the 100-size development batch its setup took about 0.34 seconds while the ordinary Pareto solver took about 0.0011 seconds. Both took about 0.025 seconds for original-tree reconstruction. The contribution is the shape theorem and exact representation. [Herbst and Fischer, equation (1) and discussion](https://arxiv.org/pdf/1702.01436) · [Steel and Charleston, Theorem 2](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/five_surprising.pdf) · [Cherry reduction for parsimony distance](https://doi.org/10.1016/j.jcss.2023.103477)

The theorem requires the original leaf pair $(1,1)$. After one contraction, the weighted base $(2,1)$ has strict maxima 3 and 4 at two and three terminals. Thus repeating the odd-size equality on that weighted skeleton fails. The frozen run checked 7,822 assignments on 48 small shapes, verified 935 dominated pairs, and compared exact maxima and reconstructed trees through 100 leaves. A separate verifier checked all 100 generated witnesses, the conditional costs on their original trees, and independent ordinary maxima. This mathematical artifact has not been externally peer reviewed. It provides exact extremal examples that can serve as tests for binary tree optimization software. [Comparison manifest](manifest.json)

Run from the repository root with Python 3.13. The verifier uses the standard library and checks fresh outputs in a temporary directory.

```sh
python3.13 -B studies/forcing-cherries/verify.py
```
