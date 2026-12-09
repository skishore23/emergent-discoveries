# Conjecture: Joint singleton recovery and sharp collisions on even cycles

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

On the six-cycle let
$K=\mathbb F_3[\theta]/(\theta^3-\theta-1)$ and encode
$a+b\theta+c\theta^2$ by $a+3b+9c$. Take left and right
labels $(1,3,9)$ each. A sender knows its two local
labels and applies the shared table. At each right vertex the two
ordered edge outputs are $(2,20)$, $(11,7)$ and $(10,21)$.
The receiver knows the table and the edge order. For good rows
the observed symbol $u$ gives the equation $y=u+a u^3$.
The equations compose around the cycle into an affine map on
the first left label with multiplier 13 and intercept 24
in the displayed encoding. Its sole fixed point is 1. Substitution
recovers the other five labels. The literal example replay checks
uniqueness across every row branch condition.

For a prime $t$ let $K$ have size $t^3$ and let $N=t^3-1$.
Every input and output label is a nonzero element of $K$. A row
$a$ is good if $u\mapsto u+a u^t$ is injective on $K$.
A good row outputs the unique inverse image of the right label
under this map. A bad row outputs the product of its two labels.

Let $C_{2\ell}$ be a fixed even cycle with $\ell\ge3$ and
let $b_z$ count the original ordered assignments giving output
$z$. The checked theorem asserts a constant $C_\ell$ such that,
for every prime $t$, at most $C_\ell N^{2\ell}/t$ inputs
belong to nonsingleton fibers and
\[
 \left|\sum_z b_z^2-2N^{2\ell}\right|
 \le C_\ell N^{2\ell}/t.
\]
The same shared family achieves a singleton fraction tending to
one and the sharp leading second-moment constant two on these
native alphabets. The comparator is the universal lower collision
bound for all shared tables on an even cycle.
[Finite universal lower bound](https://github.com/skishore23/emergent-discoveries/pull/24)

## Construction and counting

At a right vertex, its two observed good edge outputs determine an
affine bijection between the adjacent left labels. Composing these
bijections around a cycle either forces a unique first label, gives
no consistent label, or is the identity. In the identity case each
remaining label is obtained by affine propagation. Parameterizing
the observed ratios makes the identity translation one linear
equation in the free potentials. Counting its parameters gives the
large fibers that supply the extra ordered collisions. A branch
containing a bad row has at most the number of bad roots in a fiber.
A mixed-vertex polynomial bound controls the bad squared norm, and a
pointwise cap on bad fibers at good identity outputs bounds the
cross term.

The universal inequality, the attainable leading constant and the
singleton input fraction describe different properties of the same
original output fibers. Scientific priority awaits external review.
[Classical even-cycle count](https://extremalcombinatorics.com/notes/sec_evenCycles.html) ·
[Term coding and dispersion](https://arxiv.org/html/2602.08110v2#S5)

## Replay

The build requires Lean 4.36.0 and a built Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script checks the
statement pin, builds the proof modules, checks the theorem's axiom
allowlist, separately replays the kernel, and verifies the generated
claim.

```sh
bash formal/replay_lean.sh /path/to/mathlib /path/to/lean-4.36.0/bin
python3 worked_example.py
```

[Exact Lean claim](formal/CLAIM.txt) · [Independent original-semantics review](formal/POST-BUILD-REVIEW.md) · [Clean replay](formal/FULL-REPLAY.log)
