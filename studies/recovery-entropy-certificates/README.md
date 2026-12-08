# One submodular inequality for recoverable information

The folded 5-cube has a certificate in which one set costs nine units, and a second set costs at most one unit beyond its intersection with the first. Their union recovers every vertex. The upper bound of ten matches a known binary code. The general rule below improves the documented vertex-cover upper bounds on four other graphs. [Folded 5-cube proof](https://github.com/skishore23/emergent-discoveries/pull/10) · [Known folded-cube codes](https://arxiv.org/abs/2110.02378)

## The certificate rule

Write $X\leadsto Y$ if every vertex in $Y$ is known from $X$ in a parallel recovery step. For a finite undirected graph, the step adds exactly the isolated vertices of the still-unknown induced graph. Removing those isolates leaves all other degrees unchanged, so another round cannot add a vertex. The Lean statement proves the parallel idempotence assertion for every symmetric neighborhood relation.

Let $p$ be an involutive automorphism of the finite recovery system. Choose a seed set $S$, a paid set $T$, and sets $A,B$ with

$$
S\leadsto A,\qquad A\cup B\leadsto V,\qquad
(A\cap B)\cup T\leadsto p(B).
$$

Average a valid polymatroid $h$ with its pullback by $p$, giving $g$ with the same full-set value. The seed and conditional paid bounds give $g(A)\le |S|$ and $g(B)\le g(A\cap B)+|T|$. Submodularity across $A,B$ gives $h(V)\le |S|+|T|$. The underlying inequality also works for any finite automorphism group after averaging over that group. The formal theorem constructs the average for an involution.

With unit singleton capacities, the best seed budget for fixed $A$ is a minimum vertex cover of the edges incident to $A$. For the conditional budget, first remove $A\cap B$ and cover the remaining edges incident to $p(B)\setminus(A\cap B)$. These identities reduce witness discovery to conventional discrete optimization. The full Shannon program gives at least as strong an upper bound because the certificate uses only its constraints. This is a way to find and explain a sparse certificate inside that program. [Entropy of closure operators](https://arxiv.org/abs/1307.6059) · [Entropy inequalities for closure lattices](https://doi.org/10.3390/e20100784) · [Minimal Shannon inequalities under dependencies](https://arxiv.org/abs/1706.03513)

## Native consequences

| Graph | Verified achievable storage | Ordinary vertex-cover upper | Certified upper |
| --- | ---: | ---: | ---: |
| Antipodal folded 7-cube | 36 | 42 | **38** |
| Antipodal folded 9-cube | 136 | 163 | **146** |
| Hoffman–Singleton | 29 | 35 | **34** |
| Gewirtz | 36 | 40 | **39** |

The achievable folded-cube values are from Barg–Zémor. The earlier strongly regular bounds are from Cameron, Dang and Riis. The Lean source encodes the folded cubes by XOR with the coordinate generators and their total XOR, Hoffman–Singleton by Conway's pentagon and pentagram construction, and Gewirtz by the archival adjacency matrix. [Folded-cube codes](https://arxiv.org/abs/2110.02378) · [Folded-cube independence numbers](https://mathworld.wolfram.com/FoldedCubeGraph.html) · [Strongly regular comparison bounds](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i1p48) · [Gewirtz native data](https://www.math.mun.ca/distanceregular/graphs/gewirtz.html)

If a storage code is uniform over its codewords, its normalized joint entropy is the logarithm of the code size in alphabet units. Its local recovery maps also give a guessing strategy. For index coding, fix a broadcast and consider its fiber. That fiber is locally recoverable, so an $n$-vertex storage upper bound of $u$ gives a broadcast lower bound of $n-u$. For a fitting matrix with $d\times d$ identity diagonal blocks, normalized projection dimensions of its kernel give a valid polymatroid over any field. The same upper bound gives normalized fitting rank at least $n-u$. These reductions transfer upper bounds to the original coding and rank semantics. The quoted lower witnesses leave gaps on the four new targets.

The integer-valued one-cross rule cannot be sharp at the exact value $5/2$ on $C_5$; adding two Shannon inequalities can be sharp there. This differs from the graph $R^-$ of Baber and coauthors, where the full Shannon relaxation has value $114/17$ and a later non-Shannon argument gives the strictly smaller upper bound $1847/276$. [Cycle index coding](https://arxiv.org/abs/1004.1379) · [Shannon gap on $R^-$](https://arxiv.org/abs/1410.8349) · [Copy-lemma improvement](https://arxiv.org/abs/2310.09232)

[Exact witness replay](replay.py) checks all four native certificates using the Python standard library. A separate [odd folded-cube proof draft](../../conjectures/odd-folded-cube-storage/README.md) explains the family behind the two stronger folded-cube bounds. It includes the scope of its formal and computational checks.

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic

namespace RecoveryEntropy

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every newly known vertex can recover using only the originally known set. -/
def Recoverable (N : V → Finset V) (known target : Finset V) : Prop :=
  ∀ v ∈ target, v ∈ known ∨ N v ⊆ known

def Valid (N : V → Finset V) (h : Finset V → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ v, h {v} ≤ 1) ∧
  (∀ S T : Finset V, S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Finset V, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) ∧
  (∀ v, h (insert v (N v)) = h (N v))

def InvolutionBound : Prop :=
  ∀ (N : V → Finset V) (p : Equiv.Perm V),
    (∀ v, p (p v) = v) →
    (∀ v, (N v).map p.toEmbedding = N (p v)) →
    ∀ (h : Finset V → ℝ) (S T A B : Finset V),
      Valid N h →
      Recoverable N S A →
      Recoverable N (A ∪ B) Finset.univ →
      Recoverable N ((A ∩ B) ∪ T) (B.map p.toEmbedding) →
      h Finset.univ ≤ (S.card : ℝ) + (T.card : ℝ)

/-- In an undirected neighborhood relation, parallel recovery is idempotent. -/
def ParallelIdempotence : Prop :=
  ∀ (N : V → Finset V), (∀ v w, w ∈ N v ↔ v ∈ N w) →
    ∀ S U T, Recoverable N S U → Recoverable N U T → Recoverable N S T


def maskSet (size mask : Nat) : Finset (Fin size) :=
  Finset.univ.filter fun v => mask.testBit v.val

/-- Antipodal quotient of the seven-cube in six-bit coordinates. -/
def foldedSevenNeighbors (u : Fin 64) : Finset (Fin 64) :=
  Finset.univ.filter fun v =>
    (u.val ^^^ v.val) ∈ ([1, 2, 4, 8, 16, 32, 63] : List Nat)

/-- Antipodal quotient of the nine-cube in eight-bit coordinates. -/
def foldedNineNeighbors (u : Fin 256) : Finset (Fin 256) :=
  Finset.univ.filter fun v =>
    (u.val ^^^ v.val) ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 255] : List Nat)

/-- Conway's two families of five-cycles, with cross edges indexed by j + ik. -/
def conwayAdjacent (u v : Fin 50) : Prop :=
  let x := min u.val v.val
  let y := max u.val v.val
  let j := x % 5
  let k := y % 5
  if y < 25 then
    x / 5 = y / 5 ∧ ((k + 5 - j) % 5 = 1 ∨ (k + 5 - j) % 5 = 4)
  else if 25 ≤ x then
    x / 5 = y / 5 ∧ ((k + 5 - j) % 5 = 2 ∨ (k + 5 - j) % 5 = 3)
  else
    k = (j + (x / 5) * ((y - 25) / 5)) % 5

instance (u v : Fin 50) : Decidable (conwayAdjacent u v) := by
  unfold conwayAdjacent
  infer_instance

def hoffmanSingletonNeighbors (u : Fin 50) : Finset (Fin 50) :=
  Finset.univ.filter (conwayAdjacent u)

/-- Rows from the DistanceRegular.org Gewirtz adjacency matrix.
Bit v of row u records adjacency u–v in the source's zero-based order. -/
def gewirtzRows : Array Nat := #[
  18019417245944896, 1407390192764544, 2340052812268544, 4262755095040,
  10172685344604160, 721423512371520, 387311565160481, 2815643662680066,
  19141673493734432, 18137544970469386, 9607532637065479, 2271597197025281,
  444203235410952, 317243474348288, 10696066320304200, 18577430067421212,
  1127146522935301, 3377700224929856, 18049621672677504, 642117227589632,
  9013813504582304, 284224108363828, 18035289272877264, 145273179365382,
  2256275205800704, 744124187648, 572880465297921, 4576239344288000,
  31525609711208450, 70532020050320, 985437464234512, 2251851488034875,
  84662429190178, 4646571052466242, 22808271925559300, 45053874176008192,
  9315200100499585, 36064050957844520, 13229841449420, 5840605802406025,
  16044078038843656, 36037601843481608, 40532675845427217, 1304385930395648,
  5629602617629220, 6764332973303376, 45036550996099652, 29282753098813472,
  36029983505788994, 40532397787759776, 36055735054057746, 36205820555430020,
  621799997964288, 212309092877328, 36169551960113921, 22313660772777984
]

def gewirtzNeighbors (u : Fin 56) : Finset (Fin 56) :=
  maskSet 56 gewirtzRows[u.val]!

def NativeBounds : Prop :=
  (∀ h, Valid foldedSevenNeighbors h → h Finset.univ ≤ 38) ∧
  (∀ h, Valid foldedNineNeighbors h → h Finset.univ ≤ 146) ∧
  (∀ h, Valid hoffmanSingletonNeighbors h → h Finset.univ ≤ 34) ∧
  (∀ h, Valid gewirtzNeighbors h → h Finset.univ ≤ 39)


/-- One recovery inequality for any finite system with a preserving involution,
parallel closure for symmetric neighborhoods, and four native upper bounds. -/
def statement : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W], InvolutionBound (V := W)) ∧
  (∀ (W : Type) [DecidableEq W], ParallelIdempotence (V := W)) ∧
  NativeBounds

end RecoveryEntropy
```

[Independent scope and significance review](../../formal/reviews/recovery-entropy-certificates.json)

<!-- END LEAN CLAIM -->
