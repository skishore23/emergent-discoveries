# Ten units of recoverable storage on the folded 5-cube

The folded 5-cube has sixteen vertices identified with four-bit words. Each vertex can be recovered from its five neighbors, obtained by XOR with $1,2,4,8,15$. At most ten units of entropy can be stored if each vertex stores at most one. The upper bound holds for every real-valued polymatroid satisfying these recovery equations. The binary code with parity check $I+A$, where $A$ is adjacency, attains ten and was already known. [Barg–Zémor, Section 3.1](https://arxiv.org/abs/2110.02378)

For one explicit recovery step, take the set of vertices $\{1,2,5,6,7,9,10,11,12\}$. Vertex 3 has neighbors $\{2,1,7,11,12\}$, all present in this set. Adding vertex 3 therefore does not increase entropy. The resulting ten-vertex set costs at most nine units. The proof pairs it with a second set whose cost beyond their intersection is at most one unit. Omitting the recovery condition invalidates the bound, as the set function $h(S)=|S|$ then allows sixteen units.

## The two-set proof

A subset mask has bit $v$ set precisely when vertex $v$ is present. Average $h$ with its pullback under translation by 15. This automorphism is an involution and fixes the full vertex set, so averaging preserves validity and the objective. Call the averaged function $g$. If $N(v)\subseteq S$, monotonicity, submodularity, and $g(N(v)\cup\{v\})=g(N(v))$ give $g(S\cup\{v\})=g(S)$.

Choose $A=7918$, $B=40952$, $K=A\cap B=7912$, and $U=A\cup B=40958$, in mask notation. The worked step shows $g(A)\le9$. From $K$, pay at most one unit to insert vertex 0. Insert vertices 4 and 8 by recovery. The result has mask 8185, the translate of $B$ by 15, so $g(B)\le g(K)+1$. From $U$, recover vertices 13, 14 and 0 to reach all vertices. Submodularity gives $g(V)+g(K)\le g(A)+g(B)$, hence $h(V)=g(V)\le10$. [Exact finite replay](replay.py)

## Consequences and scope

- For a storage code on a finite alphabet, take a uniformly random codeword and measure entropy in alphabet symbols. The bound gives at most $q^{10}$ codewords over an alphabet of size $q$. The known binary code has $2^{10}$ codewords, so the normalized storage optimum over alphabets is ten. The same proof bounds the asymptotic guessing number by ten, attained by the binary strategy. The earlier published interval was ten to eleven. [Guessing games on triangle-free graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i1p48)
- Given an index code with neighbor side information, fixing its broadcast value leaves a locally recoverable set of source words. Each such fiber has at most $q^{10}$ elements. Thus at least $q^6$ broadcasts are needed for $q^{16}$ independent inputs. Six binary parity checks suffice, so the asymptotic broadcast rate is six. This lower bound allows nonlinear encoding.
- For a block fitting matrix with diagonal $I_d$ and zeros at nonedges, take the dimension of each coordinate projection of its kernel, divided by $d$. These dimensions are the ranks of spans of coordinate functionals on the kernel, and give a valid polymatroid over any field. Thus every fitting matrix has rank at least $6d$; in particular a width-three fit must have rank at least 18. The scalar $I-A$ has rank six in characteristic other than two, by the Walsh eigenvalues $-4,0,4$. In characteristic two, the known binary witness gives rank six over every extension. The fractional Haemers invariant is therefore six over every field. [Fractional Haemers definitions](https://arxiv.org/abs/1802.00476)

The formally stated theorem is the upper bound for Shannon-valid set functions. The short reductions above explain its coding consequences. The argument does not determine the graph's zero-error Shannon capacity. The computational development used the standard Shannon linear program to find a tight certificate, then reduced it to the displayed overlap. We make no priority claim.

    python3 studies/folded-cube-storage/replay.py

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic

namespace FoldedCubeStorage

abbrev Vertex := Fin 16
abbrev Subset := Finset Vertex

/-- The five generators of the folded 5-cube in four-bit coordinates. -/
def adjacent (v w : Vertex) : Prop :=
  v.val ^^^ w.val ∈ ([1, 2, 4, 8, 15] : List Nat)

instance (v w : Vertex) : Decidable (adjacent v w) :=
  inferInstanceAs (Decidable (v.val ^^^ w.val ∈ ([1, 2, 4, 8, 15] : List Nat)))

def neighbors (v : Vertex) : Subset :=
  Finset.univ.filter (adjacent v)

def ShannonValid (h : Subset → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ v, h {v} ≤ 1) ∧
  (∀ S T : Subset, S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Subset, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) ∧
  (∀ v, h (insert v (neighbors v)) = h (neighbors v))

/-- Each vertex stores one normalized unit at most and is recovered from its
actual five neighbors. The total entropy of the sixteen vertices is at most ten. -/
def statement : Prop :=
  ∀ h : Subset → ℝ, ShannonValid h → h Finset.univ ≤ 10

end FoldedCubeStorage
```

[Independent scope and significance review](../../formal/reviews/folded-cube-storage.json)

<!-- END LEAN CLAIM -->
