# Sharp 4/3 rounding and the shared-role product law

Consider a pivot joined to a left owner, a right owner and a shared owner. A valid repair must delete the pivot if any of its three forbidden endpoint pairs survives. When two pivots share the same owner, both use the same keep-or-delete decision and its price is charged once. The checked construction uses one random threshold sample for the whole graph and aims to keep each deletion probability at most 4/3 times its rational path-cover mass. The proof uses finite rational distributions and the original reachability obligations.

## Rounding and exact structure

The path relaxation requires nonnegative owner masses and at least unit total mass on the distinct owners in each walk for s → b, s → t or a → t. The common sample chooses endpoint deletions. A pivot is deleted when a forbidden endpoint pair survives its local event. For arbitrary feasible rational masses, the chain theorem constructs a finite distribution of original cuts and bounds every owner marginal by 4/3 times its mass. Summing the marginal bounds with nonnegative prices gives the same bound on expected cost.

The order-independent law identifies the forbidden supports through three Cartesian products at each pivot. The products pair left ingress with right egress, left ingress with shared egress, and shared ingress with right egress. The three product families give both the exact deletion predicate and the exact path relaxation on the typed family. The theorem permits branching and cycles in these typed incidences. The literal transport constructs words modulo seven with two marked contacts, protects auxiliaries at their stated price, and preserves repair feasibility and the fractional objective in both directions. Distinct appearances of a shared owner retain one identity.

In the original 127-token sharpness example, the independent checker tests all 512 eligible deletion masks. It finds an integer optimum of 2 and verifies a feasible fractional solution of cost 3/2 with a matching three-row dual certificate. This finite witness establishes sharpness for the relaxation on the studied chain family. [Sharpness replay](../../archive/rounding-research/methods37/verify_literal_example.py)

## Exact complexity and a separate integrality-gap boundary

The checked native transport maps weighted tripartite Vertex Cover into exact word-and-phase repair, with polynomial literal size, the stated protected prices and an equal-charge lift in both directions at the original budget cap. Its construction uses ordered adjacent hinge attachments. Subdividing each edge of an ordinary Vertex Cover instance twice gives a tripartite instance and increases the unweighted optimum by one per original edge. The explicit polynomial construction and direct phase verification give NP-completeness of the budget decision and NP-hardness of optimization. The generated Lean proposition states the exact weighted reduction. The complexity conclusion uses the conventional Vertex Cover premise and polynomial construction argument.

The unrestricted literal interaction family has a separate 223-token example with 15 removable owners, integral optimum 1 and fractional optimum 11/15. Independent original-phase checks certify all 32,768 owner choices through their 29 minimal invalid and 144 maximal valid sets. Exact primal and dual checks give the gap 15/11 > 4/3. This refutes a 4/3 bound for that relaxation on arbitrary cyclic interactions. The example adapts the grid of Bérczi, Chandrasekaran, Király and Madan. Their published Linear 3-Cut approximation and gap concern that problem's own model. [Original grid construction](https://karthik.ise.illinois.edu/pubs/linear-3-cut.pdf) · [Reduced native certificate](../../archive/rounding-research/representation/check_reduced_grid.py)

Both exact complexity and integrality gaps refer to their stated problems. A sharp path-relaxation bound does not establish a hardness threshold for other approximation algorithms. Conventional exact graph-width methods remain useful on small-width instances.

## Supporting programs

The rounding program searches a declared piecewise threshold grammar and emits a rational arithmetic certificate. Exact factor recovery infers compatible blocks from native conflict tables. The related comparisons found that conventional exact methods recover the same structures, and the strong controls tied on correctness. Those results, the executable checks and the two unrelated reproduction-only studies are in the [research archive](../../archive/rounding-research/README.md).

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain
import Mathlib.Logic.Equiv.Fin.Basic

namespace StructuralRounding

open scoped BigOperators

variable {V : Type}

inductive Walk (r : V → V → Prop) (keep : V → Prop) : V → V → Prop
  | refl (x) : keep x → Walk r keep x x
  | step {x y z} : keep x → r x y → Walk r keep y z → Walk r keep x z

abbrev FourVertex (n : ℕ) := Fin 4 ⊕ Fin n
abbrev FourArcs (n : ℕ) := FourVertex n → FourVertex n → Prop

def kept {n : ℕ} (D : Finset (Fin n)) : FourVertex n → Prop
  | .inl _ => True
  | .inr x => x ∉ D

/-- The terminal order is source, first inner, second inner, sink. -/
def ThreeRequests {n : ℕ} (G : FourArcs n) (D : Finset (Fin n)) : Prop :=
  (¬ Walk G (kept D) (.inl 0) (.inl 2)) ∧
  (¬ Walk G (kept D) (.inl 0) (.inl 3)) ∧
  (¬ Walk G (kept D) (.inl 1) (.inl 3))

def Requested (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3)

def coreIndex {n : ℕ} : FourVertex n → Option (Fin n)
  | .inl _ => none
  | .inr i => some i

def walkSupport {n : ℕ} (p : List (FourVertex n)) : Finset (Fin n) :=
  (p.filterMap coreIndex).toFinset

def ForbiddenSupport {n : ℕ} (G : FourArcs n) (S : Finset (Fin n)) : Prop :=
  ∃ (a b : Fin 4) (p : List (FourVertex n)), Requested a b ∧
    List.IsChain G (.inl a :: (p ++ [.inl b])) ∧ S = walkSupport p

def OrdinaryPathLP {n : ℕ} (G : FourArcs n) (x : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ S : Finset (Fin n), ForbiddenSupport G S → 1 ≤ ∑ i ∈ S, x i

def massCost {n : ℕ} (p x : Fin n → ℚ) : ℚ := ∑ i, p i * x i

abbrev ChainCore (l k r : ℕ) :=
  Fin l ⊕ (Fin (k+1) ⊕ (Fin k ⊕ Fin r))

structure Attachments (l k r : ℕ) where
  enter : Fin l → Fin (k+1) → Prop
  exitTo : Fin (k+1) → Fin r → Prop
  intoHinge : Fin (k+1) → Fin k → Prop
  outOfHinge : Fin k → Fin (k+1) → Prop

def LocalForward {l k r : ℕ} (A : Attachments l k r) : Prop :=
  (∀ i j, A.intoHinge i j → j.val = i.val ∨ j.val = i.val+1) ∧
  (∀ j i, A.outOfHinge j i → i.val = j.val+1 ∨ i.val = j.val+2)

def chainArc {l k r : ℕ} (A : Attachments l k r) :
    (Fin 4 ⊕ ChainCore l k r) → (Fin 4 ⊕ ChainCore l k r) → Prop
  | .inl i, .inr (.inl _) => i = 0
  | .inl i, .inr (.inr (.inr (.inl _))) => i = 1
  | .inr (.inr (.inr (.inl _))), .inl i => i = 2
  | .inr (.inr (.inr (.inr _))), .inl i => i = 3
  | .inr (.inl x), .inr (.inr (.inl p)) => A.enter x p
  | .inr (.inr (.inl p)), .inr (.inr (.inr (.inr y))) => A.exitTo p y
  | .inr (.inr (.inl p)), .inr (.inr (.inr (.inl h))) => A.intoHinge p h
  | .inr (.inr (.inr (.inl h))), .inr (.inr (.inl p)) => A.outOfHinge h p
  | _, _ => False

def sourceGraph {l k r n : ℕ} (A : Attachments l k r)
    (enc : ChainCore l k r ≃ Fin n) : FourArcs n :=
  fun x y => chainArc A (x.map id enc.symm) (y.map id enc.symm)

abbrev left (i : Fin l) : ChainCore l k r := .inl i
abbrev pivot (i : Fin (k+1)) : ChainCore l k r := .inr (.inl i)
abbrev hinge (i : Fin k) : ChainCore l k r := .inr (.inr (.inl i))
abbrev right (i : Fin r) : ChainCore l k r := .inr (.inr (.inr i))

inductive Triple (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n) :
    Finset (Fin n) → Prop
  | lr (x p y) : A.enter x p → A.exitTo p y →
      Triple A enc {enc (left x),enc (pivot p),enc (right y)}
  | lh (x p h) : A.enter x p → A.intoHinge p h →
      Triple A enc {enc (left x),enc (pivot p),enc (hinge h)}
  | hr (h p y) : A.outOfHinge h p → A.exitTo p y →
      Triple A enc {enc (hinge h),enc (pivot p),enc (right y)}

def RationalCutDistribution {n : ℕ} (G : FourArcs n) (x : Fin n → ℚ) : Prop :=
  ∃ (k : ℕ) (D : Fin k → Finset (Fin n)) (weight : Fin k → ℚ),
    (∀ j, 0 ≤ weight j) ∧ (∑ j, weight j) = 1 ∧
    (∀ j, ThreeRequests G (D j)) ∧
    ∀ i, (∑ j ∈ Finset.univ.filter (fun j => i ∈ D j), weight j) ≤ (4 / 3 : ℚ) * x i

def RationalChainFourThirds : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n),
    LocalForward A →
    ∀ x : Fin n → ℚ, OrdinaryPathLP (sourceGraph A enc) x →
      RationalCutDistribution (sourceGraph A enc) x

def TypedProductLaw : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n),
    let G := sourceGraph A enc
    (∀ D : Finset (Fin n), ThreeRequests G D ↔
      ∀ S, Triple A enc S → ∃ i ∈ S, i ∈ D) ∧
    (∀ x : Fin n → ℚ, OrdinaryPathLP G x ↔
      (∀ i, 0 ≤ x i) ∧ ∀ S, Triple A enc S → 1 ≤ ∑ i ∈ S, x i) ∧
    (∀ x : Fin n → ℚ, OrdinaryPathLP G x → RationalCutDistribution G x)

def near (a b : Fin 7) : Prop :=
  (a.val + 7 - b.val) % 7 < 2 ∨ (b.val + 7 - a.val) % 7 < 2

abbrev Word (d : ℕ) := Fin (d + 1) → Fin 7

def shift {d : ℕ} (w : Word d) (s : Fin 3) : Word d :=
  Fin.cons ⟨((w 0).val + s.val) % 7, Nat.mod_lt _ (by decide)⟩
    (fun k => w k.succ)

def apart {d : ℕ} (a b : Word d) : Prop := ∃ k, ¬ near (a k) (b k)

def repaired {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (f : Fin N → Option (Fin 3)) : Prop :=
  (∀ i s, f i = some s → apart (shift (w i) s) q) ∧
  (∀ i j, i ≠ j → ∀ s t, f i = some s → f j = some t →
    apart (shift (w i) s) (shift (w j) t))

def keptOn {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Option (Fin 3)) : Prop :=
  ∀ i ∈ S, ∃ s, f i = some s

def fracNativeCover {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (z : Fin N → ℚ) : Prop :=
  (∀ i, 0 ≤ z i) ∧
  ∀ S : Finset (Fin N), (¬ ∃ f, repaired w q f ∧ keptOn S f) →
    1 ≤ ∑ i ∈ S, z i

def transNear {n d : ℕ} (w : Fin n → Word d) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k : Fin d, near (w i k.succ) (w j k.succ)

def directedGap {n d : ℕ} (k : ℕ) (w : Fin n → Word d) (i j : Fin n) : Prop :=
  transNear w i j ∧ ((w j 0).val + 7 - (w i 0).val) % 7 = k

def projected {N d : ℕ} (w : Fin N → Word d) (x y : Fin N) : Prop :=
  directedGap 2 w x y ∨ directedGap 3 w x y

def literalGuard {N d : ℕ} (w : Fin N → Word d) (q : Word d) (s t : Fin N) : Prop :=
  s ≠ t ∧ (∀ i j, i ≠ j → apart (w i) (w j)) ∧
  (∀ x a, q ≠ shift (w x) a) ∧
  (∀ a, apart (shift (w s) a) q ↔ a = 2) ∧
  (∀ a, apart (shift (w t) a) q ↔ a = 0) ∧
  (∀ x, x ≠ s → x ≠ t → ∀ a, apart (shift (w x) a) q)

def discardPrice {N : ℕ} (p : Fin N → ℚ) (D : Finset (Fin N)) : ℚ :=
  ∑ x ∈ D, p x

def ExactRepair {N d : ℕ} (w : Fin N → Word d) (q : Word d) (D : Finset (Fin N)) : Prop :=
  ∃ f, repaired w q f ∧ ∀ x, f x = none ↔ x ∈ D

def RepairWithin {N d : ℕ} (w : Fin N → Word d) (q : Word d) (s t : Fin N)
    (p : Fin N → ℚ) (budget : ℚ) : Prop :=
  ∃ D : Finset (Fin N), s ∉ D ∧ t ∉ D ∧
    discardPrice p D ≤ budget ∧ ExactRepair w q D

/-- The original separated two-mark guard without its projected-rank conjunct. -/
def SeparatedTwoMarkGuard {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (s t u a b z : Fin N) : Prop :=
  ([s,t,u,a,b,z] : List (Fin N)).Nodup ∧ literalGuard w q s t ∧
    ∀ x y, directedGap 3 w x y ↔ (x = u ∧ y = a) ∨ (x = b ∧ y = z)

def SeparatedTwoMarkDag {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (s t u a b z : Fin N) : Prop :=
  ([s,t,u,a,b,z] : List (Fin N)).Nodup ∧ literalGuard w q s t ∧
  (∀ x y, directedGap 3 w x y ↔ (x = u ∧ y = a) ∨ (x = b ∧ y = z)) ∧
  (∃ rank : Fin N → ℕ, ∀ x y, projected w x y → rank x < rank y)

abbrev CoverVertex (l h r : ℕ) := Fin l ⊕ (Fin h ⊕ Fin r)

def ownerCost {l h r : ℕ} (w : CoverVertex l h r → ℚ) (C : Finset (CoverVertex l h r)) : ℚ :=
  ∑ v ∈ C, w v

structure TripartiteIncidence (l h r : ℕ) where
  lh : Fin l → Fin h → Bool
  hr : Fin h → Fin r → Bool
  lr : Fin l → Fin r → Bool

def TripartiteCover {l h r : ℕ} (E : TripartiteIncidence l h r)
    (C : Finset (CoverVertex l h r)) : Prop :=
  (∀ i j, E.lh i j = true → .inl i ∈ C ∨ .inr (.inl j) ∈ C) ∧
  (∀ j v, E.hr j v = true → .inr (.inl j) ∈ C ∨ .inr (.inr v) ∈ C) ∧
  (∀ i v, E.lr i v = true → .inl i ∈ C ∨ .inr (.inr v) ∈ C)

def incidenceCount {l h r : ℕ} (E : TripartiteIncidence l h r) : ℕ :=
  (Finset.univ.filter (fun e : Fin l × Fin h => E.lh e.1 e.2 = true)).card +
  (Finset.univ.filter (fun e : Fin h × Fin r => E.hr e.1 e.2 = true)).card +
  (Finset.univ.filter (fun e : Fin l × Fin r => E.lr e.1 e.2 = true)).card

/-- The same rational path relaxation and exact owner's charge survive
literal realization of any typed attachment graph, even when it has cycles. -/
def LiteralProductTransport : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n)
    (p : Fin n → ℚ), (∀ i, 0 ≤ p i) →
    let G := sourceGraph A enc
    ∃ (N : ℕ) (w : Fin N → Word (N*N+1)) (q : Word (N*N+1))
      (s t u a b z : Fin N) (c : Fin n ↪ Fin N) (price : Fin N → ℚ),
      let cap := discardPrice p Finset.univ
      SeparatedTwoMarkGuard w q s t u a b z ∧
      (∀ i, price (c i) = p i) ∧
      (∀ i, (∀ j, c j ≠ i) → price i = cap+1) ∧
      (∀ D : Finset (Fin n),
        s ∉ D.map c ∧ t ∉ D.map c ∧
        (ExactRepair w q (D.map c) ↔ ThreeRequests G D) ∧
        discardPrice price (D.map c) = discardPrice p D) ∧
      (∀ F : Finset (Fin N), s ∉ F → t ∉ F → discardPrice price F ≤ cap →
        ExactRepair w q F → ∃ D, ThreeRequests G D ∧ F = D.map c ∧
          discardPrice price F = discardPrice p D) ∧
      (∀ budget : ℚ, RepairWithin w q s t price budget ↔
        ∃ D, ThreeRequests G D ∧ discardPrice p D ≤ budget) ∧
      (∀ budget : ℚ, (∃ x, OrdinaryPathLP G x ∧ massCost p x ≤ budget) ↔
        ∃ y, fracNativeCover w q y ∧ massCost price y ≤ budget)

/-- The weighted tripartite cover reduction in the original literal problem.
Complexity classes are discussed separately from this exact transport. -/
def LiteralCoverTransport : Prop :=
  ∀ (l h r : ℕ) (E : TripartiteIncidence l h r)
    (w : CoverVertex l h r → ℚ), (∀ v, 0 ≤ w v) →
    let U := ownerCost w Finset.univ
    let N := 15 + 20*l + 26*h + 6*r + 6*incidenceCount E
    ∃ (words : Fin N → Word (N*N+1)) (q : Word (N*N+1)) (s t u a b z : Fin N)
      (f : CoverVertex l h r ↪ Fin N) (price : Fin N → ℚ),
      SeparatedTwoMarkDag words q s t u a b z ∧
      (∀ v, price (f v) = w v) ∧
      (∀ x, 0 ≤ price x) ∧ ((∀ v, 0 < w v) → ∀ x, 0 < price x) ∧
      (∀ x, (∀ v, x ≠ f v) → U < price x) ∧
      (∀ C, TripartiteCover E C →
        s ∉ C.map f ∧ t ∉ C.map f ∧ ExactRepair words q (C.map f) ∧
        discardPrice price (C.map f) = ownerCost w C) ∧
      (∀ D, s ∉ D → t ∉ D → discardPrice price D ≤ U → ExactRepair words q D →
        ∃ C, TripartiteCover E C ∧ D = C.map f ∧ discardPrice price D = ownerCost w C) ∧
      (∀ budget : ℚ, budget ≤ U →
        (RepairWithin words q s t price budget ↔
          ∃ C, TripartiteCover E C ∧ ownerCost w C ≤ budget))

def statement : Prop :=
  RationalChainFourThirds ∧ TypedProductLaw ∧ LiteralProductTransport ∧ LiteralCoverTransport

end StructuralRounding
```

[Independent scope and significance review](../../formal/reviews/structural-rounding.json)

<!-- END LEAN CLAIM -->
