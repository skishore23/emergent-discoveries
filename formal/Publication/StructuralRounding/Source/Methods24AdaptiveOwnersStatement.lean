import Publication.StructuralRounding.Source.Methods21MiddleBoundaryStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.AdaptiveOwners

open scoped BigOperators
open MiddleBoundary (Core leftCore middleCore rightCore)

abbrev Owner := Core 3 3

def StaircaseCover (C : Finset Owner) : Prop :=
  ∀ i k : Fin 3, 2 ≤ i.val + k.val →
    leftCore i ∈ C ∨ middleCore 3 3 ∈ C ∨ rightCore k ∈ C

structure OwnerPartition (N : ℕ) where
  protectedSet : Finset (Fin N)
  bundle : Owner → Finset (Fin N)
  bundle_nonempty : ∀ v, (bundle v).Nonempty
  protected_disjoint : ∀ v, Disjoint protectedSet (bundle v)
  bundles_disjoint : ∀ u v, u ≠ v → Disjoint (bundle u) (bundle v)
  exhaustive : ∀ x, x ∈ protectedSet ∨ ∃ v, x ∈ bundle v

def protectedRepair {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (B : OwnerPartition N) (f : Fin N → Option (Fin 3)) : Prop :=
  repaired w q f ∧ keptOn B.protectedSet f

def ownerSpend {N : ℕ} (B : OwnerPartition N) (c : Fin N → ℚ)
    (f : Fin N → Option (Fin 3)) (v : Owner) : ℚ :=
  ∑ x ∈ B.bundle v, if f x = none then c x else 0

structure LiteralBundleGuard {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (B : OwnerPartition N) : Prop where
  phase_zero : ∀ x y, x ≠ y → apart (w x) (w y)
  outside_distinct : ∀ x s, q ≠ shift (w x) s
  left_phase : ∀ (i : Fin 3) x, x ∈ B.bundle (leftCore i) →
    ∀ s, apart (shift (w x) s) q ↔ s = 2
  right_phase : ∀ (k : Fin 3) x, x ∈ B.bundle (rightCore k) →
    ∀ s, apart (shift (w x) s) q ↔ s = 0

def ForwardLift {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (B : OwnerPartition N) (p : Owner → ℚ) (c : Fin N → ℚ) : Prop :=
  ∀ C : Finset Owner, StaircaseCover C →
    ∃ f, protectedRepair w q B f ∧
      (∀ v, v ∉ C → keptOn (B.bundle v) f) ∧
      (∀ v, v ∈ C → ownerSpend B c f v ≤ p v)

def ReverseRecovery {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (B : OwnerPartition N) (p : Owner → ℚ) (c : Fin N → ℚ) : Prop :=
  ∀ f, protectedRepair w q B f →
    ∃ C : Finset Owner, StaircaseCover C ∧
      ∀ v, v ∈ C → p v ≤ ownerSpend B c f v

def NativeAdaptiveOuterOwnersImpossible : Prop :=
  ¬ ∃ (N d : ℕ) (w : Fin N → Word d) (q : Word d)
      (B : OwnerPartition N) (p : Owner → ℚ) (c : Fin N → ℚ),
    LiteralBundleGuard w q B ∧
    (∀ v, 0 < p v) ∧
    (∀ v x, x ∈ B.bundle v → 0 ≤ c x) ∧
    ForwardLift w q B p c ∧ ReverseRecovery w q B p c

#check NativeAdaptiveOuterOwnersImpossible
#print NativeAdaptiveOuterOwnersImpossible
#print axioms NativeAdaptiveOuterOwnersImpossible

end Emergent.StructuralMethods.VertexCoverTransfer.AdaptiveOwners
