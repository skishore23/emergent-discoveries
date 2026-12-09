import Publication.StructuralRounding.Source.Methods08VertexCoverStatement
import Mathlib.Data.Finset.Image

open scoped BigOperators

namespace Emergent.StructuralMethods.VertexCoverTransfer

noncomputable def degreeAt {n : ℕ} (E : Fin n → Fin n → Prop) (u : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (E u)).card

def ownerDiscards {n N : ℕ} (owner : Fin N → Fin n)
    (f : Fin N → Option (Fin 3)) : Finset (Fin n) :=
  (Finset.univ.filter (fun i => f i = none)).image owner

def ownerMass {n N : ℕ} (owner : Fin N → Fin n) (z : Fin N → ℚ)
    (u : Fin n) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i => owner i = u), z i

/-- Proposed compact literal transfer with exact owner images and rational pushforward. -/
def NativeCompactOwnedVertexCoverTransfer : Prop :=
  ∀ (n Δ : ℕ) (E : Fin n → Fin n → Prop) (color : Fin n → Fin 3),
    (∀ u v, E u v ↔ E v u) →
    (∀ u v, E u v → color u ≠ color v) →
    (∀ u, degreeAt E u ≤ Δ) →
    ∃ (N d : ℕ) (w : Fin N → Word d) (q : Word d)
        (core : Fin n ↪ Fin N) (owner : Fin N → Fin n),
      N ≤ n * (6 + 5 * Δ) ∧
      d ≤ 1 + 8 * (Δ+3) * (Nat.log2 N + 1) ∧
      (∀ u, owner (core u) = u) ∧
      q 0 = 0 ∧
      (∀ i (k : Fin d), (w i k.succ).val ≤ 2) ∧
      (∀ i j, i ≠ j → apart (w i) (w j)) ∧
      onlyGapTwo w ∧
      (∀ i s, q ≠ shift (w i) s) ∧
      (∀ i, ∃ s, apart (shift (w i) s) q) ∧
      (∀ D : Finset (Fin n), graphCover E D →
        ∃ f, repaired w q f ∧ ownerDiscards owner f = D ∧
          (∀ u, f (core u) = none ↔ u ∈ D) ∧
          (∀ i, (∀ u, core u ≠ i) → ∃ s, f i = some s)) ∧
      (∀ f, repaired w q f → graphCover E (ownerDiscards owner f)) ∧
      (∀ x, fracGraphCover E x →
        ∃ z, fracNativeCover w q z ∧ (∀ u, z (core u) = x u) ∧
          (∀ i, (∀ u, core u ≠ i) → z i = 0) ∧ ownerMass owner z = x) ∧
      (∀ z, fracNativeCover w q z → fracGraphCover E (ownerMass owner z))

#check NativeCompactOwnedVertexCoverTransfer

end Emergent.StructuralMethods.VertexCoverTransfer
