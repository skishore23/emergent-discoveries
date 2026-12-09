import Publication.StructuralRounding.Source.Methods01Statement
import Mathlib.Data.Rat.Defs

open scoped BigOperators

namespace Emergent.StructuralMethods.VertexCoverTransfer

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

def unitCost {N : ℕ} (f : Fin N → Option (Fin 3)) : ℕ :=
  ∑ i, if f i = none then 1 else 0

def graphCover {n : ℕ} (E : Fin n → Fin n → Prop) (D : Finset (Fin n)) : Prop :=
  ∀ u v, E u v → u ∈ D ∨ v ∈ D

def fracGraphCover {n : ℕ} (E : Fin n → Fin n → Prop) (x : Fin n → ℚ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ ∀ u v, E u v → 1 ≤ x u + x v

def fracNativeCover {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (z : Fin N → ℚ) : Prop :=
  (∀ i, 0 ≤ z i) ∧
  ∀ S : Finset (Fin N), (¬ ∃ f, repaired w q f ∧ keptOn S f) →
    1 ≤ ∑ i ∈ S, z i

def onlyGapTwo {N d : ℕ} (w : Fin N → Word d) : Prop :=
  ∀ i j, i ≠ j → (∀ k : Fin d, near (w i k.succ) (w j k.succ)) →
    ((w j 0).val + 7 - (w i 0).val) % 7 = 2 ∨
      ((w i 0).val + 7 - (w j 0).val) % 7 = 2

/-- Proposed exact unit-cost literal transfer for every finite tripartite graph. -/
def NativeTripartiteVertexCoverTransfer : Prop :=
  ∀ (n : ℕ) (E : Fin n → Fin n → Prop) (color : Fin n → Fin 3),
    (∀ u v, E u v ↔ E v u) →
    (∀ u v, E u v → color u ≠ color v) →
    ∃ (N d : ℕ) (w : Fin N → Word d) (q : Word d) (core : Fin n ↪ Fin N),
      N ≤ n + (n + 1) * (5 * n + 5 * n * n) ∧
      d ≤ N * N + N ∧
      (∀ i j, i ≠ j → apart (w i) (w j)) ∧
      onlyGapTwo w ∧
      (∀ i s, q ≠ shift (w i) s) ∧
      (∀ i, ∃ s, apart (shift (w i) s) q) ∧
      (∀ D : Finset (Fin n), graphCover E D →
        ∃ f, repaired w q f ∧ (∀ u, f (core u) = none ↔ u ∈ D) ∧
          (∀ i, (∀ u, core u ≠ i) → ∃ s, f i = some s) ∧
          unitCost f = D.card) ∧
      (∀ f, repaired w q f → unitCost f ≤ n →
        ∃ D : Finset (Fin n), graphCover E D ∧
          (∀ u, u ∈ D ↔ f (core u) = none) ∧ D.card ≤ unitCost f) ∧
      (∀ x, fracGraphCover E x →
        ∃ z, fracNativeCover w q z ∧ (∀ u, z (core u) = x u) ∧
          (∀ i, (∀ u, core u ≠ i) → z i = 0) ∧
          (∑ i, z i) = ∑ u, x u) ∧
      (∀ z, fracNativeCover w q z →
        ∃ x, fracGraphCover E x ∧ (∑ u, x u) ≤ ∑ i, z i)

#check NativeTripartiteVertexCoverTransfer

end Emergent.StructuralMethods.VertexCoverTransfer
