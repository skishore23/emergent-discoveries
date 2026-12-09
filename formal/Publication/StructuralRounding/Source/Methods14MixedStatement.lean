import Publication.StructuralRounding.Source.Methods12OrderedCutStatement
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

namespace Emergent.StructuralMethods.VertexCoverTransfer.Mixed

def transNear {n d : ℕ} (w : Fin n → Word d) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k : Fin d, near (w i k.succ) (w j k.succ)

def directedGap {n d : ℕ} (k : ℕ) (w : Fin n → Word d) (i j : Fin n) : Prop :=
  transNear w i j ∧ ((w j 0).val + 7 - (w i 0).val) % 7 = k

abbrev GapThreeArc {n d : ℕ} (w : Fin n → Word d) :=
  {p : Fin n × Fin n // directedGap 3 w p.1 p.2}

noncomputable def gapThreeCount {n d : ℕ} (w : Fin n → Word d) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin n × Fin n => directedGap 3 w p.1 p.2)).card

def nativeDiscards {n : ℕ} (f : Fin n → Option (Fin 3)) : Finset (Fin n) :=
  Finset.univ.filter (fun u => f u = none)

/-- Exact proposed literal normalization of the mixed native model. -/
def NativePrivatePortMatchingTransfer : Prop :=
  ∀ (n d₀ Δ : ℕ) (old : Fin n → Word d₀) (q₀ : Word d₀),
    (∀ i j, i ≠ j → apart (old i) (old j)) →
    (∀ u, degreeAt (transNear old) u ≤ Δ) →
    ∃ (N d : ℕ) (w : Fin N → Word d) (q : Word d)
      (core : Fin n ↪ Fin N) (owner : Fin N → Fin n)
      (ports : GapThreeArc old × Bool ↪ Fin N),
      N = n + 14 * gapThreeCount old ∧
      d ≤ 1 + 8 * (max Δ 2 + 1) * (Nat.log2 N + 1) ∧
      (∀ i, degreeAt (transNear w) i ≤ max Δ 2) ∧
      (∀ u, owner (core u) = u ∧ w (core u) 0 = old u 0) ∧
      (∀ u p, core u ≠ ports p) ∧
      (∀ p : GapThreeArc old,
        owner (ports (p,false)) = p.val.1 ∧ owner (ports (p,true)) = p.val.2 ∧
        w (ports (p,false)) 0 = old p.val.1 0 ∧ w (ports (p,true)) 0 = old p.val.2 0) ∧
      (∀ i j, directedGap 3 w i j ↔
        ∃ p : GapThreeArc old, i = ports (p,false) ∧ j = ports (p,true)) ∧
      (∀ u v, directedGap 2 w (core u) (core v) ↔ directedGap 2 old u v) ∧
      q 0 = q₀ 0 ∧
      (∀ i (k : Fin d), (w i k.succ).val ≤ 2) ∧
      (∀ i j, i ≠ j → apart (w i) (w j)) ∧
      (∀ i s, q ≠ shift (w i) s) ∧
      (∀ u s, apart (shift (w (core u)) s) q ↔ apart (shift (old u) s) q₀) ∧
      (∀ i, (∀ u, core u ≠ i) → ∀ s, apart (shift (w i) s) q) ∧
      (∀ g, repaired old q₀ g →
        ∃ f, repaired w q f ∧ ownerDiscards owner f = nativeDiscards g ∧
          (∀ u, f (core u) = g u) ∧
          (∀ i, (∀ u, core u ≠ i) → ∃ s, f i = some s)) ∧
      (∀ f, repaired w q f →
        repaired old q₀ (OrderedCut.projectAction owner core f) ∧
          nativeDiscards (OrderedCut.projectAction owner core f) = ownerDiscards owner f) ∧
      (∀ x, fracNativeCover old q₀ x →
        ∃ z, fracNativeCover w q z ∧ (∀ u, z (core u) = x u) ∧
          (∀ i, (∀ u, core u ≠ i) → z i = 0) ∧ ownerMass owner z = x) ∧
      (∀ z, fracNativeCover w q z → fracNativeCover old q₀ (ownerMass owner z))

#check NativePrivatePortMatchingTransfer

end Emergent.StructuralMethods.VertexCoverTransfer.Mixed
