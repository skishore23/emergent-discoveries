import ConeSpec
import Mathlib.Data.Fintype.BigOperators

namespace SpectralAccumulation

private theorem alternating {V : Type} {X : SimpleGraph V} {a b : V}
    (hab : X.Adj a b) (i : ℕ) :
    X.Adj (if i % 2 = 0 then a else b) (if (i + 1) % 2 = 0 then a else b) := by
  split <;> split
  · omega
  · exact hab
  · exact X.symm hab
  · omega

theorem cutPreserves : cutStatement := by
  intro V X a b r k hab hk u v hu hv h
  cases u with
  | none =>
      cases v with
      | none => exact False.elim h
      | some q =>
          obtain ⟨y, j⟩ := q
          change j.val + 1 = r at h
          change r ≠ k at hu
          change j.val ≠ k at hv
          have hAbove : ¬ j.val < k := by omega
          apply X.symm
          simpa only [cutMap, if_neg hAbove, h] using alternating hab j.val
  | some p =>
      obtain ⟨x, i⟩ := p
      cases v with
      | none =>
          change i.val + 1 = r at h
          change i.val ≠ k at hu
          change r ≠ k at hv
          have hAbove : ¬ i.val < k := by omega
          simpa only [cutMap, if_neg hAbove, h] using alternating hab i.val
      | some q =>
          obtain ⟨y, j⟩ := q
          change i.val ≠ k at hu
          change j.val ≠ k at hv
          rcases h.2 with hBase | hij | hji
          · have hi : i.val < k := by omega
            have hj : j.val < k := by omega
            simpa only [cutMap, if_pos hi, if_pos hj] using h.1
          · by_cases hi : i.val < k
            · have hj : j.val < k := by omega
              simpa only [cutMap, if_pos hi, if_pos hj] using h.1
            · have hj : ¬ j.val < k := by omega
              simpa only [cutMap, if_neg hi, if_neg hj, hij] using alternating hab i.val
          · by_cases hj : j.val < k
            · have hi : i.val < k := by omega
              simpa only [cutMap, if_pos hi, if_pos hj] using h.1
            · have hi : ¬ i.val < k := by omega
              apply X.symm
              simpa only [cutMap, if_neg hi, if_neg hj, hji] using alternating hab j.val

theorem bondingPreserves : bondingStatement := by
  intro V X r hr u v h
  cases u with
  | none =>
      cases v with
      | none => exact h
      | some q =>
          obtain ⟨y, j⟩ := q
          change j.val + 1 = r + 1 at h
          change j.val - 1 + 1 = r
          omega
  | some p =>
      obtain ⟨x, i⟩ := p
      cases v with
      | none =>
          change i.val + 1 = r + 1 at h
          change i.val - 1 + 1 = r
          omega
      | some q =>
          obtain ⟨y, j⟩ := q
          refine ⟨h.1, ?_⟩
          change
            (i.val - 1 = 0 ∧ j.val - 1 = 0) ∨
              i.val - 1 + 1 = j.val - 1 ∨ j.val - 1 + 1 = i.val - 1
          have hLevels := h.2
          change (i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val at hLevels
          omega

theorem basePreservesAndReflects : baseStatement := by
  intro V X r hr u v
  exact ⟨fun huv => ⟨huv, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.1⟩

private theorem card_avoiding {V : Type} {r : ℕ} (u : ConeVertex V r) :
    Fintype.card {k : Fin (r + 1) // k.val ≠ Band u} = r := by
  let forbidden : Fin (r + 1) := ⟨Band u, by
    cases u with
    | none => exact Nat.lt_succ_self r
    | some p => exact Nat.lt_trans p.2.isLt (Nat.lt_succ_self r)⟩
  have eq_iff (k : Fin (r + 1)) : k.val = Band u ↔ k = forbidden :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have equiv : {k : Fin (r + 1) // k.val ≠ Band u} ≃ {k : Fin (r + 1) // k ≠ forbidden} :=
    Equiv.subtypeEquivRight fun k => not_congr (eq_iff k)
  rw [Fintype.card_congr equiv, Fintype.card_subtype_compl]
  simp

theorem productCoverCount : coverageStatement := by
  intro V r n w
  let Part (i : Fin n) := { k : Fin (r + 1) // k.val ≠ Band (w i) }
  let equiv : { k : Fin n → Fin (r + 1) // ∀ i, (k i).val ≠ Band (w i) } ≃
      (∀ i, Part i) :=
    ⟨fun k i => ⟨k.val i, k.property i⟩, fun k => ⟨fun i => (k i).val, fun i => (k i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr equiv, Fintype.card_pi]
  have each (i : Fin n) : Fintype.card (Part i) = r := card_avoiding (w i)
  simp only [each, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SpectralAccumulation

#print axioms SpectralAccumulation.cutPreserves
#print axioms SpectralAccumulation.bondingPreserves
#print axioms SpectralAccumulation.basePreservesAndReflects
#print axioms SpectralAccumulation.productCoverCount
