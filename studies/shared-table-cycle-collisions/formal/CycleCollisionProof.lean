import CycleCollisionArithmetic
import CycleCollisionSpectral
import CycleCollisionAssignments

open Matrix

namespace CycleCollision

/-- The real Gram-matrix bound gives a division-free natural inequality. -/
theorem mass_pow_le_cycleWeight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [Nonempty α] (A : Matrix α β ℕ) (l : ℕ) :
    mass A ^ (2 * (l + 1)) ≤ (Fintype.card α * Fintype.card β) ^ (l + 1) * cycleWeight A (l + 1) := by
  let B : Matrix α β ℝ := fun i j => A i j
  have h := gram_mass_bound B (l + 1)
  rw [← cycleWeight_trace] at h
  have hcast : ((mass A ^ (2 * (l + 1)) : ℕ) : ℝ) ≤
      (((Fintype.card α * Fintype.card β) ^ (l + 1) * cycleWeight A (l + 1) : ℕ) : ℝ) := by
    simpa [mass, cycleWeight, B, Nat.cast_sum, Nat.cast_prod] using h
  exact_mod_cast hcast

theorem statement_proof : statement := by
  intro n l s f hn hl hs
  cases l with
  | zero => omega
  | succ l =>
    have hn0 : 0 < n := by omega
    have hd : 0 < n - 1 := by omega
    let : Nonempty (Diag n) := Fintype.card_pos_iff.mp (by rw [card_diag]; exact hn0)
    let : Nonempty (Off n) := Fintype.card_pos_iff.mp (by rw [card_off]; positivity)
    let d : Diag n → Pair n := Subtype.val
    let o : Off n → Pair n := Subtype.val
    let R := mass (block f d o)
    let C := mass (block f o d)
    let O := mass (block f o o)
    let D := (nonidentity f (l + 1)).card
    have hm : n ^ 3 ≤ n ^ 2 + R + C + O :=
      (total_mass f hn0).trans_eq (mass_partition f)
    have hright {α : Type} (u : α → Pair n) (a : (Fin (l + 1) → α) × (Fin (l + 1) → Off n)) :
        (inflate u o a).1 ≠ (inflate u o a).2 := by
      intro h
      exact (a.2 0).2 (congrArg (fun x => x.2 0) h)
    have hleft {β : Type} (v : β → Pair n) (a : (Fin (l + 1) → Off n) × (Fin (l + 1) → β)) :
        (inflate o v a).1 ≠ (inflate o v a).2 := by
      intro h
      exact (a.1 0).2 (congrArg (fun x => x.1 0) h)
    have hR := (mass_pow_le_cycleWeight (block f d o) l).trans
      (Nat.mul_le_mul_left _ (blockWeight_le_nonidentity f (l + 1) d o
        Subtype.val_injective Subtype.val_injective (hright d)))
    have hC := (mass_pow_le_cycleWeight (block f o d) l).trans
      (Nat.mul_le_mul_left _ (blockWeight_le_nonidentity f (l + 1) o d
        Subtype.val_injective Subtype.val_injective (hleft d)))
    have hO := (mass_pow_le_cycleWeight (block f o o) l).trans
      (Nat.mul_le_mul_left _ (blockWeight_le_nonidentity f (l + 1) o o
        Subtype.val_injective Subtype.val_injective (hleft o)))
    rw [card_diag, card_off, show n * (n * (n - 1)) = n ^ 2 * (n - 1) by ring] at hR
    rw [card_diag, card_off, show n * (n - 1) * n = n ^ 2 * (n - 1) by ring] at hC
    rw [card_off, show n * (n - 1) * (n * (n - 1)) = n ^ 2 * (n - 1) ^ 2 by ring] at hO
    have h := disjoint_block_arithmetic hn hs hm hR hC hO
    exact (card_nonidentity f (l + 1)) ▸ h

#print axioms statement_proof

end CycleCollision
