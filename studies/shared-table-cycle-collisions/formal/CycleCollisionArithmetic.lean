import Mathlib.Tactic

namespace CycleCollision

/-- The three off-diagonal blocks suffice once their masses and cycle counts are known. -/
theorem disjoint_block_arithmetic {n l s R C O D : ℕ}
    (hn : 2 ≤ n) (hs : n - 1 ≤ s ^ 2)
    (hm : n ^ 3 ≤ n ^ 2 + R + C + O)
    (hR : R ^ (2 * l) ≤ (n ^ 2 * (n - 1)) ^ l * D)
    (hC : C ^ (2 * l) ≤ (n ^ 2 * (n - 1)) ^ l * D)
    (hO : O ^ (2 * l) ≤ (n ^ 2 * (n - 1) ^ 2) ^ l * D) :
    n ^ (2 * l) * (n - 1 - 2 * s) ^ (2 * l) ≤ (n - 1) ^ (2 * l) * D := by
  let d := n - 1
  let t := d - 2 * s
  change n ^ (2 * l) * t ^ (2 * l) ≤ d ^ (2 * l) * D
  have hd : 0 < d := by dsimp [d]; omega
  have hn0 : 0 < n := by omega
  have ht : t ≤ d := Nat.sub_le ..
  have large (m : ℕ) (hm : n ^ 2 * s ≤ m) (hb : m ^ (2 * l) ≤ (n ^ 2 * d) ^ l * D) :
      n ^ (2 * l) ≤ D := by
    have hsq : (n ^ 2 * d) * n ^ 2 ≤ m ^ 2 := by
      calc
        (n ^ 2 * d) * n ^ 2 = (n ^ 2) ^ 2 * d := by ring
        _ ≤ (n ^ 2) ^ 2 * s ^ 2 := Nat.mul_le_mul_left _ hs
        _ = (n ^ 2 * s) ^ 2 := by rw [mul_pow]
        _ ≤ m ^ 2 := Nat.pow_le_pow_left hm _
    have hpow := Nat.pow_le_pow_left hsq l
    rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
    exact Nat.le_of_mul_le_mul_left (hpow.trans hb) (by positivity)
  by_cases h : n ^ 2 * s ≤ R ∨ n ^ 2 * s ≤ C
  · have hD : n ^ (2 * l) ≤ D := h.elim (fun h => large R h hR) (fun h => large C h hC)
    calc
      _ ≤ n ^ (2 * l) * d ^ (2 * l) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ = d ^ (2 * l) * n ^ (2 * l) := Nat.mul_comm ..
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  · have hR' : R ≤ n ^ 2 * s := by omega
    have hC' : C ≤ n ^ 2 * s := by omega
    have hmass : n ^ 2 * d ≤ R + C + O := by
      have he : n ^ 2 * d + n ^ 2 = n ^ 3 := by
        rw [← Nat.mul_succ, show d.succ = n by dsimp [d]; omega]
        ring
      omega
    have hcut : n ^ 2 * d ≤ n ^ 2 * (2 * s) + O := by
      rw [← mul_assoc, Nat.mul_comm (n ^ 2) 2, mul_assoc, two_mul]
      omega
    have htO : n ^ 2 * t ≤ O := by
      dsimp [t]
      rw [Nat.mul_sub_left_distrib]
      omega
    have hp := (Nat.pow_le_pow_left htO (2 * l)).trans hO
    change (n ^ 2 * t) ^ (2 * l) ≤ (n ^ 2 * d ^ 2) ^ l * D at hp
    rw [mul_pow, mul_pow (n ^ 2), ← pow_mul d 2] at hp
    have he : (n ^ 2) ^ (2 * l) * t ^ (2 * l) =
        (n ^ 2) ^ l * (n ^ (2 * l) * t ^ (2 * l)) := by
      rw [two_mul, pow_add, ← pow_mul n 2 l]
      ring
    rw [he, mul_assoc] at hp
    exact Nat.le_of_mul_le_mul_left hp (by positivity)

end CycleCollision
