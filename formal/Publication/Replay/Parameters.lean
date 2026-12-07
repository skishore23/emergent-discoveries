module

public import Publication.ReplaySpec
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Publication.Replay.Lemmas

@[expose] public section

namespace ReplaySpec

namespace ReplayParameters

theorem valid (n m : ℕ) (hm : 0 < m) :
    largeRows n m < m ∧ 0 ≤ fractionalRoot n m ∧ fractionalRoot n m < 1 ∧
    balancedCost (base n m) (largeRows n m) m (fractionalRoot n m) = (n : ℝ) := by
  let q := base n m
  let k := remainder n m
  let d := 2*q+1
  let r := largeRows n m
  let w := residue n m
  have room : m*q^2 ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hm).mp (Nat.sqrt_le' (n/m))
  have cap : n < m*(q+1)^2 := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_sqrt' (n/m))
  have k_lt : k < m*d := by
    have ke : k + m*q^2 = n := Nat.sub_add_cancel room
    have id : m*(q+1)^2 = m*q^2 + m*d := by dsimp [d]; ring
    rw [id, ← ke] at cap
    omega
  have hr : r < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr k_lt
  have hw : w < d := Nat.mod_lt k (by omega)
  have unpack : w + d*r = k := Nat.mod_add_div k d
  have original : m*q^2 + w + d*r = n := by
    have ke : k + m*q^2 = n := Nat.sub_add_cancel room
    omega
  have qpos : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have wid : (w : ℝ) < 2*(q : ℝ) + 1 := by exact_mod_cast hw
  have input_nonneg : 0 ≤ (q : ℝ)^2 + (w : ℝ) :=
    add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hlo : (q : ℝ) ≤ Real.sqrt ((q : ℝ)^2 + (w : ℝ)) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hhi : Real.sqrt ((q : ℝ)^2 + (w : ℝ)) < (q : ℝ)+1 := by
    apply (Real.sqrt_lt' (by linarith)).mpr
    nlinarith only [wid]
  have hroot : (Real.sqrt ((q : ℝ)^2 + (w : ℝ)))^2 = (q : ℝ)^2 + (w : ℝ) :=
    Real.sq_sqrt input_nonneg
  have cast_original : (m : ℝ)*(q : ℝ)^2 + (w : ℝ) + (2*(q : ℝ)+1)*(r : ℝ) = n := by
    exact_mod_cast original
  refine ⟨hr, sub_nonneg.mpr hlo, ?_, ?_⟩
  · change Real.sqrt ((q : ℝ)^2 + (w : ℝ)) - (q : ℝ) < 1
    linarith only [hhi]
  · change balancedCost q r m (Real.sqrt ((q : ℝ)^2 + (w : ℝ)) - (q : ℝ)) = _
    unfold balancedCost
    rw [Nat.cast_sub hr.le]
    linarith only [cast_original, hroot]


end ReplayParameters

end ReplaySpec
