import ArbitraryAffineSpec
import PrimeAffineGeometry

namespace ArbitraryAffine

def Separated (p q : ℕ) (x y : ℝ) : Prop :=
  (q : ℝ) / p < |x - y| ∧ |x - y| < 1 - (q : ℝ) / p

def InWindow {p : ℕ} (q : ℕ) (s a : ZMod p) : Prop := (a - s).val < q

theorem separated_requires_bin_distance {p q : ℕ} [NeZero p] {a b : ZMod p}
    (hq : 1 ≤ q) {u v : ℝ}
    (hu : 0 ≤ u ∧ u < 1 / (p : ℝ)) (hv : 0 ≤ v ∧ v < 1 / (p : ℝ))
    (h : Separated p q (a.val / (p : ℝ) + u) (b.val / (p : ℝ) + v)) :
    q ≤ cyclicDistance (b - a) :=
  (PrimeAffine.separatedBins hu hv hq h).1

theorem not_separated_of_lifts {p q : ℕ} {x y : ℝ} (a b : Bool)
    (h : |(x + (if a then 1 else 0)) - (y + (if b then 1 else 0))| ≤ (q : ℝ) / p) :
    ¬ Separated p q x y := by
  rintro ⟨hl, hu⟩
  have hu' := abs_lt.mp hu
  have hh := abs_le.mp h
  cases a <;> cases b <;> simp at hh <;> first
  | linarith
  | exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) hl

theorem bin_position_bounds {p : ℕ} [NeZero p] (a : ZMod p) {u : ℝ}
    (hu : 0 ≤ u ∧ u < 1 / (p : ℝ)) :
    0 ≤ (a.val : ℝ) / p + u ∧ (a.val : ℝ) / p + u < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hval : (a.val : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt a)
  refine ⟨add_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) hu.1, ?_⟩
  apply (lt_of_mul_lt_mul_right _ hp.le)
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
  linarith [((lt_div_iff₀ hp).mp hu.2)]

private theorem windowLift {p q : ℕ} [NeZero p] (s a : ZMod p) {u : ℝ}
    (ha : InWindow q s a) (hu : 0 ≤ u ∧ u < 1 / (p : ℝ)) :
    ∃ w : Bool,
      (s.val : ℝ) / p ≤ (a.val : ℝ) / p + u + (if w then 1 else 0) ∧
      (a.val : ℝ) / p + u + (if w then 1 else 0) < ((s.val : ℝ) + q) / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  let d := a - s
  have hs : s + d = a := by simp [d]
  have hd : (d.val : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt ha
  have hlo : (s.val : ℝ) / p ≤ ((s.val : ℝ) + d.val) / p + u := by
    rw [add_div, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) hu.1)
  have hhi : ((s.val : ℝ) + d.val) / p + u < ((s.val : ℝ) + q) / p := by
    apply (lt_of_mul_lt_mul_right _ hp.le)
    rw [add_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
    linarith [((lt_div_iff₀ hp).mp hu.2)]
  by_cases h : s.val + d.val < p
  · have he : (a.val : ℝ) = (s.val : ℝ) + d.val := by
      exact_mod_cast (hs ▸ ZMod.val_add_of_lt h)
    exact ⟨false, by simpa [he] using hlo, by simpa [he] using hhi⟩
  · have hle : p ≤ s.val + d.val := Nat.le_of_not_gt h
    have he : (a.val : ℝ) = (s.val : ℝ) + d.val - p := by
      have hv : a.val = s.val + d.val - p := hs ▸ ZMod.val_add_of_le hle
      rw [hv, Nat.cast_sub hle, Nat.cast_add]
    have eq : (a.val : ℝ) / p + u + 1 = ((s.val : ℝ) + d.val) / p + u := by
      rw [he, sub_div, div_self hp.ne']
      ring
    exact ⟨true, by simpa only [ite_true, eq] using hlo,
      by simpa only [ite_true, eq] using hhi⟩

theorem window_not_separated {p q : ℕ} [NeZero p] {s a b : ZMod p} {u v : ℝ}
    (ha : InWindow q s a) (hb : InWindow q s b)
    (hu : 0 ≤ u ∧ u < 1 / (p : ℝ)) (hv : 0 ≤ v ∧ v < 1 / (p : ℝ)) :
    ¬ Separated p q ((a.val : ℝ) / p + u) ((b.val : ℝ) / p + v) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨α, hα, hα'⟩ := windowLift s a ha hu
  obtain ⟨β, hβ, hβ'⟩ := windowLift s b hb hv
  apply not_separated_of_lifts α β
  rw [add_div] at hα' hβ'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem oneLetterClique_card {p q : ℕ} [NeZero p] (hq : 1 ≤ q) (hpq : 2 * q < p)
    (C : Finset (ZMod p)) (hC : ∀ x ∈ C, ∀ y ∈ C, cyclicDistance (y - x) < q) :
    C.card ≤ q := by
  classical
  by_cases h : C.Nonempty
  · obtain ⟨a, ha⟩ := h
    let d (x : ZMod p) := (x - a).val
    let code (x : ZMod p) := if d x < q then d x else q - (p - d x)
    have hd (x : ZMod p) : d x < p := ZMod.val_lt _
    have hc (x : ZMod p) (hx : x ∈ C) : d x < q ∨ p - d x < q := by
      exact min_lt_iff.mp (hC a ha x hx)
    rw [← Finset.card_range q]
    apply Finset.card_le_card_of_injOn code
    · intro x hx
      apply Finset.mem_range.mpr
      have hdx := hd x
      unfold code
      split <;> omega
    · intro x hx y hy hxy
      have hx' := hc x hx
      have hy' := hc y hy
      have hxv := hd x
      have hyv := hd y
      have same : d x = d y → x = y := fun he => by
        have hh := congrArg (fun z : ZMod p => z + a) (ZMod.val_injective p he)
        simpa using hh
      have opposite (u v : ZMod p) (hu : u ∈ C) (hv : v ∈ C)
          (he : d u + p = d v + q) : False := by
        have he' : ((d u : ℕ) : ZMod p) + (p : ZMod p) =
            (d v : ZMod p) + (q : ZMod p) := by
          simpa only [Nat.cast_add] using congrArg (fun k : ℕ => (k : ZMod p)) he
        have hh : u - v = (q : ZMod p) := by
          simp only [d, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero] at he'
          calc
            u - v = (u - a) - (v - a) := by abel
            _ = (q : ZMod p) := by rw [he']; abel
        have hc' := hC v hv u hu
        rw [hh, cyclicDistance, ZMod.val_natCast_of_lt (show q < p by omega)] at hc'
        omega
      unfold code at hxy
      split at hxy <;> split at hxy
      · exact same hxy
      · exact (opposite x y hx hy (by omega)).elim
      · exact (opposite y x hy hx (by omega)).elim
      · exact same (by omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end ArbitraryAffine
