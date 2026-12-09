import ArbitraryAffineWindows
import Mathlib.Data.Fin.Tuple.Sort

open scoped BigOperators

namespace ArbitraryAffine

/-- A full native alphabet cannot be represented by one strictly separating
circle coordinate. Sorting by positions keeps the original labels via a permutation. -/
theorem no_oneLetter_chart {p q : ℕ} [NeZero p] (hq : 1 ≤ q) (hpq : 2 * q < p)
    (f : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x < 1)
    (hs : ∀ x y, q ≤ cyclicDistance (y - x) → Separated p q (f x) (f y)) :
    False := by
  classical
  have hp : 0 < p := NeZero.pos p
  let e := (Tuple.sort (fun i : Fin p => f (ZMod.finEquiv p i))).trans (ZMod.finEquiv p).toEquiv
  have hm : Monotone (fun i => f (e i)) := by
    exact Tuple.monotone_sort (fun i : Fin p => f (ZMod.finEquiv p i))
  let ix (k : ℕ) : Fin p := ⟨k % p, Nat.mod_lt _ hp⟩
  let a (k : ℕ) := e (ix k)
  let g (k : ℕ) := f (a k) + (if p ≤ k then 1 else 0)
  have hmod (k : ℕ) (hl : p ≤ k) (hu : k < 2 * p) : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (show k - p < p by omega)]
  have hmon (k l : ℕ) (hkl : k ≤ l) (hl : l < 2 * p) : g k ≤ g l := by
    by_cases h₁ : p ≤ k
    · have h₂ : p ≤ l := h₁.trans hkl
      have hi : ix k ≤ ix l := by
        change k % p ≤ l % p
        rw [hmod k h₁ (hkl.trans_lt hl), hmod l h₂ hl]
        omega
      simpa [g, h₁, h₂, a] using add_le_add_right (hm hi) 1
    · by_cases h₂ : p ≤ l
      · have hleft := (hf (a k)).2
        have hright := (hf (a l)).1
        simp only [g, ite_eq_right h₁, ite_eq_left h₂, add_zero]
        linarith
      · have hi : ix k ≤ ix l := by
          change k % p ≤ l % p
          rwa [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₁), Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₂)]
        simpa [g, h₁, h₂, a] using hm hi
  have hshift (k : ℕ) (hk : k < p) : g (p + k) = g k + 1 := by
    have he : a (p + k) = a k := by
      apply congrArg e
      apply Fin.ext
      change (p + k) % p = k % p
      simp
    have hpk : p ≤ p + k := by omega
    simp [g, he, hpk, Nat.not_le_of_lt hk]
  have hstep (k : ℕ) (hk : k < p) : (q : ℝ) / p < g (k + q) - g k := by
    by_contra! hn
    let labels (j : Fin (q + 1)) := a (k + j.val)
    let C := Finset.univ.image labels
    have hi : Function.Injective labels := by
      intro j l he
      have hh := congrArg Fin.val (e.injective he)
      change (k + j.val) % p = (k + l.val) % p at hh
      have hj := j.isLt
      have hl := l.isLt
      have upper (i : Fin (q + 1)) : k + i.val < 2 * p := by
        have := i.isLt
        omega
      apply Fin.ext
      by_cases h₁ : p ≤ k + j.val
      · rw [hmod _ h₁ (upper j)] at hh
        by_cases h₂ : p ≤ k + l.val
        · rw [hmod _ h₂ (upper l)] at hh
          omega
        · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₂)] at hh
          omega
      · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₁)] at hh
        by_cases h₂ : p ≤ k + l.val
        · rw [hmod _ h₂ (upper l)] at hh
          omega
        · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₂)] at hh
          omega
    have hc : C.card = q + 1 := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    have hclique (x : ZMod p) (hx : x ∈ C) (y : ZMod p) (hy : y ∈ C) :
        cyclicDistance (y - x) < q := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hy
      by_contra! hd
      have bound (i : Fin (q + 1)) : g k ≤ g (k + i.val) ∧ g (k + i.val) ≤ g (k + q) := by
        have := i.isLt
        exact ⟨hmon _ _ (by omega) (by omega), hmon _ _ (by omega) (by omega)⟩
      have hj := bound j
      have hl := bound l
      have hspan : |g (k + j.val) - g (k + l.val)| ≤ (q : ℝ) / p :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact (not_separated_of_lifts (decide (p ≤ k + j.val)) (decide (p ≤ k + l.val))
        (by simpa [g, labels] using hspan)) (hs _ _ hd)
    have hC := oneLetterClique_card hq hpq C hclique
    rw [hc] at hC
    exact (Nat.not_succ_le_self q) hC
  have hsum (n m : ℕ) :
      ∑ k ∈ Finset.range (n + m), g k =
        (∑ k ∈ Finset.range n, g k) + ∑ k ∈ Finset.range m, g (n + k) := by
    exact Finset.sum_range_add _ _ _
  have hbalance : (∑ k ∈ Finset.range p, (g (k + q) - g k)) = q := by
    have hright := hsum q p
    rw [Nat.add_comm q p] at hright
    have he := (hsum p q).symm.trans hright
    have htail : (∑ k ∈ Finset.range q, g (p + k)) =
        (∑ k ∈ Finset.range q, g k) + q := by
      rw [show (∑ k ∈ Finset.range q, g (p + k)) =
          ∑ k ∈ Finset.range q, (g k + 1) from Finset.sum_congr rfl
            (fun k hk => hshift k ((Finset.mem_range.mp hk).trans (by omega)))]
      simp [Finset.sum_add_distrib]
    rw [htail] at he
    simp_rw [Nat.add_comm q] at he
    rw [Finset.sum_sub_distrib]
    linarith
  have hstrict : (∑ _ ∈ Finset.range p, (q : ℝ) / p) <
      ∑ k ∈ Finset.range p, (g (k + q) - g k) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.ne')
      (fun k hk => hstep k (Finset.mem_range.mp hk))
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [hbalance, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ hp'] at hstrict
  exact (lt_irrefl _) hstrict

end ArbitraryAffine
