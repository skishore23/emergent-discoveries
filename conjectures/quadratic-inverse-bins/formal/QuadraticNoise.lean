import QuadraticRankDefect

open scoped BigOperators

namespace QuadraticInverse.Bias
open ArbitraryAffine FiniteMass

noncomputable def letterMultiplicity (p q : ℕ) [NeZero p] (u : ZMod p) : ℕ := by
  classical
  exact (Finset.univ.filter fun s => InWindow q s 0 ∧ InWindow q s u).card

theorem noiseMultiplicity_product {p q m : ℕ} [NeZero p] (u : Word p m) :
    noiseMultiplicity q u = ∏ j : Fin m, letterMultiplicity p q (u j) := by
  classical
  let S := Finset.univ.filter fun s : Word p m =>
    ∀ j, InWindow q (s j) 0 ∧ InWindow q (s j) (u j)
  let T (j : Fin m) := Finset.univ.filter fun s : ZMod p =>
    InWindow q s 0 ∧ InWindow q s (u j)
  let e : S ≃ ((j : Fin m) → T j) :=
    { toFun := fun s j => ⟨s.val j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp s.property).2 j⟩⟩
      invFun := fun s => ⟨fun j => (s j).val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp (s j).property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_pi, Fintype.card_coe, S, T, noiseMultiplicity, letterMultiplicity]
    using Fintype.card_congr e

noncomputable def letterNoise (p q : ℕ) [NeZero p] (u : ZMod p) : ℚ :=
  (letterMultiplicity p q u : ℚ) / (q:ℚ)^2

theorem windowNoise_product {p q m : ℕ} [NeZero p] (u : Word p m) :
    windowNoise q u = ∏ j : Fin m, letterNoise p q (u j) := by
  rw [windowNoise, noiseMultiplicity_product, Nat.cast_prod]
  simp [letterNoise, Finset.prod_div_distrib, ← pow_mul, Nat.mul_comm]

theorem iterate_product {A : Type*} [Fintype A] [AddCommGroup A] {m : ℕ}
    (f : A → ℚ) (t : ℕ) (x : Fin m → A) :
    iterate (fun y : Fin m → A => ∏ j, f (y j)) t x = ∏ j, iterate f t (x j) := by
  classical
  induction t generalizing x with
  | zero =>
    by_cases hx : x = 0
    · subst x; simp [iterate]
    · have he : ∃ j, x j ≠ 0 := by
        by_contra! h
        exact hx (funext h)
      obtain ⟨j,hj⟩ := he
      simp only [iterate, ite_eq_right hx]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  | succ t ih =>
    rw [iterate, convolution]
    simp_rw [ih, ← Finset.prod_mul_distrib, Pi.sub_apply]
    simp only [iterate, convolution, Fintype.prod_sum]

theorem letterNoise_nonneg {p q : ℕ} [NeZero p] (u : ZMod p) :
    0 ≤ letterNoise p q u := by unfold letterNoise; positivity

theorem letterNoise_sum {p q : ℕ} [NeZero p] (hq : 1 ≤ q) (hqp : q ≤ p) :
    ∑ u : ZMod p, letterNoise p q u = 1 := by
  let e : Word p 1 ≃ ZMod p :=
    { toFun := fun x => x 0, invFun := fun x _ => x
      left_inv := fun x => funext (fun i => by fin_cases i; rfl)
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e (letterNoise p q)]
  simpa [windowNoise_product, e] using (windowNoise_sum (m := 1) hq hqp)

theorem letterNoise_step {p q : ℕ} [NeZero p] (hq : 2 ≤ q)
    (hp : 1 < p) (u : ZMod p) (hu : u = 0 ∨ u = 1) :
    1 / (q:ℚ)^2 ≤ letterNoise p q u := by
  classical
  unfold letterNoise
  have hc : 1 ≤ letterMultiplicity p q u := by
    apply Finset.card_pos.mpr
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases hu with rfl | rfl
    · simp [InWindow, show 0 < q by omega]
    · simp [InWindow, ZMod.val_one'' (show p ≠ 1 by omega), show 1 < q by omega,
        show 0 < q by omega]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem letter_block_lower {p q : ℕ} [NeZero p] (hq : 2 ≤ q) (hp : 1 < p)
    (u : ZMod p) :
    (1/(q:ℚ)^2)^(p-1) ≤ iterate (letterNoise p q) (p-1) u := by
  classical
  let a : ℚ := 1/(q:ℚ)^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hl (t k : ℕ) (hk : k ≤ t) :
      a^t ≤ iterate (letterNoise p q) t (k : ZMod p) := by
    induction t generalizing k with
    | zero =>
      have hk' : k = 0 := by omega
      simp [hk', iterate]
    | succ t ih =>
      rw [iterate, convolution, pow_succ']
      by_cases h : k ≤ t
      · have hb := ih k h
        calc
          _ ≤ letterNoise p q 0 * iterate (letterNoise p q) t ((k : ZMod p)-0) := by
            rw [sub_zero]
            exact mul_le_mul (letterNoise_step hq hp 0 (.inl rfl)) hb (pow_nonneg ha _)
              (letterNoise_nonneg _)
          _ ≤ _ := Finset.single_le_sum
            (fun x _ => mul_nonneg (letterNoise_nonneg x) (iterate_nonneg _ letterNoise_nonneg _ _))
            (Finset.mem_univ _)
      · have hk' : k = t+1 := by omega
        subst k
        calc
          _ ≤ letterNoise p q 1 * iterate (letterNoise p q) t (((t+1 : ℕ) : ZMod p)-1) := by
            simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
            exact mul_le_mul (letterNoise_step hq hp 1 (.inr rfl)) (ih t le_rfl)
              (pow_nonneg ha _) (letterNoise_nonneg _)
          _ ≤ _ := Finset.single_le_sum
            (fun x _ => mul_nonneg (letterNoise_nonneg x) (iterate_nonneg _ letterNoise_nonneg _ _))
            (Finset.mem_univ _)
  simpa only [ZMod.natCast_zmod_val] using hl (p-1) u.val (by have := ZMod.val_lt u; omega)

def blockWeight (p q : ℕ) : ℚ := (1/(q:ℚ)^2)^(p-1) / 2

theorem blockWeight_pos {p q : ℕ} (hq : 2 ≤ q) : 0 < blockWeight p q := by
  have h : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold blockWeight
  positivity

theorem blockWeight_lt_one {p q : ℕ} (hq : 2 ≤ q) : blockWeight p q < 1 := by
  have h : (1:ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have h' : (1:ℚ) ≤ (q:ℚ)^2 := one_le_pow₀ h
  have h₀ : (0:ℚ) ≤ 1/(q:ℚ)^2 := by positivity
  have h₁ : (1:ℚ)/(q:ℚ)^2 ≤ 1 := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one h')).mpr
    simpa only [one_mul] using h'
  unfold blockWeight
  apply (div_lt_iff₀ (by norm_num : (0:ℚ)<2)).mpr
  exact (pow_le_one₀ h₀ h₁).trans_lt (by norm_num)

theorem windowNoise_mixing {p q m : ℕ} [NeZero p] (hq : 2 ≤ q) (hp : 1 < p)
    (hqp : q ≤ p) (s : ℕ) (x : Word p m) :
    iterate (windowNoise q) (s*(p-1)) x ≤
      ((1+((p:ℚ)-1)*(1-blockWeight p q)^s)^m) / p^m := by
  have hpos := blockWeight_pos (p := p) hq
  have hlt := blockWeight_lt_one (p := p) hq
  have hp' : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hsum := iterate_sum _ (letterNoise_sum (by omega : 1 ≤ q) hqp) (p-1)
  have hl (u : ZMod p) : blockWeight p q / Fintype.card (ZMod p) ≤
      iterate (letterNoise p q) (p-1) u := by
    rw [ZMod.card]
    refine (div_le_self hpos.le hp').trans ?_
    have h := letter_block_lower hq hp u
    unfold blockWeight
    refine (div_le_self ?_ (by norm_num : (1:ℚ) ≤ 2)).trans h
    positivity
  have hu (u : ZMod p) : iterate (letterNoise p q) (s*(p-1)) u ≤
      (1+((p:ℚ)-1)*(1-blockWeight p q)^s) / p := by
    rw [← iterate_block]
    have he := mixing_minorization _ _ hlt hsum hl s u
    rw [ZMod.card] at he
    refine he.trans_eq ?_
    have hp'' : (p:ℚ) ≠ 0 := (zero_lt_one.trans_le hp').ne'
    field_simp
  rw [show windowNoise q = (fun u : Word p m => ∏ j, letterNoise p q (u j))
    from funext windowNoise_product, iterate_product, ← div_pow]
  calc
    _ ≤ ∏ _j : Fin m, ((1+((p:ℚ)-1)*(1-blockWeight p q)^s) / p) :=
      Finset.prod_le_prod₀ (fun _ _ => iterate_nonneg _
        letterNoise_nonneg _ _) (fun j _ => hu (x j))
    _ = _ := by simp [div_pow]

/-- Count polar zeros under explicit finite rate and block-mixing inequalities. -/
theorem chart_bias {p q m n : ℕ} [Fact (Nat.Prime p)]
    (hq : 2 ≤ q) (hpq : 2*q < p)
    {D : Finset (Word p n)} {b : Domain D → Word p m}
    {offset : Domain D → Fin m → ℝ}
    (h : Preserves q b offset) (Q : Bilinear p m n)
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hinv : ∀ x : Domain D, Q (b x) (b x) + M (b x) + a = x.val)
    (i j r s : ℕ)
    (hdefect : 2 / (p:ℚ)^i ≤ ((D.card:ℚ) / p^m)^2)
    (hcut : ((((2*q-1 : ℕ) : ℚ) / p)^r) ≤ 1 / (p:ℚ)^i)
    (hblock : (1+((p:ℚ)-1)*(1-blockWeight p q)^s)^m ≤ (p:ℚ)^j) :
    p^(2*m) ≤ p^(i*(s*(p-1))+j+(s*(p-1))*r) * polarZeroCount Q := by
  apply chart_bias_of_mixing (by omega : 1 ≤ q) hpq h Q M a hinv i j r (s*(p-1))
    hdefect hcut
  intro x
  exact (windowNoise_mixing hq (by omega : 1 < p) (by omega : q ≤ p) s x).trans
    (div_le_div_of_nonneg_right hblock (by positivity))

end QuadraticInverse.Bias
