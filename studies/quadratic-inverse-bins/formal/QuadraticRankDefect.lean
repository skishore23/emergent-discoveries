import QuadraticRankCount
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace QuadraticInverse.Bias
open ArbitraryAffine

noncomputable def confusableLetters (p q : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun x => cyclicDistance x < q

theorem confusableLetters_card_le {p q : ℕ} [NeZero p] (hq : 1 ≤ q) :
    (confusableLetters p q).card ≤ 2*q-1 := by
  classical
  let code (x : ZMod p) := if x.val < q then x.val else q + (p-x.val) - 1
  rw [← Finset.card_range (2*q-1)]
  apply Finset.card_le_card_of_injOn code
  · intro x hx
    have hv := ZMod.val_lt x
    have hs := min_lt_iff.mp (Finset.mem_filter.mp hx).2
    apply Finset.mem_range.mpr
    unfold code
    split <;> omega
  · intro x hx y hy he
    have hv := ZMod.val_lt x
    have hv' := ZMod.val_lt y
    apply ZMod.val_injective p
    unfold code at he
    split at he <;> split at he <;> omega

/-- Project the affine derivative to original pivot coordinates and count kernel fibers. -/
theorem affine_confusable_count {p q m n : ℕ} [Fact (Nat.Prime p)] (hq : 1 ≤ q)
    (A : Word p m →ₗ[ZMod p] Word p n) (c : Word p n) :
    (Finset.univ.filter (fun y => ∀ k, cyclicDistance ((A y+c) k) < q)).card ≤
      (2*q-1)^(Module.finrank (ZMod p) A.range) *
        p^(m - Module.finrank (ZMod p) A.range) := by
  classical
  obtain ⟨piv, _, hpiv⟩ := exists_pivot_coordinates A.range
  let S := Finset.univ.filter (fun y => ∀ k, cyclicDistance ((A y+c) k) < q)
  let proj (y : Word p m) := fun j => (A y+c) (piv j)
  let rep := Function.invFun proj
  have hrep (y : Word p m) : A (rep (proj y)) = A y := by
    have he := Function.invFun_eq (f := proj) (show ∃ x, proj x = proj y from ⟨y, rfl⟩)
    have he' (j : _) := congrFun he j
    have eq : (⟨A (rep (proj y)), LinearMap.mem_range_self A _⟩ : A.range) =
        ⟨A y, LinearMap.mem_range_self A _⟩ := by
      apply hpiv
      funext j
      exact add_right_cancel (he' j)
    exact congrArg Subtype.val eq
  let enc (y : S) : (Fin (Module.finrank (ZMod p) A.range) → confusableLetters p q) × A.ker :=
    (fun j => ⟨proj y.val j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.property).2 (piv j)⟩⟩,
      ⟨y.val - rep (proj y.val), by
        change A (y.val - rep (proj y.val)) = 0
        rw [map_sub, hrep, sub_self]⟩)
  have henc : Function.Injective enc := by
    intro y z h
    have hproj : proj y.val = proj z.val := by
      funext j
      exact congrArg (fun t => ((t.1 j).val : ZMod p)) h
    have hsub : y.val - rep (proj y.val) = z.val - rep (proj z.val) :=
      congrArg (fun t => (t.2.val : Word p m)) h
    rw [hproj] at hsub
    exact Subtype.ext (sub_left_inj.mp hsub)
  have hcard := Fintype.card_le_of_injective enc henc
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hcard
  have hr := A.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  have hk : Module.finrank (ZMod p) A.ker = m - Module.finrank (ZMod p) A.range := by omega
  rw [hk] at hcard
  exact hcard.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (confusableLetters_card_le hq) _))

theorem window_rank_defect {p q m n : ℕ} [Fact (Nat.Prime p)]
    (hq : 1 ≤ q) (hqp : q ≤ p)
    {D : Finset (Word p n)} {b : Domain D → Word p m}
    {offset : Domain D → Fin m → ℝ}
    (h : Preserves q b offset) (Q : Bilinear p m n)
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hinv : ∀ x : Domain D, Q (b x) (b x) + M (b x) + a = x.val) :
    (D.card * q^m)^2 ≤ p^m * ∑ u : Word p m, noiseMultiplicity q u *
      ((2*q-1)^(polarRank Q u) * p^(m - polarRank Q u)) := by
  classical
  let B : Finset (Word p m) := Finset.univ.image b
  have hb : Function.Injective b := by
    intro x y hxy
    apply Subtype.ext
    rw [← hinv x, ← hinv y, hxy]
  have hc : B.card = D.card := by simp [B, Finset.card_image_of_injective _ hb]
  have hl := window_pairs_lower hqp B
  rw [hc, window_pairs_by_difference] at hl
  refine hl.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun u _ => ?_))
  by_cases hz : noiseMultiplicity q u = 0
  · simp [hz]
  · apply Nat.mul_le_mul_left
    have hS : (Finset.univ.filter (fun s : Word p m =>
        ∀ j, InWindow q (s j) 0 ∧ InWindow q (s j) (u j))).Nonempty := by
      apply Finset.card_pos.mp
      exact Nat.pos_of_ne_zero hz
    obtain ⟨s, hs⟩ := hS
    have hwin := (Finset.mem_filter.mp hs).2
    have hsubset : (Finset.univ.filter (fun y => y ∈ B ∧ y+u ∈ B)) ⊆
        Finset.univ.filter (fun y => ∀ k,
          cyclicDistance ((polar Q u y + (Q u u + M u)) k) < q) := by
      intro y hy
      obtain ⟨hy, hy'⟩ := (Finset.mem_filter.mp hy).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, occupied_derivative_confusable h Q M a hinv (y+s) y u ?_ ?_⟩
      · exact mem_restricted.mpr ⟨hy, fun j => by
          simpa [InWindow, Pi.add_apply] using (hwin j).1⟩
      · exact mem_restricted.mpr ⟨hy', fun j => by
          simpa [InWindow, Pi.add_apply, add_sub_add_left_eq_sub] using (hwin j).2⟩
    exact (Finset.card_le_card hsubset).trans (affine_confusable_count hq _ _)

noncomputable def windowNoise {p m : ℕ} [NeZero p] (q : ℕ) (u : Word p m) : ℚ :=
  (noiseMultiplicity q u : ℚ) / (q^m)^2

theorem windowNoise_nonneg {p q m : ℕ} [NeZero p] (u : Word p m) :
    0 ≤ windowNoise q u := by unfold windowNoise; positivity

theorem windowNoise_sum {p q m : ℕ} [NeZero p] (hq : 1 ≤ q) (hqp : q ≤ p) :
    ∑ u : Word p m, windowNoise q u = 1 := by
  have hq' : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  simp_rw [windowNoise, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, noiseMultiplicity_sum hqp, Nat.cast_pow, Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_pos (pow_pos hq' _) _).ne'

theorem window_rank_moment {p q m n : ℕ} [Fact (Nat.Prime p)]
    (hq : 1 ≤ q) (hqp : q ≤ p)
    {D : Finset (Word p n)} {b : Domain D → Word p m}
    {offset : Domain D → Fin m → ℝ}
    (h : Preserves q b offset) (Q : Bilinear p m n)
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hinv : ∀ x : Domain D, Q (b x) (b x) + M (b x) + a = x.val) :
    ((D.card : ℚ) / p^m)^2 ≤ ∑ u : Word p m, windowNoise q u *
      (((2*q-1 : ℕ) : ℚ) / p)^(polarRank Q u) := by
  have hp : (0:ℚ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hq' : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hc := window_rank_defect hq hqp h Q M a hinv
  have hc' : ((D.card : ℚ) * q^m)^2 ≤ (p:ℚ)^m * ∑ u : Word p m,
      (noiseMultiplicity q u : ℚ) *
        ((((2*q-1 : ℕ) : ℚ))^(polarRank Q u) * (p:ℚ)^(m-polarRank Q u)) := by
    exact_mod_cast hc
  rw [div_pow]
  simp_rw [windowNoise, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  apply (div_le_div_iff₀ (pow_pos (pow_pos hp _) _) (pow_pos (pow_pos hq' _) _)).mpr
  rw [← mul_pow]
  refine hc'.trans_eq ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  have he : (p:ℚ)^(m-polarRank Q u) * p^(polarRank Q u) = p^m := by
    rw [← pow_add, Nat.sub_add_cancel (polarRank_le Q u)]
  rw [div_pow]
  have he' : ((p:ℚ)^m)^2 = p^(m-polarRank Q u) * p^(polarRank Q u) * p^m := by
    rw [he, pow_two]
  rw [he']
  field_simp

/-- The chart gives the rank tail, then the supplied mixing envelope gives an integer bias. -/
theorem chart_bias_of_mixing {p q m n : ℕ} [Fact (Nat.Prime p)]
    (hq : 1 ≤ q) (hpq : 2*q < p)
    {D : Finset (Word p n)} {b : Domain D → Word p m}
    {offset : Domain D → Fin m → ℝ}
    (h : Preserves q b offset) (Q : Bilinear p m n)
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hinv : ∀ x : Domain D, Q (b x) (b x) + M (b x) + a = x.val)
    (i j r t : ℕ)
    (hdefect : 2 / (p:ℚ)^i ≤ ((D.card:ℚ) / p^m)^2)
    (hcut : ((((2*q-1 : ℕ) : ℚ) / p)^r) ≤ 1 / (p:ℚ)^i)
    (hmix : ∀ x : Word p m, FiniteMass.iterate (windowNoise q) t x ≤ (p : ℚ)^j / p^m) :
    p^(2*m) ≤ p^(i*t+j+t*r) * polarZeroCount Q := by
  classical
  have hp : (0:ℚ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hqp : q ≤ p := by omega
  have hρ : (0:ℚ) ≤ ((2*q-1:ℕ):ℚ) / p := by positivity
  have hρ' : (((2*q-1:ℕ):ℚ) / p) ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    exact_mod_cast (show 2*q-1 ≤ p by omega)
  have hm := hdefect.trans (window_rank_moment hq hqp h Q M a hinv)
  rw [div_eq_mul_inv (2:ℚ), ← one_div] at hm
  have hh := FiniteMass.rank_tail (polarRank Q) (windowNoise q) _ _ r
    windowNoise_nonneg (windowNoise_sum hq hqp) hρ hρ' hm hcut
  obtain ⟨hN, hS, hD, hZ⟩ := FiniteMass.condition_facts (windowNoise q)
    (Finset.univ.filter fun u => polarRank Q u ≤ r) ((p:ℚ)^i)
    windowNoise_nonneg (pow_pos hp _) hh
  exact polar_bias_of_mixing Q _ (windowNoise q) i j r t hN windowNoise_nonneg hS hD
    (fun x hx => hZ x (by simpa [not_le] using hx)) hmix

end QuadraticInverse.Bias
