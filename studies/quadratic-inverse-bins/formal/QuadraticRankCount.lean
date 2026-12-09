import QuadraticWindowBias
import QuadraticSmoothing
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators

namespace QuadraticInverse.Bias
open ArbitraryAffine

/-- A rank-sized set of original coordinate evaluations separates a subspace. -/
theorem exists_pivot_coordinates {p n : ℕ} [Fact (Nat.Prime p)]
    (T : Submodule (ZMod p) (Word p n)) :
    ∃ piv : Fin (Module.finrank (ZMod p) T) → Fin n, Function.Injective piv ∧
      Function.Injective (fun x : T => fun j => x.val (piv j)) := by
  classical
  let K := ZMod p
  let ev (i : Fin n) : Module.Dual K T := (LinearMap.proj i).comp T.subtype
  have hspan : Submodule.span K (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    have hn : ∃ i : Fin n, x.val i ≠ 0 := by
      by_contra! h
      exact hx (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := hn
    exact ⟨ev i, Set.mem_range_self i, hi⟩
  obtain ⟨ι, j, hj, hjs, hli⟩ := exists_linearIndependent' K ev
  let : Finite ι := Finite.of_injective j hj
  let : Fintype ι := Fintype.ofFinite _
  let basis := Module.Basis.mk hli (hjs.trans hspan).ge
  have hc : Fintype.card ι = Module.finrank K T := by
    simpa only [Subspace.dual_finrank_eq] using (Module.finrank_eq_card_basis basis).symm
  let e : ι ≃ Fin (Module.finrank K T) := Fintype.equivFinOfCardEq hc
  refine ⟨j ∘ e.symm, hj.comp e.symm.injective, ?_⟩
  intro x y hxy
  have he : Module.Dual.eval K T x = Module.Dual.eval K T y := by
    apply basis.ext
    intro i
    have h := congrFun hxy (e i)
    simpa [basis, ev, Function.comp_def, Module.Dual.eval_apply] using h
  apply Subtype.ext
  funext i
  exact LinearMap.congr_fun he (ev i)

noncomputable def polarRank {p m n : ℕ} [Fact (Nat.Prime p)]
    (Q : Bilinear p m n) (u : Word p m) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (polar Q u))

theorem polarRank_zero {p m n : ℕ} [Fact (Nat.Prime p)] (Q : Bilinear p m n) :
    polarRank Q 0 = 0 := by
  have hz : polar Q 0 = 0 := by
    ext x j
    simp [polar]
  simp [polarRank, hz]

theorem polarRank_le {p m n : ℕ} [Fact (Nat.Prime p)] (Q : Bilinear p m n)
    (u : Word p m) : polarRank Q u ≤ m := by
  simpa [polarRank, Module.finrank_pi] using (polar Q u).finrank_range_le

theorem polarRank_add {p m n : ℕ} [Fact (Nat.Prime p)] (Q : Bilinear p m n)
    (u v : Word p m) : polarRank Q (u+v) ≤ polarRank Q u + polarRank Q v := by
  have he : polar Q (u+v) = polar Q u + polar Q v := by
    simp only [polar, map_add]
    abel
  unfold polarRank
  rw [he]
  calc
    _ ≤ Module.finrank (ZMod p)
        ↥((polar Q u).range ⊔ (polar Q v).range : Submodule (ZMod p) (Word p n)) :=
      Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (polar Q u).range (polar Q v).range
      omega

theorem polar_zero_fiber {p m n : ℕ} [Fact (Nat.Prime p)] (Q : Bilinear p m n)
    (u : Word p m) :
    (Finset.univ.filter fun v => polar Q u v = 0).card = p^(m - polarRank Q u) := by
  classical
  let A := polar Q u
  let S := Finset.univ.filter fun v => A v = 0
  let e : S ≃ A.ker :=
    { toFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
      invFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at h
  have hr := A.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  have hk : Module.finrank (ZMod p) A.ker = m - polarRank Q u := by
    change Module.finrank (ZMod p) A.ker = m - Module.finrank (ZMod p) A.range
    omega
  rw [hk] at h
  exact h

noncomputable def polarZeroCount {p m n : ℕ} [NeZero p] (Q : Bilinear p m n) : ℕ :=
  ∑ u : Word p m, (Finset.univ.filter fun v => polar Q u v = 0).card

theorem polarZeroCount_eq_card {p m n : ℕ} [NeZero p] (Q : Bilinear p m n) :
    polarZeroCount Q =
      (Finset.univ.filter fun uv : Word p m × Word p m => polar Q uv.1 uv.2 = 0).card := by
  classical
  let S := Finset.univ.filter fun uv : Word p m × Word p m => polar Q uv.1 uv.2 = 0
  let T (u : Word p m) := Finset.univ.filter fun v => polar Q u v = 0
  let e : (Σ u, T u) ≃ S :=
    { toFun := fun x => ⟨(x.1, x.2.val), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2.property).2⟩⟩
      invFun := fun x => ⟨x.val.1, ⟨x.val.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.property).2⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_sigma, Fintype.card_coe, polarZeroCount, S, T]
    using Fintype.card_congr e

/-- Translate a count of low-rank directions into a lower bound on polar zeros. -/
theorem polar_zero_lower {p m n : ℕ} [Fact (Nat.Prime p)] (Q : Bilinear p m n)
    (d : ℕ) :
    (Finset.univ.filter fun u => polarRank Q u ≤ d).card * p^m ≤
      p^d * polarZeroCount Q := by
  classical
  let L : Finset (Word p m) := Finset.univ.filter fun u => polarRank Q u ≤ d
  have h (u : Word p m) (hu : u ∈ L) :
      p^m ≤ p^d * (Finset.univ.filter fun v => polar Q u v = 0).card := by
    have h₁ := (Finset.mem_filter.mp hu).2
    have h₂ := polarRank_le Q u
    rw [polar_zero_fiber, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos (by omega)
  calc
    _ = ∑ _u ∈ L, p^m := by simp [L, Nat.mul_comm]
    _ ≤ ∑ u ∈ L, p^d * (Finset.univ.filter fun v => polar Q u v = 0).card :=
      Finset.sum_le_sum h
    _ ≤ _ := by
      rw [← Finset.mul_sum, polarZeroCount]
      exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ L))

/-- End of the bias calculation once the noise and mixing bounds are supplied. -/
theorem polar_bias_of_mixing {p m n : ℕ} [Fact (Nat.Prime p)] (Q : Bilinear p m n)
    (f F : Word p m → ℚ) (i j r t : ℕ)
    (hf : ∀ x, 0 ≤ f x) (hF : ∀ x, 0 ≤ F x)
    (hfs : ∑ x : Word p m, f x = 1) (hle : ∀ x, f x ≤ (p : ℚ)^i * F x)
    (hs : ∀ x, r < polarRank Q x → f x = 0)
    (hmix : ∀ x, FiniteMass.iterate F t x ≤ (p : ℚ)^j / p^m) :
    p^(2*m) ≤ p^(i*t+j+t*r) * polarZeroCount Q := by
  have hp : (0:ℚ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have h := FiniteMass.low_rank_count (polarRank Q) (polarRank_zero Q)
    (polarRank_add Q) f F ((p:ℚ)^i) ((p:ℚ)^j / p^m) (pow_nonneg hp.le _)
    hf hF hfs hle r t hs hmix
  rw [← mul_div_assoc, ← mul_div_assoc, ← pow_mul, ← pow_add] at h
  have h' := (le_div_iff₀ (pow_pos hp m)).mp h
  rw [one_mul, mul_comm] at h'
  have hc : p^m ≤ p^(i*t+j) * (Finset.univ.filter fun u => polarRank Q u ≤ t*r).card := by
    exact_mod_cast h'
  calc
    p^(2*m) = p^m * p^m := by rw [two_mul, pow_add]
    _ ≤ p^(i*t+j) * ((Finset.univ.filter fun u => polarRank Q u ≤ t*r).card * p^m) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hc
    _ ≤ p^(i*t+j) * (p^(t*r) * polarZeroCount Q) :=
      Nat.mul_le_mul_left _ (polar_zero_lower Q (t*r))
    _ = _ := by rw [← Nat.mul_assoc, ← pow_add]

end QuadraticInverse.Bias
