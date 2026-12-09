import QuadraticInverseSelection
import ArbitraryAffineRestrictions

namespace QuadraticInverse

open Module LinearMap

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {Y X : Type*} [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y]
variable [AddCommGroup X] [Module (ZMod p) X] [Fintype X]

theorem codim_inf_le (D E : Submodule (ZMod p) Y) :
    codim (D ⊓ E : Submodule (ZMod p) Y) ≤ codim D + codim E := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq D E
  have hs := Submodule.finrank_le (D ⊔ E : Submodule (ZMod p) Y)
  have hD := D.finrank_quotient_add_finrank
  have hE := E.finrank_quotient_add_finrank
  have hi := (D ⊓ E).finrank_quotient_add_finrank
  change codim D + finrank (ZMod p) D = finrank (ZMod p) Y at hD
  change codim E + finrank (ZMod p) E = finrank (ZMod p) Y at hE
  change codim (D ⊓ E : Submodule (ZMod p) Y) + finrank (ZMod p) (D ⊓ E : Submodule (ZMod p) Y)
    = finrank (ZMod p) Y at hi
  omega

/-- A common coset and a common quadratic residual give a single ambient
affine formula on the retained bins. -/
theorem affine_slice_of_compression (hp : 2 < p) (Q : Y →ₗ[ZMod p] Y →ₗ[ZMod p] X)
    (B : Finset Y) (D E : Submodule (ZMod p) Y) (W : Submodule (ZMod p) X)
    (hP : ∀ u ∈ D, ∀ v ∈ E, polar Q u v ∈ W) :
    ∃ (B₁ : Finset Y) (A : Y →ₗ[ZMod p] X) (a : X),
      B₁ ⊆ B ∧ B.card ≤ p^(codim D + codim E + finrank (ZMod p) W) * B₁.card ∧
      ∀ y ∈ B₁, Q y y = A y + a := by
  classical
  let Z : Submodule (ZMod p) Y := D ⊓ E
  let _ : Fintype (Y ⧸ Z) := Fintype.ofFinite _
  let _ : Fintype W := Fintype.ofFinite _
  obtain ⟨v₀, hv₀⟩ := ArbitraryAffine.exists_large_value_fiber B Z.mkQ
  let B₀ := B.filter (fun y => Z.mkQ y = v₀)
  obtain ⟨y₀, hy₀⟩ := Z.mkQ_surjective v₀
  have hcoset (y : Y) (hy : y ∈ B₀) : y-y₀ ∈ Z := by
    have he := (Finset.mem_filter.mp hy).2
    apply (Submodule.Quotient.mk_eq_zero Z).mp
    change Z.mkQ (y-y₀) = 0
    rw [map_sub, he, hy₀, sub_self]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [← Nat.cast_ofNat, ZMod.val_natCast_of_lt hp, ZMod.val_zero] at hh
    omega
  have hquad (y : Y) (hy : y ∈ B₀) : Q (y-y₀) (y-y₀) ∈ W := by
    have hz := hcoset y hy
    have hh := hP (y-y₀) hz.1 (y-y₀) hz.2
    have he : ((2 : ZMod p)⁻¹) • polar Q (y-y₀) (y-y₀) = Q (y-y₀) (y-y₀) := by
      change ((2 : ZMod p)⁻¹) • (Q (y-y₀) (y-y₀) + Q (y-y₀) (y-y₀)) = _
      rw [← two_smul (ZMod p), smul_smul, inv_mul_cancel₀ htwo, one_smul]
    exact he ▸ W.smul_mem _ hh
  let f (y : Y) : W :=
    if hy : Q (y-y₀) (y-y₀) ∈ W then ⟨Q (y-y₀) (y-y₀), hy⟩ else 0
  obtain ⟨w, hw⟩ := ArbitraryAffine.exists_large_value_fiber B₀ f
  let B₁ := B₀.filter (fun y => f y = w)
  have h₀ : B.card ≤ p^codim Z * B₀.card := by
    rw [card_module (p := p) (Y ⧸ Z)] at hv₀
    exact hv₀
  have h₁ : B₀.card ≤ p^finrank (ZMod p) W * B₁.card := by
    rw [card_module (p := p) W] at hw
    exact hw
  refine ⟨B₁, Q y₀ + Q.flip y₀, w.val - Q y₀ y₀,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · calc
      B.card ≤ p^codim Z * B₀.card := h₀
      _ ≤ p^codim Z * (p^finrank (ZMod p) W * B₁.card) := Nat.mul_le_mul_left _ h₁
      _ = p^(codim Z + finrank (ZMod p) W) * B₁.card := by rw [pow_add, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (NeZero.pos p) (Nat.add_le_add_right (codim_inf_le D E) _))
  · intro y hy
    obtain ⟨hy₀', hf⟩ := Finset.mem_filter.mp hy
    have hw' : Q (y-y₀) (y-y₀) = w.val := by
      have hh := congrArg Subtype.val hf
      simpa only [f, dite_eq_left (hquad y hy₀')] using hh
    change Q y y = (Q y₀ y + Q y y₀) + (w.val - Q y₀ y₀)
    rw [← hw']
    simp only [map_sub, LinearMap.sub_apply]
    abel

theorem word_affine_slice (hp : 2 < p) {m n : ℕ}
    (Q : ArbitraryAffine.Word p m →ₗ[ZMod p] ArbitraryAffine.Word p m →ₗ[ZMod p]
      ArbitraryAffine.Word p n) (B : Finset (ArbitraryAffine.Word p m)) (e : ℕ)
    (hzero : p^(2*m) ≤ p^e * (zeroPairs (polar Q)).card) :
    ∃ (B₁ : Finset (ArbitraryAffine.Word p m))
      (A : ArbitraryAffine.Word p m →ₗ[ZMod p] ArbitraryAffine.Word p n)
      (a : ArbitraryAffine.Word p n),
      B₁ ⊆ B ∧ B.card ≤ p^(9*(e+1)) * B₁.card ∧ ∀ y ∈ B₁, Q y y = A y + a := by
  obtain ⟨D, E, W, hdim, hp'⟩ := word_polar_compress hp Q e hzero
  obtain ⟨B₁, A, a, hb, hcard, he⟩ := affine_slice_of_compression hp Q B D E W hp'
  exact ⟨B₁, A, a, hb,
    hcard.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos p) hdim)), he⟩

end QuadraticInverse
