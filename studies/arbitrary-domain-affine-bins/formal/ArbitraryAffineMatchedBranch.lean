import ArbitraryAffineInformation

namespace ArbitraryAffine

variable {p n : ℕ} [Fact (Nat.Prime p)]

/-- The part of a low-rank correction needed by the chart argument. The matrix
step supplies the correction, matching, and nonzero singleton coefficients. -/
structure MatchedCorrection (T : Word p n →ₗ[ZMod p] Word p n) (h : ℕ) where
  correction : Word p n →ₗ[ZMod p] Word p n
  source : Fin h ↪ Fin n
  output : Fin h ↪ Fin n
  coefficient : Fin h → ZMod p
  coefficient_ne : ∀ i, coefficient i ≠ 0
  equation : ∀ y i, T y (source i) =
    coefficient i * y (output i) + correction y (source i)

def MatchedCorrection.ofDecomposition {h : ℕ}
    {T S Q : Word p n →ₗ[ZMod p] Word p n} (he : T = S + Q)
    (source output : Fin h ↪ Fin n) (c : Fin h → ZMod p) (hc : ∀ i, c i ≠ 0)
    (hS : ∀ x i, S x (source i) = c i * x (output i)) : MatchedCorrection T h where
  correction := Q
  source := source
  output := output
  coefficient := c
  coefficient_ne := hc
  equation x i := by
    rw [he]
    change S x (source i) + Q x (source i) = _
    rw [hS]

theorem matched_correction_bound {q h₀ : ℕ} (hq : 2 ≤ q) (hpq : 2*q < p)
    (D : Finset (Word p n)) (b : Word p n)
    (L : Word p n ≃ₗ[ZMod p] Word p n) (off : Domain D → Fin n → ℝ)
    (h : Preserves q b L.toLinearMap off) (M : MatchedCorrection L.symm.toLinearMap h₀) :
    D.card * q^(n-h₀) ≤
      p^(Module.finrank (ZMod p) (LinearMap.range M.correction) + 2*(n-h₀)) * (p-1)^h₀ := by
  classical
  let W := LinearMap.range M.correction
  let _ : Fintype W := Fintype.ofFinite W
  let S := Finset.univ \ Finset.univ.image M.source
  have hS : S.card = n-h₀ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ M.source.injective]
    simp
  let f (x : Word p n) : W × (↑S → ZMod p) :=
    (M.correction.rangeRestrict (L x), fun i => x i.val)
  have hY : Fintype.card (W × (↑S → ZMod p)) =
      p^(Module.finrank (ZMod p) W + (n-h₀)) := by
    simp [Fintype.card_prod, card_word_submodule, ZMod.card, hS, pow_add]
  obtain ⟨z, hz⟩ := exists_large_value_fiber D f
  let E := D.filter (fun x => f x = z)
  have hED : E ⊆ D := Finset.filter_subset _ _
  have he (x : Domain E) : f x.val = z := (Finset.mem_filter.mp x.property).2
  have hf (x y : Domain E) (j : Fin n) (hj : j ∉ Set.range M.source) : x.val j = y.val j := by
    have hjs : j ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hh => by
      obtain ⟨i, _, hh⟩ := Finset.mem_image.mp hh
      exact hj ⟨i, hh⟩⟩
    exact congrFun (congrArg Prod.snd ((he x).trans (he y).symm)) ⟨j, hjs⟩
  let e (i : Fin h₀) : ZMod p ≃ ZMod p :=
    { toFun := fun x => b (M.output i) + (x - z.1.val (M.source i)) / M.coefficient i
      invFun := fun y => M.coefficient i * (y - b (M.output i)) + z.1.val (M.source i)
      left_inv := fun x => by
        dsimp
        field_simp [M.coefficient_ne i]
        ring
      right_inv := fun y => by
        dsimp
        field_simp [M.coefficient_ne i]
        ring }
  have hb (x : Domain E) (i : Fin h₀) :
      bin b L.toLinearMap (includeDomain hED x) (M.output i) = e i (x.val (M.source i)) := by
    have hcorr : M.correction (L x.val) = z.1.val :=
      congrArg Subtype.val (congrArg Prod.fst (he x))
    have heq := M.equation (L x.val) i
    change L.symm (L x.val) (M.source i) = _ at heq
    rw [L.symm_apply_apply, hcorr] at heq
    change b (M.output i) + L x.val (M.output i) =
      b (M.output i) + (x.val (M.source i) - z.1.val (M.source i)) / M.coefficient i
    rw [heq, add_sub_cancel_right, mul_comm (M.coefficient i), mul_div_cancel_right₀ _ (M.coefficient_ne i)]
  have hc := matched_window_cost hq hpq h hED M.source M.output e hf hb
  have hz' : D.card ≤ p^(Module.finrank (ZMod p) W + (n-h₀)) * E.card := by
    rw [hY] at hz
    exact hz
  calc
    _ ≤ (p^(Module.finrank (ZMod p) W + (n-h₀)) * E.card) * q^(n-h₀) :=
      Nat.mul_le_mul_right _ hz'
    _ = p^(Module.finrank (ZMod p) W + (n-h₀)) * (E.card * q^(n-h₀)) := by ring
    _ ≤ p^(Module.finrank (ZMod p) W + (n-h₀)) * ((p-1)^h₀ * p^(n-h₀)) :=
      Nat.mul_le_mul_left _ hc
    _ = _ := by
      rw [two_mul, ← add_assoc, pow_add]
      ring

theorem matched_branch_coarse {p q n h s k a : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hh : h ≤ n) (hs : n-h ≤ s) (hk : s ≤ 3*k)
    (ha : a * q^(n-h) ≤ p^(s+2*(n-h)) * (p-1)^h) :
    a ≤ p^(9*k) * (p-1)^n := by
  have hq' := Nat.one_le_pow (n-h) q hq
  have h₁ : a ≤ a * q^(n-h) := by simpa using Nat.mul_le_mul_left a hq'
  have h₂ : p^(s+2*(n-h)) ≤ p^(9*k) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : (p-1)^h ≤ (p-1)^n := Nat.pow_le_pow_right (by omega) hh
  exact h₁.trans (ha.trans (Nat.mul_le_mul h₂ h₃))

end ArbitraryAffine
