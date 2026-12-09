import FrozenNativeChart
import ArbitraryAffineInformation
import ArbitraryAffineProof

namespace QuadraticInverse

open ArbitraryAffine (Domain Word)

private theorem informationFinset {p l : ℕ} [Fact (Nat.Prime p)]
    (V : Submodule (ZMod p) (Word p l)) :
    ∃ S : Finset (Fin l), S.card = Module.finrank (ZMod p) V ∧
      Function.Injective (fun x : V => restrictAxes S x.val) := by
  obtain ⟨ι, hi⟩ := ArbitraryAffine.information_coordinates V
  let S := Finset.univ.image ι
  refine ⟨S, ?_, ?_⟩
  · dsimp only [S]
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
  · intro x y h
    apply hi
    funext j
    have hj : ι j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact congrFun h ⟨ι j, hj⟩

/-- Rank and density bounds for an ambient affine inverse, using only
original source axes and the complementary original bin axes. -/
theorem affine_inverse_transport {p q n m : ℕ} [Fact (Nat.Prime p)]
    {D : Finset (Word p n)} (b : Domain D → Word p m)
    (offset : Domain D → Fin m → ℝ) (hq : 2 ≤ q) (hpq : 2 * q < p)
    (hp : Preserves q b offset) (A : Word p m →ₗ[ZMod p] Word p n)
    (a : Word p n) (hA : ∀ x : Domain D, A (b x) + a = x.val) :
    let k := Module.finrank (ZMod p) A.range
    D.card ≤ p ^ k ∧
      ∃ T : ℕ, D.card ≤ p ^ (m - k) * T ∧
        T ^ (ArbitraryAffine.K p) * p ^ k ≤ p ^ (ArbitraryAffine.K p * k) ∧
        (0 < D.card → 0 < T) := by
  let k := Module.finrank (ZMod p) A.range
  change D.card ≤ p ^ k ∧
      ∃ T : ℕ, D.card ≤ p ^ (m - k) * T ∧
        T ^ (ArbitraryAffine.K p) * p ^ k ≤ p ^ (ArbitraryAffine.K p * k) ∧
        (0 < D.card → 0 < T)
  obtain ⟨S, hS, hk⟩ := informationFinset A.ker
  obtain ⟨R, hR, hr⟩ := informationFinset A.range
  obtain ⟨D₂, b₂, L₂, offset₂, hcount, hpres⟩ :=
    exists_native_square_chart b offset (by omega) hp A a hA S R hS hR hk hr
  refine ⟨card_le_pow_rank b A a hA, D₂.card, hcount, ?_, ?_⟩
  · exact ArbitraryAffine.square_bound p q k hq hpq D₂ b₂ L₂ offset₂ hpres
  · intro hD
    by_contra! hT
    have he : D₂.card = 0 := Nat.eq_zero_of_le_zero hT
    rw [he, mul_zero] at hcount
    omega

end QuadraticInverse
