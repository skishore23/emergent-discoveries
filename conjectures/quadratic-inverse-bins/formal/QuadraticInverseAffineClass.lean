import QuadraticInverseAffineSlice
import QuadraticNoise

namespace QuadraticInverse

open ArbitraryAffine (Domain Word)

theorem bias_polar_eq {p m n : ℕ} [Fact (Nat.Prime p)] (Q : Bias.Bilinear p m n) (u : Word p m) :
    Bias.polar Q u = polar Q u := rfl

theorem bias_zeroCount_eq {p m n : ℕ} [Fact (Nat.Prime p)] (Q : Bias.Bilinear p m n) :
    Bias.polarZeroCount Q = (zeroPairs (polar Q)).card := by
  rw [Bias.polarZeroCount_eq_card]
  congr 1
  ext uv
  rw [mem_zeroPairs]
  constructor
  · intro hu
    exact (Finset.mem_filter.mp hu).2
  · intro hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩

theorem bin_injective_of_inverse {p n m : ℕ} {D : Finset (Word p n)}
    {b : Domain D → Word p m} (F : Word p m → Word p n)
    (h : ∀ x, F (b x) = x.val) : Function.Injective b := by
  intro x y he
  exact Subtype.ext ((h x).symm.trans ((congrArg F he).trans (h y)))

def restrictBins {p n m : ℕ} {D E : Finset (Word p n)} (hED : E ⊆ D)
    (b : Domain D → Word p m) (x : Domain E) : Word p m :=
  b (ArbitraryAffine.includeDomain hED x)

def restrictOffsets {p n m : ℕ} {D E : Finset (Word p n)} (hED : E ⊆ D)
    (o : Domain D → Fin m → ℝ) (x : Domain E) (j : Fin m) : ℝ :=
  o (ArbitraryAffine.includeDomain hED x) j

theorem preserves_restrict {p q n m : ℕ} {D E : Finset (Word p n)} (hED : E ⊆ D)
    {b : Domain D → Word p m} {o : Domain D → Fin m → ℝ} (h : Preserves q b o) :
    Preserves q (restrictBins hED b) (restrictOffsets hED o) := by
  exact ⟨fun x j => h.1 (ArbitraryAffine.includeDomain hED x) j,
    fun x y hxy => h.2 (ArbitraryAffine.includeDomain hED x)
      (ArbitraryAffine.includeDomain hED y) hxy⟩

/-- The bin-level affine class is realized by an original subdomain. The
retained position is exactly the original position of the included word. -/
theorem affine_class_from_bias {p q n m : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p)
    {D : Finset (Word p n)} {b : Domain D → Word p m}
    {o : Domain D → Fin m → ℝ} (hpchart : Preserves q b o)
    (Q : Bias.Bilinear p m n) (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hinv : ∀ x, Q (b x) (b x) + M (b x) + a = x.val)
    (e : ℕ) (hbias : p^(2*m) ≤ p^e * Bias.polarZeroCount Q) :
    ∃ (D₁ : Finset (Word p n)) (hD₁ : D₁ ⊆ D)
      (A : Word p m →ₗ[ZMod p] Word p n) (c : Word p n),
      D.card ≤ p^(9*(e+1)) * D₁.card ∧
      Preserves q (restrictBins hD₁ b) (restrictOffsets hD₁ o) ∧
      ∀ x : Domain D₁, A (restrictBins hD₁ b x) + c = x.val := by
  classical
  have hinj : Function.Injective b := bin_injective_of_inverse
    (fun y => Q y y + M y + a) hinv
  let B := Finset.univ.image b
  have hB : B.card = D.card := by simp [B, Finset.card_image_of_injective _ hinj]
  obtain ⟨B₁, A, c, hB₁, hcount, hlinear⟩ :=
    word_affine_slice hp Q B e (by simpa only [bias_zeroCount_eq] using hbias)
  let T := Finset.univ.filter (fun x : Domain D => b x ∈ B₁)
  let D₁ := T.image Subtype.val
  have hD₁ : D₁ ⊆ D := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact x.property
  have himage : T.image b = B₁ := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hB₁ hy)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have he : D₁.card = B₁.card := by
    rw [← himage, Finset.card_image_of_injective _ hinj,
      show D₁.card = T.card from Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨D₁, hD₁, A + M, c + a, by simpa only [hB, ← he] using hcount,
    preserves_restrict hD₁ hpchart, ?_⟩
  intro x
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.property
  have hy' : y = ArbitraryAffine.includeDomain hD₁ x := Subtype.ext hyx
  have hf := hlinear (b y) (Finset.mem_filter.mp hy).2
  have hh := hinv y
  rw [hf, hyx] at hh
  change A (b (ArbitraryAffine.includeDomain hD₁ x)) +
    M (b (ArbitraryAffine.includeDomain hD₁ x)) + (c + a) = x.val
  rw [← hy', ← hh]
  abel

end QuadraticInverse
