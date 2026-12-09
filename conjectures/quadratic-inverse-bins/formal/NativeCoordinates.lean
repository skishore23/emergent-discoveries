import QuadraticInverseSpec
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace QuadraticInverse

open ArbitraryAffine (Domain Word)

section Coordinates

variable {F : Type*} [Field F] {m n : ℕ}

/-- Restriction to a set of original axes. -/
def restrictAxes {l : ℕ} (S : Finset (Fin l)) : (Fin l → F) →ₗ[F] (↥S → F) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension by zero on the original axes outside the chosen set. -/
def extendAxes {l : ℕ} (S : Finset (Fin l)) : (↥S → F) →ₗ[F] (Fin l → F) where
  toFun x i := if hi : i ∈ S then x ⟨i, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  map_smul' c x := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]

@[simp] theorem restrictAxes_apply {l : ℕ} (S : Finset (Fin l))
    (x : Fin l → F) (i : S) : restrictAxes S x i = x i := rfl

@[simp] theorem extendAxes_apply {l : ℕ} (S : Finset (Fin l))
    (x : S → F) (i : Fin l) :
    extendAxes S x i = if hi : i ∈ S then x ⟨i, hi⟩ else 0 := rfl

@[simp] theorem restrict_extend {l : ℕ} (S : Finset (Fin l)) (x : S → F) :
    restrictAxes S (extendAxes S x) = x := by
  funext i
  simp [i.property]

theorem split_axes {l : ℕ} (S : Finset (Fin l)) (x : Fin l → F) :
    extendAxes S (restrictAxes S x) + extendAxes Sᶜ (restrictAxes Sᶜ x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

def nativeMinor (A : (Fin m → F) →ₗ[F] (Fin n → F))
    (S : Finset (Fin m)) (R : Finset (Fin n)) : (↥Sᶜ → F) →ₗ[F] (R → F) :=
  (restrictAxes R).comp (A.comp (extendAxes Sᶜ))

theorem nativeMinor_bijective (A : (Fin m → F) →ₗ[F] (Fin n → F))
    (S : Finset (Fin m)) (R : Finset (Fin n))
    (hS : S.card = Module.finrank F A.ker)
    (hR : R.card = Module.finrank F A.range)
    (hk : Function.Injective (fun z : A.ker => restrictAxes S z.val))
    (hr : Function.Injective (fun z : A.range => restrictAxes R z.val)) :
    Function.Bijective (nativeMinor A S R) := by
  have hinj : Function.Injective (nativeMinor A S R) := by
    intro u v he
    let x := extendAxes Sᶜ u - extendAxes Sᶜ v
    have hAx : A (extendAxes Sᶜ u) = A (extendAxes Sᶜ v) := by
      have h : (⟨A (extendAxes Sᶜ u), LinearMap.mem_range_self A _⟩ : A.range) =
          ⟨A (extendAxes Sᶜ v), LinearMap.mem_range_self A _⟩ := hr he
      exact congrArg Subtype.val h
    have hx : x ∈ A.ker := by simp [x, LinearMap.mem_ker, hAx]
    have hz : restrictAxes S x = 0 := by
      funext i
      simp [x, Pi.sub_apply, i.property]
    have hzero : x = 0 := by
      have h : (⟨x,hx⟩ : A.ker) = 0 := hk hz
      exact congrArg Subtype.val h
    have hext : extendAxes Sᶜ u = extendAxes Sᶜ v := sub_eq_zero.mp hzero
    simpa only [restrict_extend] using congrArg (restrictAxes Sᶜ) hext
  have hdim : Module.finrank F (↥Sᶜ → F) = Module.finrank F (R → F) := by
    have hsum := A.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hR, ← hS] at hsum
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_compl, Fintype.card_fin]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

theorem nativeMinor_fiber (A : (Fin m → F) →ₗ[F] (Fin n → F))
    (S : Finset (Fin m)) (R : Finset (Fin n)) (a : Fin n → F) (z : Fin m → F) :
    restrictAxes R (A z + a) =
      nativeMinor A S R (restrictAxes Sᶜ z) +
        restrictAxes R (A (extendAxes S (restrictAxes S z)) + a) := by
  conv_lhs => rw [← split_axes S z]
  simp only [nativeMinor, LinearMap.comp_apply, map_add]
  abel

end Coordinates

theorem card_le_pow_rank {p n m : ℕ} [Fact (Nat.Prime p)]
    {D : Finset (Word p n)} (b : Domain D → Word p m)
    (A : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hA : ∀ x : Domain D, A (b x) + a = x.val) :
    D.card ≤ p ^ Module.finrank (ZMod p) A.range := by
  classical
  let c (x : Domain D) : A.range := ⟨A (b x), LinearMap.mem_range_self A _⟩
  have hi : Function.Injective c := by
    intro x y h
    apply Subtype.ext
    rw [← hA x, ← hA y]
    exact congrArg (fun z : A.range => z.val + a) h
  have hc := Fintype.card_le_of_injective c hi
  have hcard : Fintype.card A.range = p ^ Module.finrank (ZMod p) A.range := by
    rw [Fintype.card_congr (Module.finBasis (ZMod p) A.range).equivFun.toEquiv]
    simp [ZMod.card]
  rwa [Fintype.card_coe, hcard] at hc

end QuadraticInverse
