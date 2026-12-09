import SemilinearSquareCombinatorics
import SemilinearSquareField

namespace SemilinearSquare

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def exponentDifference {m : ℕ} (i j : Fin m) : Fin m :=
  if h : i.val ≤ j.val then ⟨j.val - i.val, lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩
  else ⟨j.val + m - i.val, by have := i.isLt; have := j.isLt; omega⟩

theorem exponentDifference_add {m : ℕ} (i j : Fin m) :
    (exponentDifference i j).val + i.val = j.val ∨
      (exponentDifference i j).val + i.val = m + j.val := by
  unfold exponentDifference
  split <;> rename_i h
  · left
    exact Nat.sub_add_cancel h
  · right
    have := i.isLt
    dsimp
    omega

theorem iterateFrobenius_card_degree {m : ℕ} (hK : Fintype.card K = 2 ^ m) (x : K) :
    iterateFrobenius K 2 m x = x := by
  rw [iterateFrobenius_def, ← hK, FiniteField.pow_card]

theorem relative_apply {m : ℕ} (hK : Fintype.card K = 2 ^ m)
    (a b : K → K) (e : K → Fin m) (ha : ∀ x, a x ≠ 0) (x z y : K) :
    let f := localTable a b e
    let h := row_injective a b e ha
    let r := (exponentDifference (e x) (e z)).val
    let A := a z / (a x) ^ (2 ^ r)
    ((rowEquiv f h x).symm.trans (rowEquiv f h z)) y =
      A * y ^ (2 ^ r) + (b z - A * (b x) ^ (2 ^ r)) := by
  dsimp only
  let f := localTable a b e
  let h := row_injective a b e ha
  let r := (exponentDifference (e x) (e z)).val
  let A := a z / (a x) ^ (2 ^ r)
  let t := (rowEquiv f h x).symm y
  have ht : f x t = y := (rowEquiv f h x).apply_symm_apply _
  have hpow : iterateFrobenius K 2 r (iterateFrobenius K 2 (e x).val t) =
      iterateFrobenius K 2 (e z).val t := by
    rw [← iterateFrobenius_add_apply]
    rcases exponentDifference_add (e x) (e z) with he | he
    · rw [he]
    · rw [he, iterateFrobenius_add_apply, iterateFrobenius_card_degree hK]
  change f z t = A * y ^ (2 ^ r) + (b z - A * (b x) ^ (2 ^ r))
  rw [← ht]
  change a z * t ^ (2 ^ (e z).val) + b z =
    A * (a x * t ^ (2 ^ (e x).val) + b x) ^ (2 ^ r) + (b z - A * (b x) ^ (2 ^ r))
  simp only [add_pow_char_pow, mul_pow]
  rw [show (t ^ (2 ^ (e x).val)) ^ (2 ^ r) = t ^ (2 ^ (e z).val) from hpow]
  have hA : A * (a x) ^ (2 ^ r) = a z := div_mul_cancel₀ _ (pow_ne_zero _ (ha x))
  linear_combination -(t ^ (2 ^ (e z).val)) * hA


theorem relatives_have_exponent [DecidableEq K] {m : ℕ}
    (hK : Fintype.card K = 2 ^ m) (a b : K → K) (e : K → Fin m) (ha : ∀ x, a x ≠ 0) :
    let f := localTable a b e
    let hf := row_injective a b e ha
    ∃ tag : (K ≃ K) → Fin m, ∀ h ∈ relatives f hf, ∃ A B : K,
      A ≠ 0 ∧ ∀ y, h y = A * y ^ (2 ^ (tag h).val) + B := by
  classical
  dsimp only
  let f := localTable a b e
  let hf := row_injective a b e ha
  have he (h : K ≃ K) (hh : h ∈ relatives f hf) :
      ∃ r : Fin m, ∃ A B : K, A ≠ 0 ∧ ∀ y, h y = A * y ^ (2 ^ r.val) + B := by
    obtain ⟨⟨x, z⟩, _, rfl⟩ := Finset.mem_image.mp hh
    let r := exponentDifference (e x) (e z)
    let A := a z / (a x) ^ (2 ^ r.val)
    exact ⟨r, A, b z - A * (b x) ^ (2 ^ r.val),
      div_ne_zero (ha z) (pow_ne_zero _ (ha x)), relative_apply hK a b e ha x z⟩
  let tag (h : K ≃ K) : Fin m :=
    if hh : h ∈ relatives f hf then Classical.choose (he h hh) else e 0
  refine ⟨tag, ?_⟩
  intro h hh
  have hh' : h ∈ relatives f hf := hh
  simpa only [tag, dite_eq_left hh'] using Classical.choose_spec (he h hh')

end SemilinearSquare
