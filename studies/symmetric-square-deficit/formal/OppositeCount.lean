import SquareCounts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace SymmetricSquare

open Finset
open scoped BigOperators

variable {n : ℕ} (f : Fin n → Fin n → Fin n)

def fiber (a : Fin n) : Finset (Cell n) :=
  univ.filter fun p => f p.1 p.2 = a

theorem opposite_card :
    (opposite f).card = ∑ a : Fin n, (fiber f a).card ^ 2 := by
  have hf := card_eq_sum_card_fiberwise
    (f := fun i : Quad n => f i.1 i.2.2.1)
    (s := opposite f) (t := univ) (fun _ _ => mem_univ _)
  rw [hf]
  apply sum_congr rfl
  intro a _
  rw [pow_two, ← card_product]
  apply card_nbij' (fun i => ((i.1,i.2.2.1),(i.2.1,i.2.2.2)))
    (fun p => (p.1.1,p.2.1,p.1.2,p.2.2))
  · intro i hi
    simp [opposite, fiber] at hi ⊢
    exact ⟨hi.2, hi.1.symm.trans hi.2⟩
  · intro p hp
    simp [opposite, fiber] at hp ⊢
    exact ⟨hp.1.trans hp.2.symm, hp.1⟩
  · intro i _
    rfl
  · intro p _
    rfl

theorem opposite_card_ge (hn : 0 < n) : n ^ 3 ≤ (opposite f).card := by
  have hm : ∑ a : Fin n, (fiber f a).card = n ^ 2 := by
    unfold fiber
    rw [← card_eq_sum_card_fiberwise (f := fun p : Cell n => f p.1 p.2)
      (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    simp [Cell, Fintype.card_prod, pow_two]
  rw [opposite_card]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
    (fun a => (fiber f a).card) (fun _ => (1 : ℕ))
  simp [hm] at hc
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * n ^ 3 = (n ^ 2) ^ 2 := by ring
    _ ≤ (∑ a : Fin n, (fiber f a).card ^ 2) * n := hc
    _ = _ := Nat.mul_comm _ _

theorem anti_lower (hn : 0 < n) :
    n ^ 3 ≤ (anti f).card + (rowRepeat f).card + (colRepeat f).card + n ^ 2 := by
  let rowBad := (rowRepeat f).image fun i => (i.1,i.1,i.2.1,i.2.2)
  let colBad := (colRepeat f).image fun i => (i.2.1,i.2.2,i.1,i.1)
  let both := (univ : Finset (Cell n)).image fun p => (p.1,p.1,p.2,p.2)
  have hs : opposite f ⊆ anti f ∪ rowBad ∪ colBad ∪ both := by
    rintro ⟨x,z,y,w⟩ hi
    have he : f x y = f z w := (mem_filter.mp hi).2
    by_cases hx : x = z
    · subst z
      by_cases hy : y = w
      · subst w
        exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨(x,y,w), by simp [rowRepeat, hy, he], rfl⟩)))
    · by_cases hy : y = w
      · subst w
        exact mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨(y,x,z), by simp [colRepeat, hx, he], rfl⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_inter.mpr ⟨by simp [interior, hx, hy], hi⟩)))
  have h1 := (opposite_card_ge f hn).trans (card_le_card hs)
  have h2 := card_union_le (anti f ∪ rowBad ∪ colBad) both
  have h3 := card_union_le (anti f ∪ rowBad) colBad
  have h4 := card_union_le (anti f) rowBad
  have h5 : rowBad.card ≤ (rowRepeat f).card := card_image_le
  have h6 : colBad.card ≤ (colRepeat f).card := card_image_le
  have h7 : both.card ≤ n ^ 2 :=
    card_image_le.trans (by simp [Cell, Fintype.card_prod, pow_two])
  omega

end SymmetricSquare
