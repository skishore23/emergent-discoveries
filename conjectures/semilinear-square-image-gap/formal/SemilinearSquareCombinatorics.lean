import SemilinearSquareSpec
import Mathlib.Tactic

open Finset

namespace SemilinearSquare

variable {K : Type*} [Fintype K] [DecidableEq K]

abbrev Distinct (K : Type*) := { s : K × K // s.1 ≠ s.2 }

noncomputable def rowEquiv (f : K → K → K) (hf : ∀ x, Function.Injective (f x)) (x : K) : K ≃ K :=
  Equiv.ofBijective _ ⟨hf x, Finite.surjective_of_injective (hf x)⟩

noncomputable def relatives (f : K → K → K) (hf : ∀ x, Function.Injective (f x)) :
    Finset (K ≃ K) := by
  classical
  exact univ.image fun p : K × K => (rowEquiv f hf p.1).symm.trans (rowEquiv f hf p.2)

def distinctImage (f : K → K → K) : Finset (Square K) :=
  (image f).filter fun z => z.1.1 ≠ z.1.2

def repeatedImage (f : K → K → K) : Finset (Square K) :=
  (image f).filter fun z => z.1.1 = z.1.2

theorem image_partition (f : K → K → K) :
    (image f).card = (distinctImage f).card + (repeatedImage f).card := by
  simpa [distinctImage, repeatedImage, add_comm] using
    (card_filter_add_card_filter_not (s := image f) (p := fun z => z.1.1 = z.1.2)).symm

theorem card_distinct : Fintype.card (Distinct K) = Fintype.card K * (Fintype.card K - 1) := by
  have hd : Fintype.card { z : K × K // z.1 = z.2 } = Fintype.card K :=
    Fintype.card_congr
      { toFun := fun z => z.1.1
        invFun := fun x => ⟨(x, x), rfl⟩
        left_inv := fun z => Subtype.ext (Prod.ext rfl z.2)
        right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl (fun z : K × K => z.1 = z.2), hd]
  simp [Nat.mul_sub_left_distrib]

theorem repeatedImage_card_le (f : K → K → K) (hf : ∀ x, Function.Injective (f x)) :
    (repeatedImage f).card ≤ Fintype.card K ^ 2 := by
  have hinj : Function.Injective
      (fun z : ↥(repeatedImage f) => (z.1.1.1, z.1.2.1)) := by
    have hrep (z : ↥(repeatedImage f)) : z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2 := by
      obtain ⟨hz, hr⟩ := mem_filter.mp z.2
      obtain ⟨⟨⟨x, w⟩, y, v⟩, _, he⟩ := mem_image.mp hz
      have hy : y = v := hf x (by simpa [output, ← he] using hr)
      subst v
      rw [← he]
      exact ⟨rfl, rfl⟩
    intro z w h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (Prod.ext h₁ ((hrep z).1.symm.trans (h₁.trans (hrep w).1)))
      (Prod.ext h₂ ((hrep z).2.symm.trans (h₂.trans (hrep w).2))))
  simpa [Fintype.card_coe, pow_two] using Fintype.card_le_of_injective _ hinj

/-- Distinct-column grids are exactly those produced by a distinct first row and a relative. -/
theorem distinctImage_eq (f : K → K → K) (hf : ∀ x, Function.Injective (f x)) :
    distinctImage f = ((relatives f hf) ×ˢ (univ : Finset (Distinct K))).image
      (fun hs => (hs.2.1, (hs.1 hs.2.1.1, hs.1 hs.2.1.2))) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨hz, hd⟩ := mem_filter.mp hz
    obtain ⟨⟨⟨x, w⟩, y, v⟩, _, he⟩ := mem_image.mp hz
    subst z
    let h := (rowEquiv f hf x).symm.trans (rowEquiv f hf w)
    refine mem_image.mpr ⟨(h, ⟨(f x y, f x v), hd⟩), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_image.mpr ⟨(x, w), mem_univ _, rfl⟩, mem_univ _⟩
    · simp [h, output, show f x y = rowEquiv f hf x y from rfl,
        show f x v = rowEquiv f hf x v from rfl]
      exact ⟨rfl, rfl⟩
  · intro hz
    obtain ⟨⟨h, s⟩, hh, rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x, w⟩, _, hh⟩ := mem_image.mp (mem_product.mp hh).1
    change (rowEquiv f hf x).symm.trans (rowEquiv f hf w) = h at hh
    subst h
    refine mem_filter.mpr ⟨mem_image.mpr ⟨((x, w),
      ((rowEquiv f hf x).symm s.1.1, (rowEquiv f hf x).symm s.1.2)), mem_univ _, ?_⟩, s.2⟩
    change ((rowEquiv f hf x ((rowEquiv f hf x).symm s.1.1),
      rowEquiv f hf x ((rowEquiv f hf x).symm s.1.2)), _) = _
    simp
    exact ⟨rfl, rfl⟩

theorem distinctImage_card_le (f : K → K → K) (hf : ∀ x, Function.Injective (f x)) :
    (distinctImage f).card ≤ (relatives f hf).card * Fintype.card (Distinct K) := by
  classical
  rw [distinctImage_eq f hf]
  exact card_image_le.trans_eq (by simp [card_product])


/-- All relatives lost to repetition on a subset are charged to the global budget. -/
theorem relative_duplicate_budget
    (f : K → K → K) (hf : ∀ x, Function.Injective (f x)) (S : Finset (K × K))
    (hS : ∀ z ∈ S, z.1 ≠ z.2) :
    S.card ≤
      (S.image fun z => (rowEquiv f hf z.1).symm.trans (rowEquiv f hf z.2)).card +
      (Fintype.card (Distinct K) + 1 - (relatives f hf).card) := by
  classical
  let A : Finset (K × K) := univ.filter (fun z => z.1 ≠ z.2)
  let h (z : K × K) := (rowEquiv f hf z.1).symm.trans (rowEquiv f hf z.2)
  have hsub : S ⊆ A := fun z hz => mem_filter.mpr ⟨mem_univ _, hS z hz⟩
  have hcover : relatives f hf ⊆ insert (Equiv.refl K) (S.image h ∪ (A \ S).image h) := by
    intro v hv
    obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp hv
    by_cases he : x = y
    · subst y
      simp
    · apply mem_insert_of_mem
      by_cases hs : (x, y) ∈ S
      · exact mem_union_left _ (mem_image_of_mem h hs)
      · exact mem_union_right _ (mem_image_of_mem h
          (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩, hs⟩))
  have hcard := (card_le_card hcover).trans (card_insert_le _ _)
  have hu := card_union_le (S.image h) ((A \ S).image h)
  have hc : ((A \ S).image h).card ≤ (A \ S).card := card_image_le
  have hd := card_sdiff_add_card_eq_card hsub
  have ha : A.card = Fintype.card (Distinct K) := (Fintype.card_subtype _).symm
  change S.card ≤ (S.image h).card + _
  omega

theorem relatives_card_le (f : K → K → K) (hf : ∀ x, Function.Injective (f x)) :
    (relatives f hf).card ≤ Fintype.card (Distinct K) + 1 := by
  classical
  let A : Finset (K × K) := univ.filter (fun z => z.1 ≠ z.2)
  let h (z : K × K) := (rowEquiv f hf z.1).symm.trans (rowEquiv f hf z.2)
  have hcover : relatives f hf ⊆ insert (Equiv.refl K) (A.image h) := by
    intro v hv
    obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp hv
    by_cases he : x = y
    · subst y
      simp
    · exact mem_insert_of_mem (mem_image_of_mem h (mem_filter.mpr ⟨mem_univ _, he⟩))
  have hcard := (card_le_card hcover).trans (card_insert_le _ _)
  have hi : (A.image h).card ≤ A.card := card_image_le
  have ha : A.card = Fintype.card (Distinct K) := (Fintype.card_subtype _).symm
  omega

end SemilinearSquare
