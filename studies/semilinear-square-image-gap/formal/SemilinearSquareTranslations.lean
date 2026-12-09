import SemilinearSquareCombinatorics
import SemilinearSquareField

open Finset

namespace SemilinearSquare

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

abbrev Offset (K : Type*) [Zero K] := {c : K // c ≠ 0}

def translateGrid (t : Distinct K × Offset K) : Square K :=
  (t.1.1, (t.1.1.1 + t.2.1, t.1.1.2 + t.2.1))

omit [Fintype K] [DecidableEq K] in
theorem translateGrid_injective : Function.Injective (translateGrid (K := K)) := by
  rintro ⟨x, c⟩ ⟨y, d⟩ h
  have hs : x = y := Subtype.ext (congrArg Prod.fst h)
  subst y
  exact Prod.ext rfl (Subtype.ext (add_left_cancel (congrArg (fun z => z.2.1) h)))

theorem card_offset : Fintype.card (Offset K) = Fintype.card K - 1 := by
  rw [Fintype.card_subtype_compl (fun c : K => c = 0)]
  simp

def translationPatterns : Finset (Square K) := univ.image (translateGrid (K := K))

theorem card_translationPatterns :
    (translationPatterns (K := K)).card = (Fintype.card K - 1) * Fintype.card (Distinct K) := by
  rw [translationPatterns, card_image_of_injective _ translateGrid_injective]
  simp [mul_comm]

omit [Fintype K] [DecidableEq K] in
private theorem translateGrid_distinct (t : Distinct K × Offset K) :
    (translateGrid t).1.1 ≠ (translateGrid t).1.2 ∧
      (translateGrid t).2.1 ≠ (translateGrid t).2.2 :=
  ⟨t.1.2, fun h => t.1.2 (add_right_cancel h)⟩

omit [Field K] in
private theorem distinctImage_both (f : K → K → K) (hf : ∀ x, Function.Injective (f x))
    {z : Square K} (hz : z ∈ distinctImage f) : z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 := by
  obtain ⟨h, hd⟩ := mem_filter.mp hz
  obtain ⟨⟨⟨x, w⟩, y, v⟩, _, rfl⟩ := mem_image.mp h
  exact ⟨hd, fun he => hd (congrArg (f x) (hf w he))⟩

/-- Missing nonzero translation patterns reduce the ordered output capacity. -/
theorem image_card_add_missing_le (f : K → K → K) (hf : ∀ x, Function.Injective (f x)) :
    (image f).card + (translationPatterns \ image f).card ≤
      Fintype.card K ^ 2 + Fintype.card (Distinct K) ^ 2 := by
  let missing : Finset (Square K) := translationPatterns \ image f
  let S := distinctImage f ∪ missing
  have hd : Disjoint (distinctImage f) missing := by
    refine disjoint_left.mpr fun z hz hm => ?_
    exact (mem_sdiff.mp hm).2 (mem_filter.mp hz).1
  have hboth (z : ↥S) : z.1.1.1 ≠ z.1.1.2 ∧ z.1.2.1 ≠ z.1.2.2 := by
    rcases mem_union.mp z.2 with h | h
    · exact distinctImage_both f hf h
    · obtain ⟨t, _, ht⟩ := mem_image.mp (mem_sdiff.mp h).1
      rw [← ht]
      exact translateGrid_distinct t
  let emb (z : ↥S) : Distinct K × Distinct K :=
    (⟨z.1.1, (hboth z).1⟩, ⟨z.1.2, (hboth z).2⟩)
  have hcap : S.card ≤ Fintype.card (Distinct K) ^ 2 := by
    simpa [Fintype.card_coe, pow_two] using
      Fintype.card_le_of_injective emb (fun a b h =>
        Subtype.ext (congrArg (fun p : Distinct K × Distinct K => (p.1.1, p.2.1)) h))
  change (distinctImage f ∪ missing).card ≤ _ at hcap
  rw [card_union_of_disjoint hd] at hcap
  rw [image_partition]
  change (distinctImage f).card + (repeatedImage f).card + missing.card ≤ _
  have hrep := repeatedImage_card_le f hf
  omega

omit [DecidableEq K] in
/-- In characteristic two, swapping two rows whose pointwise difference is a
constant preserves the translation-shaped image after reparametrizing columns. -/
theorem swapped_translation_output [CharP K 2] (f : K → K → K)
    (hf : ∀ x, Function.Injective (f x)) {x w c : K}
    (hc : ∀ y, f w y = f x y + c) (y v : K) :
    ∃ y' v', output f ((x, w), (y, v)) = output f ((w, x), (y', v')) := by
  let g := rowEquiv f hf w
  let y' := g.symm (f x y)
  let v' := g.symm (f x v)
  have hy : f w y' = f x y := g.apply_symm_apply _
  have hv : f w v' = f x v := g.apply_symm_apply _
  have hcc : c + c = 0 := by
    rw [← two_mul, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]
  have h (z z' : K) (hzz : f w z' = f x z) : f w z = f x z' := by
    rw [hc z'] at hzz
    rw [hc z, ← hzz, add_assoc, hcc, add_zero]
  exact ⟨y', v', Prod.ext (Prod.ext hy.symm hv.symm) (Prod.ext (h y y' hy) (h v v' hv))⟩


/-- Orient the constant-offset row pairs by any asymmetric choice. Removing those
orientations from the distinct-input region preserves the full image. -/
theorem image_card_add_duplicates_le [CharP K 2] (f : K → K → K)
    (hf : ∀ x, Function.Injective (f x)) (B : Finset (K × K))
    (hB : ∀ p ∈ B, p.1 ≠ p.2 ∧ (p.2, p.1) ∉ B ∧
      ∃ c : K, ∀ y, f p.2 y = f p.1 y + c) :
    (image f).card + B.card * Fintype.card (Distinct K) ≤
      Fintype.card (Distinct K) ^ 2 + 2 * Fintype.card K ^ 2 := by
  let A : Finset (K × K) := univ.filter (fun p => p.1 ≠ p.2)
  have hBA : B ⊆ A := fun p hp => mem_filter.mpr ⟨mem_univ _, (hB p hp).1⟩
  let good := (A \ B) ×ˢ A
  let flatRows : Finset (Square K) := univ.image fun p : K × K => (p, p)
  let flatCols : Finset (Square K) := univ.image fun p : K × K => ((p.1, p.1), (p.2, p.2))
  have hsub : image f ⊆ (good.image (output f) ∪ flatRows) ∪ flatCols := by
    intro z hz
    obtain ⟨⟨⟨x, w⟩, y, v⟩, _, rfl⟩ := mem_image.mp hz
    by_cases hv : y = v
    · subst v
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(f x y, f w y), mem_univ _, rfl⟩))
    by_cases hx : x = w
    · subst w
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
        (mem_image.mpr ⟨(f x y, f x v), mem_univ _, rfl⟩))))
    apply mem_union.mpr
    left
    apply mem_union.mpr
    left
    by_cases hb : (x, w) ∈ B
    · obtain ⟨_, hb', c, hc⟩ := hB _ hb
      obtain ⟨y', v', he⟩ := swapped_translation_output f hf hc y v
      have hv' : y' ≠ v' := by
        intro h
        subst v'
        exact hv (hf x (congrArg (fun z => z.1.1) he |>.trans
          (congrArg (fun z => z.1.2) he).symm))
      exact mem_image.mpr ⟨((w, x), y', v'), mem_product.mpr
        ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Ne.symm hx⟩, hb'⟩,
          mem_filter.mpr ⟨mem_univ _, hv'⟩⟩, he.symm⟩
    · exact mem_image.mpr ⟨((x, w), y, v), mem_product.mpr
        ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hb⟩,
          mem_filter.mpr ⟨mem_univ _, hv⟩⟩, rfl⟩
  have ha : A.card = Fintype.card (Distinct K) := (Fintype.card_subtype _).symm
  have hg : good.card + B.card * A.card = A.card ^ 2 := by
    dsimp [good]
    rw [card_product, ← add_mul, card_sdiff_add_card_eq_card hBA, pow_two]
  have hr : flatRows.card ≤ Fintype.card K ^ 2 := by
    exact card_image_le.trans_eq (by simp [pow_two])
  have hc : flatCols.card ≤ Fintype.card K ^ 2 := by
    exact card_image_le.trans_eq (by simp [pow_two])
  have hi : (image f).card ≤ good.card + flatRows.card + flatCols.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) _))
  rw [ha] at hg
  omega


theorem translation_capacity_of_coverage (f : K → K → K) (hf : ∀ x, Function.Injective (f x))
    (B T : ℕ) (hcover : (translationPatterns ∩ image f).card ≤ B * Fintype.card (Distinct K) + T) :
    (image f).card + (Fintype.card K - 1) * Fintype.card (Distinct K) ≤
      Fintype.card (Distinct K) ^ 2 + Fintype.card K ^ 2 + B * Fintype.card (Distinct K) + T := by
  have hcap := image_card_add_missing_le f hf
  have hpartition := card_sdiff_add_card_inter (s := (translationPatterns : Finset (Square K))) (t := image f)
  rw [card_translationPatterns] at hpartition
  omega

end SemilinearSquare
