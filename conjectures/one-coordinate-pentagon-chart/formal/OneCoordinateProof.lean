import OneCoordinateCircle
import OneCoordinateAnchors
import OneCoordinateLower

open Finset
open scoped Classical

namespace OneCoordinate

/-- Rotate an omitted label to zero and number the other four in path order. -/
def pathCode (o x : Fin 5) : ℕ := (x-o).val-1

theorem pathCode_le (o x : Fin 5) : pathCode o x ≤ 3 := by
  unfold pathCode
  have := (x-o).isLt
  omega

theorem pathCode_inj (o x y : Fin 5) (hx : x ≠ o) (hy : y ≠ o)
    (he : pathCode o x = pathCode o y) : x = y := by
  revert o x y
  decide

theorem pathCode_close (o x y : Fin 5) (hx : x ≠ o) (hy : y ≠ o)
    (he : ¬ (x-y=2 ∨ x-y=3)) :
    pathCode o x ≤ pathCode o y+1 ∧ pathCode o y ≤ pathCode o x+1 := by
  revert o x y
  decide

theorem adjacent_anchor (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ 3)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≤ y+1 ∧ y ≤ x+1) :
    ∃ a : Fin 3, S ⊆ window a := by
  by_cases h0 : 0 ∈ S
  · refine ⟨0,fun x hx => mem_window.mpr ?_⟩
    have he := hc x hx 0 h0
    simp
    omega
  by_cases h3 : 3 ∈ S
  · refine ⟨2,fun x hx => mem_window.mpr ?_⟩
    have he := hc x hx 3 h3
    have hh := hS x hx
    norm_num
    omega
  · refine ⟨1,fun x hx => mem_window.mpr ?_⟩
    have hne0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    have hne3 : x ≠ 3 := fun h => h3 (h ▸ hx)
    have hh := hS x hx
    norm_num
    omega

theorem upper_bound {n : ℕ} {D : Finset (Word n)} {f : ↥D → ℝ} (hf : StrictChart D f) :
    D.card ≤ 2^(n+1) := by
  choose missing hmissing using fun i : Fin n => omits_label hf i
  let p (x : ↥D) : PathWord n := fun i => pathCode (missing i) (x.val i)
  let b (x : ↥D) := bin (f x) (hf.1 x)
  let c (i : Fin 5) := (univ.filter fun x : ↥D => b x = i).image p
  have hp : Function.Injective p := by
    intro x y he
    apply Subtype.ext
    funext i
    exact pathCode_inj _ _ _ (hmissing i x) (hmissing i y) (congrFun he i)
  have hclose (j : Fin 5) (x y : ↥D) (hx : adjacentBins j (b x))
      (hy : adjacentBins j (b y)) (i : Fin n) :
      p x i ≤ p y i+1 ∧ p y i ≤ p x i+1 := by
    apply pathCode_close _ _ _ (hmissing i x) (hmissing i y)
    intro he
    exact bins_not_separated j (f x) (f y) (hf.1 x) (hf.1 y) hx hy
      (hf.2 x y ⟨i,he⟩)
  let S (j : Fin 5) (i : Fin n) :=
    (univ.filter fun x : ↥D => adjacentBins j (b x)).image (fun x => p x i)
  have ha (j : Fin 5) (i : Fin n) : ∃ a : Fin 3, S j i ⊆ window a := by
    apply adjacent_anchor
    · intro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact pathCode_le _ _
    · intro v hv w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      exact hclose j x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 i
  choose a ha using ha
  have hfit : Fits a c := by
    intro j
    have hsub (k : Fin 5) (hk : adjacentBins j k) : c k ⊆ box (a j) := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      have he := (mem_filter.mp hx).2
      exact mem_box.mpr fun i => ha j i (mem_image.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hk⟩,rfl⟩)
    exact ⟨hsub j (Or.inl rfl),hsub (j+1) (Or.inr rfl)⟩
  have ht : total c = univ.image p := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem _ (mem_univ _)
    · intro hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact mem_biUnion.mpr ⟨b x,mem_univ _,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  have h := five_anchor_bound hfit
  rw [ht,card_image_of_injective _ hp,card_univ,Fintype.card_coe] at h
  simpa [pow_succ',mul_comm] using h

theorem statement_proof : statement := by
  intro n hn
  exact ⟨fun _ _ hf => upper_bound hf, exists_maximal_chart n hn⟩

#print axioms statement_proof

end OneCoordinate
