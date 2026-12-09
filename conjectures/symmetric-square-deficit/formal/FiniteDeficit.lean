import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

namespace SymmetricSquare

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def excess (F : α → β) (s : Finset α) : ℤ :=
  (s.card : ℤ) - (s.image F).card

omit [DecidableEq α] in
theorem excess_nonneg (F : α → β) (s : Finset α) : 0 ≤ excess F s := by
  have h := card_image_le (f := F) (s := s)
  unfold excess
  omega

theorem excess_union (F : α → β) {s t : Finset α} (h : Disjoint s t) :
    excess F s + excess F t ≤ excess F (s ∪ t) := by
  have hu := card_union_of_disjoint h
  have hi := card_union_le (s.image F) (t.image F)
  rw [← image_union] at hi
  unfold excess
  omega

theorem excess_mono (F : α → β) {s t : Finset α} (h : s ⊆ t) :
    excess F s ≤ excess F t := by
  have hd : Disjoint s (t \ s) := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hu : s ∪ (t \ s) = t := by
    ext a
    simp only [mem_union, mem_sdiff]
    exact ⟨fun ha => ha.elim (fun h' => h h') And.left,
      fun ha => or_iff_not_imp_left.mpr fun hn => ⟨ha, hn⟩⟩
  have hh := excess_union F hd
  rw [hu] at hh
  have hn := excess_nonneg F (t \ s)
  omega

theorem orbit_image [Fintype α] (F : α → β) (s : Finset α) (σ : α → α)
    (hi : Function.Involutive σ) (hs : ∀ x ∈ s, σ x ∈ s)
    (hf : ∀ x ∈ s, F (σ x) = F x) :
    2 * (s.image F).card ≤ s.card + (s.filter fun x => σ x = x).card := by
  classical
  let rank := Fintype.equivFin α
  let lo := s.filter fun x => rank x ≤ rank (σ x)
  let gt := s.filter fun x => rank (σ x) < rank x
  let lt := s.filter fun x => rank x < rank (σ x)
  let fix := s.filter fun x => σ x = x
  have hbij : lt.card = gt.card := by
    apply card_nbij' σ σ
    · intro x hx
      have hx' := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs x hx'.1, by simpa only [hi x] using hx'.2⟩
    · intro x hx
      have hx' := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs x hx'.1, by simpa only [hi x] using hx'.2⟩
    · intro x _
      exact hi x
    · intro x _
      exact hi x
  have hp : lo.card + gt.card = s.card := by
    simpa only [lo, gt, not_le] using
      (card_filter_add_card_filter_not (s := s) (p := fun x => rank x ≤ rank (σ x)))
  have hu : lo = lt ∪ fix := by
    ext x
    simp only [lo, lt, fix, mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hx'⟩
      rcases lt_or_eq_of_le hx' with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, rank.injective h.symm⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      · exact ⟨hx, h.le⟩
      · exact ⟨hx, by rw [h]⟩
  have hlu : lo.card ≤ lt.card + fix.card := hu ▸ card_union_le lt fix
  have hsub : s.image F ⊆ lo.image F := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    by_cases hh : rank x ≤ rank (σ x)
    · exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hh⟩, rfl⟩
    · exact mem_image.mpr ⟨σ x, mem_filter.mpr ⟨hs x hx,
        by simpa only [hi x] using (le_of_lt (lt_of_not_ge hh))⟩, hf x hx⟩
  have hc := (card_le_card hsub).trans (card_image_le (f := F) (s := lo))
  change 2 * (s.image F).card ≤ s.card + fix.card
  omega

end SymmetricSquare
