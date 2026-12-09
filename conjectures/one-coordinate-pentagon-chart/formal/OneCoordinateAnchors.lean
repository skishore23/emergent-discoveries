import OneCoordinateBoxes
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Basic

open Finset

namespace OneCoordinate

variable {n : ℕ}

def changes (a b : Anchor n) : Finset (Fin n) := univ.filter fun i => a i ≠ b i

theorem mem_changes {a b : Anchor n} {i : Fin n} :
    i ∈ changes a b ↔ a i ≠ b i := by simp [changes]

theorem changes_zero {a b : Anchor n} (h : (changes a b).card = 0) : a = b := by
  funext i
  by_contra hh
  exact notMem_empty i (card_eq_zero.mp h ▸ mem_changes.mpr hh)

theorem changes_one {a b : Anchor n} (h : (changes a b).card = 1) :
    ∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j := by
  obtain ⟨i, hi⟩ := card_eq_one.mp h
  refine ⟨i, mem_changes.mp (by simp [hi]), fun j hj => ?_⟩
  by_contra hn
  have he := mem_changes.mpr hn
  rw [hi,mem_singleton] at he
  exact hj he

theorem changes_two {a b : Anchor n} (h : 2 ≤ (changes a b).card) :
    ∃ i j, i ≠ j ∧ a i ≠ b i ∧ a j ≠ b j := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h
  exact ⟨i,j,hij,mem_changes.mp hi,mem_changes.mp hj⟩

def Fits (a : Fin 5 → Anchor n) (c : Fin 5 → Finset (PathWord n)) : Prop :=
  ∀ i, c i ⊆ box (a i) ∧ c (i+1) ⊆ box (a i)

def gap (a : Fin 5 → Anchor n) (i : Fin 5) : ℕ :=
  (changes (a (i-1)) (a i)).card

def total (c : Fin 5 → Finset (PathWord n)) : Finset (PathWord n) := univ.biUnion c

theorem fits_inter {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (i : Fin 5) : c i ⊆ box (a (i-1)) ∩ box (a i) := by
  apply subset_inter _ (h i).1
  simpa using (h (i-1)).2

theorem gap_half {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (i : Fin 5) (hi : 1 ≤ gap a i) : 2*(c i).card ≤ 2^n := by
  obtain ⟨j,hj⟩ := card_pos.mp hi
  exact (Nat.mul_le_mul_left _ (card_le_card (fits_inter h i))).trans
    (inter_bound_one _ _ j (mem_changes.mp hj))

theorem gap_quarter {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (i : Fin 5) (hi : 2 ≤ gap a i) : 4*(c i).card ≤ 2^n := by
  obtain ⟨j,k,hjk,hj,hk⟩ := changes_two hi
  exact (Nat.mul_le_mul_left _ (card_le_card (fits_inter h i))).trans
    (inter_bound_two _ _ hjk hj hk)

def rotate {A : Type*} (x : Fin 5 → A) (r : Fin 5) : Fin 5 → A := fun i => x (i+r)

theorem fits_rotate {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (r : Fin 5) : Fits (rotate a r) (rotate c r) := by
  intro i
  exact ⟨(h (i+r)).1, by simpa [rotate,add_assoc,add_left_comm,add_comm] using (h (i+r)).2⟩

theorem gap_rotate (a : Fin 5 → Anchor n) (r i : Fin 5) :
    gap (rotate a r) i = gap a (i+r) := by
  unfold gap rotate
  congr 2
  abel_nf

theorem total_rotate (c : Fin 5 → Finset (PathWord n)) (r : Fin 5) :
    total (rotate c r) = total c := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨i+r,mem_univ _,hi⟩
  · intro hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨i-r,mem_univ _,by simpa [rotate] using hi⟩

private theorem cover_two {c : Fin 5 → Finset (PathWord n)}
    (u v : Finset (PathWord n)) (h : ∀ i, c i ⊆ u ∪ v)
    (hu : u.card ≤ 2^n) (hv : v.card ≤ 2^n) :
    (total c).card ≤ 2*2^n := by
  have hs : total c ⊆ u∪v := fun z hz => by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact h i hi
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

private theorem empty_zero {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (h0 : c 0 = ∅) : (total c).card ≤ 2*2^n := by
  apply cover_two (box (a 1)) (box (a 3)) _ (box_card _).le (box_card _).le
  intro i
  fin_cases i
  · exact h0.symm ▸ empty_subset _
  · exact (h 1).1.trans subset_union_left
  · exact (h 1).2.trans subset_union_left
  · exact (h 3).1.trans subset_union_right
  · exact (h 3).2.trans subset_union_right

private theorem zero_gap_zero {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (h0 : gap a 0 = 0) : (total c).card ≤ 2*2^n := by
  have he : a 4 = a 0 := changes_zero h0
  apply cover_two (box (a 0)) (box (a 2)) _ (box_card _).le (box_card _).le
  intro i
  fin_cases i
  · exact (h 0).1.trans subset_union_left
  · exact (h 0).2.trans subset_union_left
  · exact (h 2).1.trans subset_union_right
  · exact (h 2).2.trans subset_union_right
  · exact (he ▸ (h 4).1).trans subset_union_left

private theorem two_large {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (hp : ∀ i, 1 ≤ gap a i)
    (hx : 2 ≤ gap a 0) (j : Fin 5) (hj : j ≠ 0) (hy : 2 ≤ gap a j) :
    (total c).card ≤ 2*2^n := by
  have hcap : (total c).card ≤ ∑ i,(c i).card := card_biUnion_le
  have hh (i) := gap_half h i (hp i)
  have hq := gap_quarter h 0 hx
  have hq' := gap_quarter h j hy
  rw [Fin.sum_univ_five] at hcap
  have he : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
  rcases he j with rfl|rfl|rfl|rfl|rfl
  · exact (hj rfl).elim
  all_goals
    have h0 := hh 0
    have h1 := hh 1
    have h2 := hh 2
    have h3 := hh 3
    have h4 := hh 4
    omega


def Compatible (a b : Anchor n) : Prop :=
  ∀ i, (a i).val ≤ (b i).val + 1 ∧ (b i).val ≤ (a i).val + 1

theorem fits_compatible {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (hc : ∀ i, (c i).Nonempty) (j : Fin 5) :
    Compatible (a (j-1)) (a j) := by
  obtain ⟨x,hx⟩ := hc j
  obtain ⟨hw,hv⟩ := mem_inter.mp (fits_inter h j hx)
  exact fun i => compatible_coord (mem_box.mp hw i) (mem_box.mp hv i)

private def bit (a : Fin 3) : ZMod 2 := a.val

private theorem bit_flip (a b : Fin 3) (h1 : a.val ≤ b.val+1) (h2 : b.val ≤ a.val+1)
    (hne : a ≠ b) : bit a = bit b + 1 := by
  revert a b
  decide

private theorem bit_injective_adjacent (a b : Fin 3)
    (h1 : a.val ≤ b.val+1) (h2 : b.val ≤ a.val+1) (h : bit a = bit b) : a = b := by
  revert a b
  decide

private def phase (a : Anchor n) : ZMod 2 := ∑ i, bit (a i)

private theorem unit_phase {a b : Anchor n} (hc : Compatible a b) (h : (changes a b).card = 1) :
    phase a = phase b + 1 := by
  obtain ⟨i,hi,hoff⟩ := changes_one h
  have hbit := bit_flip (a i) (b i) (hc i).1 (hc i).2 hi
  have he : ∑ j ∈ univ.erase i, bit (a j) = ∑ j ∈ univ.erase i, bit (b j) :=
    sum_congr rfl fun j hj => congrArg bit (hoff j (mem_erase.mp hj).1)
  unfold phase
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => bit (b j)) (mem_univ i),
    he,hbit,add_assoc]

private theorem all_unit_impossible {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (hc : ∀ i, (c i).Nonempty) (hu : ∀ i, gap a i = 1) : False := by
  have he (i : Fin 5) : phase (a (i-1)) = phase (a i)+1 :=
    unit_phase (fits_compatible h hc i) (hu i)
  have h0 : phase (a 4) = phase (a 0)+1 := he 0
  have h1 : phase (a 0) = phase (a 1)+1 := he 1
  have h2 : phase (a 1) = phase (a 2)+1 := he 2
  have h3 : phase (a 2) = phase (a 3)+1 := he 3
  have h4 : phase (a 3) = phase (a 4)+1 := he 4
  have hh : phase (a 0) = phase (a 0)+(5 : ZMod 2) := by
    linear_combination h1+h2+h3+h4+h0
  rw [show (5 : ZMod 2)=1 by decide] at hh
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (add_left_cancel ((add_zero _).trans hh))

private theorem paired_phase {a b c : Anchor n} {i : Fin n}
    (hab : Compatible a b) (hbc : Compatible b c) (hi : a i ≠ b i) (hi' : b i ≠ c i)
    (hoff : ∀ j, j ≠ i → a j = b j) (hoff' : ∀ j, j ≠ i → b j = c j) :
    ∀ j, bit (a j) = bit (c j) := by
  intro j
  by_cases he : j=i
  · subst j
    rw [bit_flip _ _ (hab i).1 (hab i).2 hi,bit_flip _ _ (hbc i).1 (hbc i).2 hi',
      add_assoc,show (1 : ZMod 2)+1=0 by decide,add_zero]
  · exact congrArg bit ((hoff j he).trans (hoff' j he))

private theorem grouped_cover {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (h0 : 2 ≤ gap a 0)
    (h12 : 4*((c 1 ∪ c 2).card) ≤ 3*2^n ∨ 4*((c 3 ∪ c 4).card) ≤ 3*2^n) :
    (total c).card ≤ 2*2^n := by
  have hsub : total c ⊆ (c 0 ∪ (c 1 ∪ c 2)) ∪ (c 3 ∪ c 4) := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hi)
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ hi))
    · exact mem_union_left _ (mem_union_right _ (mem_union_right _ hi))
    · exact mem_union_right _ (mem_union_left _ hi)
    · exact mem_union_right _ (mem_union_right _ hi)
  have hT := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hc0 := gap_quarter h 0 h0
  have hA : (c 1 ∪ c 2).card ≤ (box (a 1)).card :=
    card_le_card (union_subset (h 1).1 (h 1).2)
  have hB : (c 3 ∪ c 4).card ≤ (box (a 3)).card :=
    card_le_card (union_subset (h 3).1 (h 3).2)
  rw [box_card] at hA hB
  rcases h12 with h12 | h12 <;> omega

private theorem one_large {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) (hc : ∀ i, (c i).Nonempty) (h0 : 2 ≤ gap a 0)
    (hu : ∀ i : Fin 5, i ≠ 0 → gap a i = 1) : (total c).card ≤ 2*2^n := by
  obtain ⟨i1,h1,h1'⟩ := changes_one (hu 1 (by decide))
  obtain ⟨i2,h2,h2'⟩ := changes_one (hu 2 (by decide))
  obtain ⟨i3,h3,h3'⟩ := changes_one (hu 3 (by decide))
  obtain ⟨i4,h4,h4'⟩ := changes_one (hu 4 (by decide))
  by_cases hh : i1=i2
  · by_cases hh' : i3=i4
    · subst i2
      subst i4
      have hp := paired_phase (fits_compatible h hc 1) (fits_compatible h hc 2) h1 h2 h1' h2'
      have hq := paired_phase (fits_compatible h hc 3) (fits_compatible h hc 4) h3 h4 h3' h4'
      have he : a 4 = a 0 := by
        funext i
        have hcomp := fits_compatible h hc 0 i
        exact bit_injective_adjacent _ _ hcomp.1 hcomp.2 ((hp i).trans (hq i)).symm
      change 2 ≤ (changes (a 4) (a 0)).card at h0
      rw [he] at h0
      simp [changes] at h0
    · apply grouped_cover h h0
      right
      exact (Nat.mul_le_mul_left _ (card_le_card (union_subset_union (fits_inter h 3)
        (fits_inter h 4)))).trans (grouped_bound (a 2) (a 3) (a 4) hh' h3 h4)
  · apply grouped_cover h h0
    left
    exact (Nat.mul_le_mul_left _ (card_le_card (union_subset_union (fits_inter h 1)
      (fits_inter h 2)))).trans (grouped_bound (a 0) (a 1) (a 2) hh h1 h2)

/-- The five cyclic two-bin containers have total capacity at most two boxes. -/
theorem five_anchor_bound {a : Fin 5 → Anchor n} {c : Fin 5 → Finset (PathWord n)}
    (h : Fits a c) : (total c).card ≤ 2*2^n := by
  classical
  by_cases he : ∃ i, c i = ∅
  · obtain ⟨i,hi⟩ := he
    rw [← total_rotate c i]
    apply empty_zero (fits_rotate h i)
    simpa [rotate] using hi
  have hc (i : Fin 5) : (c i).Nonempty := nonempty_iff_ne_empty.mpr (fun hi => he ⟨i,hi⟩)
  by_cases hz : ∃ i, gap a i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [← total_rotate c i]
    apply zero_gap_zero (fits_rotate h i)
    rwa [gap_rotate,zero_add]
  have hp (i) : 1 ≤ gap a i := Nat.one_le_iff_ne_zero.mpr (fun hi => hz ⟨i,hi⟩)
  by_cases hb : ∃ i, 2 ≤ gap a i
  · obtain ⟨r,hr⟩ := hb
    rw [← total_rotate c r]
    let a' := rotate a r
    let c' := rotate c r
    have h' : Fits a' c' := fits_rotate h r
    have h0 : 2 ≤ gap a' 0 := by simpa [a',gap_rotate] using hr
    have hp' (i) : 1 ≤ gap a' i := by simpa [a',gap_rotate] using hp (i+r)
    by_cases ht : ∃ j : Fin 5, j ≠ 0 ∧ 2 ≤ gap a' j
    · obtain ⟨j,hj,hj'⟩ := ht
      exact two_large h' hp' h0 j hj hj'
    · apply one_large h' (fun i => hc (i+r)) h0
      intro i hi
      have h := hp' i
      have h' : ¬ 2 ≤ gap a' i := fun hh => ht ⟨i,hi,hh⟩
      omega
  · exact (all_unit_impossible h hc (fun i => by
      have h := hp i
      have h' : ¬ 2 ≤ gap a i := fun hh => hb ⟨i,hh⟩
      omega)).elim

end OneCoordinate
