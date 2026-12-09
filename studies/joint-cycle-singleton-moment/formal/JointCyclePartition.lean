import JointCycleMoment

open Finset

namespace JointCycle

variable {A : Type*} [Fintype A] [DecidableEq A] {l : ℕ}

def partFiber (f : A → A → A) (P : Assignment A l → Prop) [DecidablePred P]
    (z : Fin l → A × A) : Finset (Assignment A l) :=
  (fiber f z).filter P

theorem sum_partFiber_card (f : A → A → A) (P : Assignment A l → Prop) [DecidablePred P] :
    ∑ z : Fin l → A × A, (partFiber f P z).card = (univ.filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := output f) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  congr 1
  ext x
  simp [partFiber, fiber, and_comm]

theorem partFiber_add (f : A → A → A) (P : Assignment A l → Prop) [DecidablePred P]
    (z : Fin l → A × A) :
    (fiber f z).card = (partFiber f P z).card + (partFiber f (fun x => ¬ P x) z).card :=
  (card_filter_add_card_filter_not (s := fiber f z) (p := P)).symm

theorem secondMoment_partition (f : A → A → A) (P : Assignment A l → Prop) [DecidablePred P] :
    let g := fun z => (partFiber f P z).card
    let h := fun z => (partFiber f (fun x => ¬ P x) z).card
    secondMoment f l = (∑ z, g z ^ 2) + (∑ z, h z ^ 2) + 2 * ∑ z, g z * h z := by
  dsimp only
  rw [secondMoment_eq_sum_fiber_sq]
  simp_rw [partFiber_add f P]
  simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  ac_rfl

/-- An exceptional class of good outputs and two copies of the bad input mass
bound the number of globally nonsingleton inputs. -/
theorem singleton_budget (f : A → A → A) (P : Assignment A l → Prop) [DecidablePred P]
    (E : Finset (Fin l → A × A))
    (hE : ∀ z ∉ E, (partFiber f P z).card ≤ 1) :
    singletonDeficit f l ≤ (∑ z ∈ E, (partFiber f P z).card) +
      2 * (univ.filter (fun x => ¬ P x)).card := by
  classical
  let B := univ.filter (fun x : Assignment A l => ¬ P x)
  let U := univ.filter (fun x : Assignment A l => P x ∧ output f x ∈ E)
  let V := univ.filter (fun x : Assignment A l => P x ∧ output f x ∉ E ∧ output f x ∈ B.image (output f))
  have hU : U.card = ∑ z ∈ E, (partFiber f P z).card := by
    rw [card_eq_sum_card_fiberwise (f := output f) (t := E)
      (s := U) (fun x hx => (mem_filter.mp hx).2.2)]
    apply sum_congr rfl
    intro z hz
    congr 1
    ext x
    simp only [U, partFiber, fiber, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => ⟨h.2, h.1.1⟩
    · rintro ⟨rfl, hp⟩
      exact ⟨⟨hp, hz⟩, rfl⟩
  have hV : V.card ≤ B.card := by
    have hi : Set.InjOn (output f) (↑V : Set (Assignment A l)) := by
      intro x hx y hy he
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      have hm (w : Assignment A l) (hw : P w) (hz : output f w = output f x) :
          w ∈ partFiber f P (output f x) := by simp [partFiber, fiber, hw, hz]
      exact card_le_one.mp (hE _ hx'.2.1) x (hm x hx'.1 rfl) y (hm y hy'.1 he.symm)
    rw [← card_image_of_injOn hi]
    exact (card_le_card (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2.2.2)).trans card_image_le
  have hsub : (univ.filter (fun x : Assignment A l => (fiber f (output f x)).card ≠ 1)) ⊆
      (U ∪ V) ∪ B := by
    intro x hx
    by_cases hp : P x
    · apply mem_union_left
      by_cases he : output f x ∈ E
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp, he⟩)
      · apply mem_union_right
        refine mem_filter.mpr ⟨mem_univ _, hp, he, ?_⟩
        by_contra hn
        apply (mem_filter.mp hx).2
        have hbad : (partFiber f (fun x => ¬ P x) (output f x)).card = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          have hy' := (mem_filter.mp hy).2
          have hz := (mem_filter.mp (mem_filter.mp hy).1).2
          exact hn (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy'⟩, hz⟩)
        have hgood : 1 ≤ (partFiber f P (output f x)).card :=
          card_pos.mpr ⟨x, by simp [partFiber, fiber, hp]⟩
        rw [partFiber_add f P, hbad, add_zero]
        exact le_antisymm (hE _ he) hgood
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hp⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have hUV := card_union_le U V
  change _ ≤ _ at h
  unfold singletonDeficit
  change _ ≤ _ + 2 * B.card
  omega

end JointCycle
