import CycleCollisionBlocks

open Matrix
open scoped BigOperators

namespace CycleCollision

def collisions (f : Fin n → Fin n → Fin n) (l : ℕ) : Finset (Assignment n l × Assignment n l) :=
  Finset.univ.filter fun a => output f a.1 = output f a.2

def nonidentity (f : Fin n → Fin n → Fin n) (l : ℕ) : Finset (Assignment n l × Assignment n l) :=
  (collisions f l).filter fun a => a.1 ≠ a.2

theorem card_nonidentity (f : Fin n → Fin n → Fin n) (l : ℕ) :
    (nonidentity f l).card = collisionCount f l - n ^ (2 * l) := by
  let diag := (collisions f l).filter (fun a => a.1 = a.2)
  let e : Assignment n l ≃ ↥diag :=
    { toFun := fun a => ⟨(a, a), by simp [diag, collisions]⟩
      invFun := fun a => a.1.1
      left_inv := fun _ => rfl
      right_inv := fun a => Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp a.2).2) }
  have hdiag : diag.card = n ^ (2 * l) := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e]
    simp [pow_mul, mul_pow, pow_two]
  have hadd := Finset.card_filter_add_card_filter_not (s := collisions f l)
    (p := fun a => a.1 = a.2)
  change diag.card + (nonidentity f l).card = collisionCount f l at hadd
  omega

variable {α β : Type*} [Fintype α] [Fintype β]

def inflate (u : α → Pair n) (v : β → Pair n) (a : (Fin l → α) × (Fin l → β)) :
    Assignment n l × Assignment n l :=
  ((fun i => (u (a.1 i)).1, fun i => (v (a.2 i)).1),
   (fun i => (u (a.1 i)).2, fun i => (v (a.2 i)).2))

omit [Fintype α] [Fintype β] in
theorem inflate_injective {u : α → Pair n} {v : β → Pair n}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Function.Injective (inflate (l := l) u v) := by
  intro a b h
  apply Prod.ext
  · funext i
    exact hu (Prod.ext (congrArg (fun x => x.1.1 i) h) (congrArg (fun x => x.2.1 i) h))
  · funext i
    exact hv (Prod.ext (congrArg (fun x => x.1.2 i) h) (congrArg (fun x => x.2.2 i) h))

theorem blockWeight_le_nonidentity (f : Fin n → Fin n → Fin n) (l : ℕ)
    (u : α → Pair n) (v : β → Pair n)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hneq : ∀ a : (Fin l → α) × (Fin l → β), (inflate u v a).1 ≠ (inflate u v a).2) :
    cycleWeight (block f u v) l ≤ (nonidentity f l).card := by
  classical
  let valid (a : (Fin l → α) × (Fin l → β)) : Prop :=
    output f (inflate u v a).1 = output f (inflate u v a).2
  let accepted := Finset.univ.filter valid
  have hsum : cycleWeight (block f u v) l = accepted.card := by
    unfold cycleWeight
    have hcard : (∑ a, if valid a then 1 else 0 : ℕ) = accepted.card :=
      Finset.sum_boole (R := ℕ) valid _
    rw [← Fintype.sum_prod_type', ← hcard]
    apply Finset.sum_congr rfl
    intro a _
    have hiff : valid a ↔ ∀ i : Fin l,
        f (u (a.1 i)).1 (v (a.2 i)).1 = f (u (a.1 i)).2 (v (a.2 i)).2 ∧
        f (u (a.1 (next i))).1 (v (a.2 i)).1 = f (u (a.1 (next i))).2 (v (a.2 i)).2 := by
      simp only [valid, funext_iff, output, inflate, Prod.mk.injEq]
    by_cases ha : valid a
    · rw [ite_eq_left ha]
      apply Finset.prod_eq_one
      intro i _
      simp [block, edge, (hiff.mp ha i).1, (hiff.mp ha i).2]
    · rw [ite_eq_right ha]
      obtain ⟨i, hi⟩ := not_forall.mp (fun h => ha (hiff.mpr h))
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases not_and_or.mp hi with hi | hi
      · simp [block, edge, hi]
      · simp [block, edge, hi]
  let emb : ↥accepted → ↥(nonidentity f l) := fun a =>
    ⟨inflate u v a.1, by
      have ha := (Finset.mem_filter.mp a.2).2
      simpa [nonidentity, collisions, hneq a.1] using ha⟩
  have hle := Fintype.card_le_of_injective emb
    (fun a b h => Subtype.ext (inflate_injective hu hv (congrArg Subtype.val h)))
  simpa only [hsum, Fintype.card_coe] using hle

end CycleCollision
