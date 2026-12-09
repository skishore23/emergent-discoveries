import CycleCollisionWalk
import Mathlib.Algebra.Order.Chebyshev

open Matrix
open scoped BigOperators

namespace CycleCollision

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Diag (n : ℕ) := { x : Pair n // x.1 = x.2 }
abbrev Off (n : ℕ) := { x : Pair n // x.1 ≠ x.2 }

def edge (f : Fin n → Fin n → Fin n) (x y : Pair n) : ℕ :=
  if f x.1 y.1 = f x.2 y.2 then 1 else 0

def block (f : Fin n → Fin n → Fin n) (u : α → Pair n) (v : β → Pair n) : Matrix α β ℕ :=
  fun i j => edge f (u i) (v j)

def mass [Fintype α] [Fintype β] (A : Matrix α β ℕ) : ℕ := ∑ i, ∑ j, A i j

theorem card_diag (n : ℕ) : Fintype.card (Diag n) = n := by
  let e : Diag n ≃ Fin n :=
    { toFun := fun x => x.1.1
      invFun := fun x => ⟨(x, x), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl x.2)
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

theorem card_off (n : ℕ) : Fintype.card (Off n) = n * (n - 1) := by
  rw [Fintype.card_subtype_compl (fun x : Pair n => x.1 = x.2), card_diag]
  simp [Nat.mul_sub_left_distrib]

theorem mass_partition (f : Fin n → Fin n → Fin n) :
    mass (block f id id) =
      n ^ 2 +
      mass (block f (Subtype.val : Diag n → _) (Subtype.val : Off n → _)) +
      mass (block f (Subtype.val : Off n → _) (Subtype.val : Diag n → _)) +
      mass (block f (Subtype.val : Off n → _) (Subtype.val : Off n → _)) := by
  let e := Equiv.sumCompl (fun x : Pair n => x.1 = x.2)
  unfold mass
  have h (x : Pair n) :
      (∑ y : Pair n, edge f x y) =
        (∑ y : Diag n, edge f x y.1) + ∑ y : Off n, edge f x y.1 := by
    rw [← Equiv.sum_comp e (fun y => edge f x y), Fintype.sum_sum_type]
    rfl
  change (∑ x : Pair n, ∑ y : Pair n, edge f x y) = _
  rw [← Equiv.sum_comp e (fun x => ∑ y : Pair n, edge f x y), Fintype.sum_sum_type]
  change (∑ x : Diag n, ∑ y : Pair n, edge f x.1 y) +
    (∑ x : Off n, ∑ y : Pair n, edge f x.1 y) = _
  simp_rw [h, Finset.sum_add_distrib]
  have hdd : (∑ x : Diag n, ∑ y : Diag n, edge f x.1 y.1) = n ^ 2 := by
    simp [edge, fun (x : Diag n) => x.2, card_diag, pow_two]
  rw [hdd]
  unfold block
  simp only [add_assoc]

private theorem fiber_masses {T U : Type*} [Fintype T] [Fintype U] [DecidableEq U] (g : T → U) :
    let counts := fun t : U => (Finset.univ.filter fun a : T => g a = t).card
    (∑ t, counts t) = Fintype.card T ∧
      (∑ a : T, ∑ b : T, if g a = g b then 1 else 0 : ℕ) = ∑ t, counts t ^ 2 := by
  dsimp
  constructor
  · simpa using (Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ) (t := Finset.univ) g)
  · let counts := fun t : U => (Finset.univ.filter fun a : T => g a = t).card
    have h (a : T) : (∑ b : T, if g a = g b then 1 else 0 : ℕ) = counts (g a) := by
      simp only [eq_comm (a := g a), Finset.sum_boole (R := ℕ), counts]
      rfl
    simp_rw [h]
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun a => counts (g a))]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_congr rfl (fun a ha => show counts (g a) = counts t from
      congrArg counts (Finset.mem_filter.mp ha).2)]
    simp [counts, pow_two]

theorem total_mass (f : Fin n → Fin n → Fin n) (hn : 0 < n) :
    n ^ 3 ≤ mass (block f id id) := by
  let g (a : Pair n) := f a.1 a.2
  let counts t := (Finset.univ.filter fun a : Pair n => g a = t).card
  have ⟨h₁, h₂⟩ := fiber_masses g
  change (∑ t, counts t) = _ at h₁
  change (∑ a : Pair n, ∑ b : Pair n, if g a = g b then 1 else 0 : ℕ) =
    ∑ t, counts t ^ 2 at h₂
  have hmass : mass (block f id id) = ∑ t, counts t ^ 2 := by
    rw [← h₂]
    change (∑ x : Pair n, ∑ y : Pair n, edge f x y) = _
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : Pair n × Pair n ≃ Pair n × Pair n :=
      { toFun := fun xy => ((xy.1.1, xy.2.1), (xy.1.2, xy.2.2))
        invFun := fun xy => ((xy.1.1, xy.2.1), (xy.1.2, xy.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Equiv.sum_comp e (fun xy => if g xy.1 = g xy.2 then 1 else 0))
  rw [hmass]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := counts)
  rw [h₁] at h
  simp only [Fintype.card_prod, Fintype.card_fin, Finset.card_univ] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [show n * n ^ 3 = (n * n) ^ 2 by ring]
  exact_mod_cast h

end CycleCollision
