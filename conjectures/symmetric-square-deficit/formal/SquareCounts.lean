import SymmetricSquareSpec
import FiniteDeficit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace SymmetricSquare

open Finset
open scoped BigOperators

abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n
abbrev Cell (n : ℕ) := Fin n × Fin n

variable {n : ℕ} (f : Fin n → Fin n → Fin n)

def interior (n : ℕ) : Finset (Quad n) :=
  univ.filter fun i => i.1 ≠ i.2.1 ∧ i.2.2.1 ≠ i.2.2.2

def repeated (n : ℕ) : Finset (Quad n) := univ \ interior n

def rowMark (n : ℕ) : Finset (Quad n) :=
  univ.image fun p : Cell n => (p.1, p.2, p.1, p.2)

def colMark (n : ℕ) : Finset (Quad n) :=
  univ.image fun p : Cell n => (p.1, p.1, p.2, p.2)

def diagMark (n : ℕ) : Finset (Quad n) :=
  univ.image fun a : Fin n => (a, a, a, a)

def rowRepeat : Finset (Fin n × Fin n × Fin n) :=
  univ.filter fun i => i.2.1 ≠ i.2.2 ∧ f i.1 i.2.1 = f i.1 i.2.2

def colRepeat : Finset (Fin n × Fin n × Fin n) :=
  univ.filter fun i => i.2.1 ≠ i.2.2 ∧ f i.2.1 i.1 = f i.2.2 i.1

def topWall : Finset (Quad n) :=
  (interior n).filter fun i => f i.1 i.2.2.1 = f i.1 i.2.2.2

def leftWall : Finset (Quad n) :=
  (interior n).filter fun i => f i.1 i.2.2.1 = f i.2.1 i.2.2.1

def opposite : Finset (Quad n) :=
  univ.filter fun i => f i.1 i.2.2.1 = f i.2.1 i.2.2.2

def anti : Finset (Quad n) := interior n ∩ opposite f

def mainDiag : Finset (Quad n) :=
  (interior n).filter fun i => f i.1 i.2.2.2 = f i.2.1 i.2.2.1

theorem card_quad : (univ : Finset (Quad n)).card = n ^ 4 := by
  simp [Quad, Fintype.card_prod]
  ring

theorem card_ne (a : Fin n) : (univ.filter fun x : Fin n => x ≠ a).card = n - 1 := by
  have he : (univ.filter (fun x : Fin n => x ≠ a)) = univ \ {a} := by ext x; simp
  rw [he, card_sdiff_of_subset (subset_univ _), card_singleton, card_univ, Fintype.card_fin]

theorem card_distinct_pair :
    ((univ : Finset (Cell n)).filter fun p => p.1 ≠ p.2).card = n * (n - 1) := by
  let pair := (univ : Finset (Cell n)).filter fun p => p.1 ≠ p.2
  have hp : pair.card = n * (n - 1) := by
    have hf := card_eq_sum_card_fiberwise (f := Prod.fst) (s := pair)
      (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)
    rw [hf]
    simp only [pair, filter_filter]
    have he (a : Fin n) :
        (univ.filter fun p : Cell n => p.1 ≠ p.2 ∧ p.1 = a).card = n - 1 := by
      rw [← card_ne a]
      apply card_nbij' Prod.snd (fun b => (a,b))
      · rintro ⟨x,y⟩ h
        simp at h ⊢
        exact h.2 ▸ Ne.symm h.1
      · intro b h
        simp at h ⊢
        exact Ne.symm h
      · rintro ⟨x,y⟩ h
        simp at h ⊢
        exact h.2.symm
      · intro b _
        rfl
    simp [he]
  exact hp

theorem card_interior : (interior n).card = (n * (n - 1)) ^ 2 := by
  let pair := (univ : Finset (Cell n)).filter fun p => p.1 ≠ p.2
  have hp : pair.card = n * (n - 1) := card_distinct_pair
  have hcard : (interior n).card = (pair ×ˢ pair).card := by
    apply card_nbij' (fun i => ((i.1,i.2.1),(i.2.2.1,i.2.2.2)))
      (fun p => (p.1.1,p.1.2,p.2.1,p.2.2))
    · intro i hi
      simpa [interior, pair] using hi
    · intro i hi
      simpa [interior, pair] using hi
    · intro i _
      rfl
    · intro i _
      rfl
  rw [hcard, card_product, hp, pow_two]

theorem card_rowMark : (rowMark n).card = n ^ 2 := by
  rw [rowMark, card_image_of_injective]
  · simp [Cell, Fintype.card_prod, pow_two]
  · intro a b h
    exact Prod.ext (congrArg (fun p : Quad n => p.1) h) (congrArg (fun p : Quad n => p.2.1) h)

theorem card_colMark : (colMark n).card = n ^ 2 := by
  rw [colMark, card_image_of_injective]
  · simp [Cell, Fintype.card_prod, pow_two]
  · intro a b h
    exact Prod.ext (congrArg (fun p : Quad n => p.1) h) (congrArg (fun p : Quad n => p.2.2.1) h)

theorem card_diagMark : (diagMark n).card = n := by
  rw [diagMark, card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.fst h

theorem marks_inter : rowMark n ∩ colMark n = diagMark n := by
  ext p
  constructor
  · intro hp
    obtain ⟨hr,hc⟩ := mem_inter.mp hp
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hr
    obtain ⟨⟨u,v⟩,_,hv⟩ := mem_image.mp hc
    have hab : a = b := (congrArg Prod.fst hv).symm.trans
      (congrArg (fun p : Quad n => p.2.1) hv)
    exact mem_image.mpr ⟨a, mem_univ _, by simp [hab]⟩
  · intro hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact mem_inter.mpr ⟨mem_image.mpr ⟨(a,a),mem_univ _,rfl⟩,
      mem_image.mpr ⟨(a,a),mem_univ _,rfl⟩⟩

theorem repeated_image_subset :
    (repeated n).image (orderedOutput f) ⊆ rowMark n ∪ colMark n := by
  rintro p hp
  obtain ⟨⟨x,z,y,w⟩, hi, rfl⟩ := mem_image.mp hp
  have h : ¬(x ≠ z ∧ y ≠ w) := by simpa [repeated, interior] using hi
  by_cases hx : x = z
  · subst z
    exact mem_union_left _ (mem_image.mpr ⟨(f x y, f x w),mem_univ _,rfl⟩)
  · have hy : y = w := by tauto
    subst w
    exact mem_union_right _ (mem_image.mpr ⟨(f x y, f z y),mem_univ _,rfl⟩)

theorem card_topWall : (topWall f).card = (rowRepeat f).card * (n - 1) := by
  classical
  have hf := card_eq_sum_card_fiberwise
    (f := fun i : Quad n => (i.1,i.2.2.1,i.2.2.2))
    (s := topWall f) (t := rowRepeat f) (by
      intro i hi
      simp [topWall, interior, rowRepeat] at hi ⊢
      exact ⟨hi.1.2, hi.2⟩)
  rw [hf]
  have he (p : Fin n × Fin n × Fin n) (hp : p ∈ rowRepeat f) :
      ((topWall f).filter fun i => (i.1,i.2.2.1,i.2.2.2) = p).card = n - 1 := by
    obtain ⟨x,y,w⟩ := p
    simp [rowRepeat] at hp
    rw [← card_ne x]
    apply card_nbij' (fun i => i.2.1) (fun z => (x,z,y,w))
    · rintro ⟨a,b,c,d⟩ h
      simp [topWall, interior] at h ⊢
      exact h.2.1 ▸ Ne.symm h.1.1.1
    · intro a ha
      simp at ha
      simp [topWall, interior, Ne.symm ha, hp]
    · rintro ⟨a,b,c,d⟩ h
      simp [topWall, interior] at h ⊢
      exact ⟨h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩
    · intro i _
      rfl
  rw [sum_congr rfl he]
  simp [Nat.mul_comm]

theorem card_leftWall : (leftWall f).card = (colRepeat f).card * (n - 1) := by
  change (leftWall f).card = (rowRepeat (Function.swap f)).card * (n - 1)
  rw [← card_topWall (Function.swap f)]
  apply card_nbij' (fun i => (i.2.2.1,i.2.2.2,i.1,i.2.1))
    (fun i => (i.2.2.1,i.2.2.2,i.1,i.2.1))
  · intro i hi
    simpa [leftWall, topWall, interior, Function.swap, and_comm] using hi
  · intro i hi
    simpa [leftWall, topWall, interior, Function.swap, and_comm] using hi
  · intro i _
    rfl
  · intro i _
    rfl

theorem topWall_image_le : ((topWall f).image (orderedOutput f)).card ≤ n ^ 3 := by
  let g := fun p : Fin n × Fin n × Fin n => (p.1,p.1,p.2.1,p.2.2)
  have h : (topWall f).image (orderedOutput f) ⊆ univ.image g := by
    intro p hp
    obtain ⟨⟨x,z,y,w⟩, hi, rfl⟩ := mem_image.mp hp
    have hh := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨(f x y,f z y,f z w), mem_univ _, by simp [g, orderedOutput, hh]⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp [Fintype.card_prod, pow_succ, Nat.mul_assoc]))

theorem leftWall_image_le : ((leftWall f).image (orderedOutput f)).card ≤ n ^ 3 := by
  let g := fun p : Fin n × Fin n × Fin n => (p.1,p.2.1,p.1,p.2.2)
  have h : (leftWall f).image (orderedOutput f) ⊆ univ.image g := by
    intro p hp
    obtain ⟨⟨x,z,y,w⟩, hi, rfl⟩ := mem_image.mp hp
    have hh := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨(f x y,f x w,f z w), mem_univ _, by simp [g, orderedOutput, hh]⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp [Fintype.card_prod, pow_succ, Nat.mul_assoc]))

end SymmetricSquare
