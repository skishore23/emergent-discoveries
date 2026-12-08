module

public import Publication.ChronologicalReplay.Geometry

@[expose] public section

open scoped BigOperators
open Finset
namespace ChronologicalReplay

/-- Two distinct horizontal coordinates on one exposed face force two
dictionary slots on that face, for arbitrary real normalized mixtures. -/
theorem face_needs_two (x y w v : Fin 3 → ℝ)
    (wy : ∀ i, y i ≤ 1) (wn : ∀ i, 0 ≤ w i) (vn : ∀ i, 0 ≤ v i)
    (wt : ∑ i, w i = 1) (vt : ∑ i, v i = 1)
    (wh : ∑ i, w i*y i = 1) (vh : ∑ i, v i*y i = 1)
    (distinct : (∑ i, w i*x i) ≠ ∑ i, v i*x i) :
    ∃ i j, i ≠ j ∧ y i = 1 ∧ y j = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! no
    have zero (j) : w j = 0 := le_antisymm (no j) (wn j)
    simp [zero] at wt
  have top := exposed_saturation w y wn wy wt wh i hi
  by_contra! no
  have zeroOther (a : Fin 3 → ℝ) (an : ∀ i, 0 ≤ a i)
      (atotal : ∑ i, a i = 1) (ay : ∑ i, a i*y i = 1) (j : Fin 3)
      (ji : j ≠ i) : a j = 0 := by
    by_contra nz
    have jt := exposed_saturation a y an wy atotal ay j (lt_of_le_of_ne (an j) (Ne.symm nz))
    exact no j i ji jt top
  have collapse (a : Fin 3 → ℝ) (an : ∀ i, 0 ≤ a i)
      (atotal : ∑ i, a i = 1) (ay : ∑ i, a i*y i = 1) :
      (∑ j, a j*x j) = x i := by
    have single : (∑ j, a j) = a i :=
      sum_eq_single i (fun j _ h => zeroOther a an atotal ay j h) (by simp)
    have one : a i = 1 := single.symm.trans atotal
    rw [sum_eq_single i,one,one_mul]
    · intro j _ h
      rw [zeroOther a an atotal ay j h,zero_mul]
    · simp
  exact distinct ((collapse w wn wt wh).trans (collapse v vn vt vh).symm)

theorem two_faces_exceed_three (y : Fin 3 → ℝ)
    (top : ∃ i j, i ≠ j ∧ y i = 1 ∧ y j = 1)
    (bottom : ∃ i j, i ≠ j ∧ y i = -1 ∧ y j = -1) : False := by
  classical
  obtain ⟨i,j,ij,hi,hj⟩ := top
  obtain ⟨k,l,kl,hk,hl⟩ := bottom
  have ik : i ≠ k := by intro e; rw [e,hk] at hi; norm_num at hi
  have il : i ≠ l := by intro e; rw [e,hl] at hi; norm_num at hi
  have jk : j ≠ k := by intro e; rw [e,hk] at hj; norm_num at hj
  have jl : j ≠ l := by intro e; rw [e,hl] at hj; norm_num at hj
  have cap := card_le_univ ({i,j,k,l} : Finset (Fin 3))
  simp [ij,ik,il,jk,jl,kl] at cap

#print axioms face_needs_two
#print axioms two_faces_exceed_three
end ChronologicalReplay
