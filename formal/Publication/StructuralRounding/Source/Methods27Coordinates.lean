import Publication.StructuralRounding.Source.Methods27Certificates
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

open Mixed

local instance (a b : Fin 7) : Decidable (near a b) := by unfold near; infer_instance

variable {N : ℕ}

def pairMark (u v x : Fin N) : Fin 7 :=
  if x = u then 0 else if x = v then 2 else 1

noncomputable def pairValue (E : Fin N → Fin N → Prop) (u v x : Fin N) : Fin 7 := by
  classical
  exact if u < v ∧ ¬ E u v ∧ ¬ E v u then pairMark u v x else 1

def exposedValue (s t x : Fin N) : Fin 7 := if x = s ∨ x = t then 1 else 2

noncomputable def literalWord (E : Fin N → Fin N → Prop) (a : Fin N → Fin 7)
    (s t x : Fin N) : Word (N*N+1) :=
  Fin.cons (a x) (Fin.cons (exposedValue s t x) (fun k =>
    pairValue E (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 x))

def literalOutside (N : ℕ) : Word (N*N+1) :=
  Fin.cons 0 (Fin.cons 0 (fun _ => 1))

theorem coord_format (u v : Fin N) :
    pairCoordinate u v = (finProdFinEquiv (u,v)).succ.succ := by
  have h := (finProdFinEquiv (u,v)).isLt
  have hs : 2 + u.val * N + v.val < N*N+2 := by
    change v.val + N * u.val < N * N at h
    rw [Nat.mul_comm N u.val] at h
    omega
  apply Fin.ext
  change (2+u.val*N+v.val) % (N*N+2) = v.val + N*u.val + 1 + 1
  rw [Nat.mod_eq_of_lt hs,Nat.mul_comm N u.val]
  omega

theorem literal_pair (E : Fin N → Fin N → Prop) (a : Fin N → Fin 7)
    (s t u v x : Fin N) :
    literalWord E a s t x (pairCoordinate u v) = pairValue E u v x := by
  rw [coord_format]
  change pairValue E (finProdFinEquiv.symm (finProdFinEquiv (u,v))).1
    (finProdFinEquiv.symm (finProdFinEquiv (u,v))).2 x = _
  rw [Equiv.symm_apply_apply]

theorem pair_near_of_arc {E : Fin N → Fin N → Prop} {x y : Fin N}
    (h : E x y ∨ E y x) (u v : Fin N) :
    near (pairValue E u v x) (pairValue E u v y) := by
  classical
  unfold pairValue
  split
  · rename_i missing
    have no1 : ¬ (x = u ∧ y = v) := by
      rintro ⟨rfl,rfl⟩
      exact h.elim missing.2.1 missing.2.2
    have no2 : ¬ (x = v ∧ y = u) := by
      rintro ⟨rfl,rfl⟩
      exact h.elim missing.2.2 missing.2.1
    unfold pairMark
    split
    · rename_i hx
      split
      · decide
      · split
        · rename_i hy
          exact (no1 ⟨hx,hy⟩).elim
        · decide
    · split
      · rename_i hx
        split
        · rename_i hy
          exact (no2 ⟨hx,hy⟩).elim
        · split <;> decide
      · split
        · decide
        · split <;> decide
  · decide

theorem literal_contact (E : Fin N → Fin N → Prop) (a : Fin N → Fin 7) (s t : Fin N)
    {x y : Fin N} (hne : x ≠ y) :
    transNear (literalWord E a s t) x y ↔ E x y ∨ E y x := by
  classical
  constructor
  · intro h
    by_contra hn
    have separate (u v : Fin N) (huv : u < v) (hu : ¬ E u v) (hv : ¬ E v u) :
        ¬ near (pairValue E u v u) (pairValue E u v v) := by
      have hneq : v ≠ u := ne_of_gt huv
      simp only [pairValue,show u < v ∧ ¬ E u v ∧ ¬ E v u from ⟨huv,hu,hv⟩,
        ite_true,pairMark,hneq,ite_false]
      decide
    have contact (u v : Fin N) (hh :
        ∀ k : Fin (N*N+1), near
          (literalWord E a s t u k.succ) (literalWord E a s t v k.succ)) :
        near (pairValue E u v u) (pairValue E u v v) := by
      have hn := hh (finProdFinEquiv (u,v)).succ
      rw [← coord_format,literal_pair,literal_pair] at hn
      exact hn
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact separate x y hxy (fun h => hn (.inl h)) (fun h => hn (.inr h)) (contact x y h.2)
    · exact separate y x hyx (fun h => hn (.inr h)) (fun h => hn (.inl h))
        (contact y x (fun k => (near_swap _ _).mp (h.2 k)))
  · intro h
    refine ⟨hne,fun k => Fin.cases ?_ (fun z => ?_) k⟩
    · change near (exposedValue s t x) (exposedValue s t y)
      unfold exposedValue
      split <;> split <;> decide
    · exact pair_near_of_arc h _ _

theorem literal_legal (E : Fin N → Fin N → Prop) (a : Fin N → Fin 7)
    (s t x : Fin N) (p : Fin 3) :
    apart (shift (literalWord E a s t x) p) (literalOutside N) ↔
      (x ≠ s ∧ x ≠ t) ∨ ¬ near (moved (a x) p) 0 := by
  classical
  have tailNear (z : Fin (N*N)) :
      near (pairValue E (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 x) 1 := by
    unfold pairValue pairMark
    split
    · split
      · decide
      · split <;> decide
    · decide
  constructor
  · rintro ⟨k,hk⟩
    refine Fin.cases (fun h => Or.inr h) (fun j h => ?_) k hk
    refine Fin.cases (fun h => Or.inl ?_) (fun z hz => (hz (tailNear z)).elim) j h
    change ¬ near (exposedValue s t x) 0 at h
    by_cases he : x = s ∨ x = t
    · exact (h (by simp only [exposedValue,ite_eq_left he]; decide)).elim
    · exact ⟨fun hs => he (.inl hs),fun ht => he (.inr ht)⟩
  · rintro (⟨hs,ht⟩ | ha)
    · refine ⟨1,?_⟩
      change ¬ near (exposedValue s t x) 0
      simp only [exposedValue,ite_eq_right (show ¬ (x = s ∨ x = t) from fun h => h.elim hs ht)]
      decide
    · exact ⟨0,ha⟩

theorem literal_distinct (E : Fin N → Fin N → Prop) (a : Fin N → Fin 7)
    (s t x : Fin N) (p : Fin 3) :
    literalOutside N ≠ shift (literalWord E a s t x) p := by
  intro h
  have hh := congrFun h 1
  change (0 : Fin 7) = exposedValue s t x at hh
  unfold exposedValue at hh
  split at hh <;> contradiction

#print axioms literal_contact
#print axioms literal_legal
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
