module

public import Publication.Calibration.Fiber
public import Publication.Calibration.ProbePair

@[expose] public section

open scoped BigOperators
open Finset
namespace Release.Coordinates

variable {m : ℕ}

def pref {I : Type*} (x : ℝ) (v : Vec I) : Vec (Option I)
  | none => x
  | some i => v i

def border {I : Type*} (a : ℝ) (c : Vec I) (B : Mat I) : Mat (Option I)
  | none, none => a
  | none, some j => c j
  | some i, none => c i
  | some i, some j => B i j

noncomputable def pairLaw (d f : Vec (Native m)) (h b : ℝ) : Mat (Native m) :=
  assemble (d none)
    (pref h (fun i => f (some (some i))*f none/b))
    (border (d (some none)) (fun i => f (some (some i))*f (some none)/b)
      (fun i j => if i = j then d (some (some i)) else 0))

theorem first_native_reply (d f : Vec (Native m)) (dp : ∀ i, 0 < d i)
    (active : f none ≠ 0 ∨ f (some none) ≠ 0) :
    ∃ R : Mat (Native m), ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧
      observed R d (join x (pref y 0)) f := by
  obtain ⟨h,x,y,b,hx,hy,_,eqx,eqy,crossEq,energy⟩ :=
    ProbePair.first_reply (d none) (d (some none)) (f none) (f (some none))
      (fun i : Fin m => d (some (some i))) (fun i => f (some (some i)))
      (dp none) (dp (some none)) (fun i => dp (some (some i))) active
  let R := pairLaw d f h b
  refine ⟨R,x,y,hx,hy,?_,?_,?_,?_⟩
  · unfold R pairLaw
    rw [assembled_symmetric]
    intro i j
    cases i with
    | none => cases j <;> rfl
    | some i =>
      cases j with
      | none => rfl
      | some j =>
        by_cases e : i = j
        · subst j
          rfl
        · simp [border,e,Ne.symm e]
  · unfold R pairLaw
    rw [assembled_positive]
    intro u z nz
    let v := z none
    let w (i : Fin m) := z (some i)
    have nonzero : u ≠ 0 ∨ v ≠ 0 ∨ ∃ i, w i ≠ 0 := by
      by_contra! e
      apply (nz.resolve_left (fun hh => hh e.1))
      funext i
      cases i with
      | none => exact e.2.1
      | some i => exact e.2.2 i
    have e := energy u v w nonzero
    have extract (t : ℝ) :
        (∑ i : Fin m, (f (some (some i))*t/b)*w i) =
          (∑ i : Fin m, f (some (some i))*w i)*t/b := by
      simp only [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    have inner (i : Tail m) :
        mv (border (d (some none)) (fun i : Fin m => f (some (some i))*f (some none)/b)
          (fun i j => if i = j then d (some (some i)) else 0)) z i =
        match i with
        | none => d (some none)*v + ∑ j, (f (some (some j))*f (some none)/b)*w j
        | some j => (f (some (some j))*f (some none)/b)*v + d (some (some j))*w j := by
      cases i with
      | none => simp [mv,dot,Fintype.sum_option,border,v,w]
      | some i => simp [mv,dot,Fintype.sum_option,border,v,w,ite_mul]
    change 0 < d none*u^2+2*u*dot (pref h (fun i => f (some (some i))*f none/b)) z + dot z (mv _ z)
    unfold dot
    simp only [Fintype.sum_option,pref,inner,mul_add,sum_add_distrib]
    have mass : (∑ i : Fin m, w i*((f (some (some i))*f (some none)/b)*v)) =
        (∑ i : Fin m, f (some (some i))*w i)*f (some none)*v/b := by
      simp only [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    rw [mass, extract, extract]
    convert e using 1
    have eq (i : Fin m) : z (some i) * (d (some (some i))*w i) =
        d (some (some i))*(w i)^2 := by dsimp [w]; ring
    simp_rw [eq]
    ring
  · funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => rfl
      | some i => simp [R,pairLaw,diag,assemble,border]
  · funext i
    cases i with
    | none => simpa [R,pairLaw,mv,dot,Fintype.sum_option,assemble,join,pref] using eqx
    | some i =>
      cases i with
      | none => simpa [R,pairLaw,mv,dot,Fintype.sum_option,assemble,join,pref,border] using eqy
      | some i => simpa [R,pairLaw,mv,dot,Fintype.sum_option,assemble,join,pref,border] using crossEq i

end Release.Coordinates
