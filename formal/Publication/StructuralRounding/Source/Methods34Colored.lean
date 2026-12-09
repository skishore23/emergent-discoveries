import Publication.StructuralRounding.Source.Methods33SeparatedMarksStatement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks

open MiddleBoundary
open LinearResidual (RetainedReach)

variable {n : ℕ} {E : Fin n → Fin n → Prop} {color : Fin n → Fin 3}
variable {D : Finset (Fin n)}

def coloredRank (color : Fin n → Fin 3) : FourVertex n → ℕ
  | .inl i => ([0,1,5,6] : List ℕ).getD i.val 0
  | .inr x => 2 + (color x).val

theorem colored_dag : ForwardDag (coloredHost E color) := by
  refine ⟨coloredRank color,?_,?_⟩
  · intro x y he
    rcases x with i | x <;> rcases y with j | y
    · cases he
    · rcases he with ⟨rfl,hc⟩ | ⟨rfl,hc⟩ <;> simp [coloredRank,hc]
    · rcases he with ⟨hc,rfl⟩ | ⟨hc,rfl⟩ <;> simp [coloredRank,hc]
    · have hc := he.2
      change (color x).val < (color y).val at hc
      simp only [coloredRank]
      omega
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [coloredRank,Fin.lt_def] at h <;> norm_num [coloredRank]

theorem no_uncovered_arc (hc : graphCover E D) {x y : Fin n}
    (hx : kept D (.inr x)) (hy : kept D (.inr y))
    (h : coloredHost E color (.inr x) (.inr y)) : False :=
  (hc x y h.1).elim hx hy

theorem cover_requests (hc : graphCover E D) : ThreeRequests (coloredHost E color) D := by
  let fromS : FourVertex n → Prop
    | .inl i => i = 0
    | .inr x => color x = 0
  let fromA : FourVertex n → Prop
    | .inl i => i = 1 ∨ i = 2
    | .inr x => color x = 1
  have stepS (x y) (hx : kept D x) (hy : kept D y)
      (he : coloredHost E color x y) (h : fromS x) : fromS y := by
    rcases x with i | x <;> rcases y with j | y
    · cases he
    · rcases he with ⟨_,h0⟩ | ⟨he,_⟩
      · exact h0
      · change i = 0 at h
        exact (by rw [h] at he; contradiction)
    · change color x = 0 at h
      rcases he with ⟨h1,_⟩ | ⟨h2,_⟩
      · rw [h] at h1
        contradiction
      · rw [h] at h2
        contradiction
    · exact (no_uncovered_arc hc hx hy he).elim
  have stepA (x y) (hx : kept D x) (hy : kept D y)
      (he : coloredHost E color x y) (h : fromA x) : fromA y := by
    rcases x with i | x <;> rcases y with j | y
    · cases he
    · change i = 1 ∨ i = 2 at h
      rcases he with ⟨h0,_⟩ | ⟨_,h1⟩
      · rw [h0] at h
        exact (by rcases h with h | h <;> contradiction)
      · exact h1
    · change color x = 1 at h
      rcases he with ⟨_,h2⟩ | ⟨hc₂,_⟩
      · exact .inr h2
      · rw [h] at hc₂
        contradiction
    · exact (no_uncovered_arc hc hx hy he).elim
  refine ⟨?_,?_,?_⟩
  · intro hw
    have hh := hw.propagate (P := fromS) stepS (show fromS (.inl 0) from rfl)
    exact (by decide : (2 : Fin 4) ≠ 0) hh
  · intro hw
    have hh := hw.propagate (P := fromS) stepS (show fromS (.inl 0) from rfl)
    exact (by decide : (3 : Fin 4) ≠ 0) hh
  · intro hw
    have hh := hw.propagate (P := fromA) stepA (show fromA (.inl 1) from .inl rfl)
    exact hh.elim (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)

theorem requests_cover (sym : ∀ x y, E x y ↔ E y x)
    (cross : ∀ x y, E x y → color x ≠ color y)
    (hd : ThreeRequests (coloredHost E color) D) : graphCover E D := by
  classical
  have bad (x y : Fin n) (he : E x y) (hl : color x < color y)
      (hx : x ∉ D) (hy : y ∉ D) : False := by
    have assemble (a b : Fin 4) (ha : coloredHost E color (.inl a) (.inr x))
        (hb : coloredHost E color (.inr y) (.inl b)) :
        RetainedReach (coloredHost E color) (kept D) (.inl a) (.inl b) :=
      .step trivial ha (.step (show kept D (.inr x) from hx)
        (show coloredHost E color (.inr x) (.inr y) from ⟨he,hl⟩)
        (.step (show kept D (.inr y) from hy) hb (.refl _ trivial)))
    have colors : (color x = 0 ∧ color y = 1) ∨ (color x = 0 ∧ color y = 2) ∨
        (color x = 1 ∧ color y = 2) :=
      (by decide : ∀ a b : Fin 3, a < b →
        (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)) _ _ hl
    rcases colors with ⟨h0,h1⟩ | ⟨h0,h2⟩ | ⟨h1,h2⟩
    · exact hd.1 (assemble 0 2 (.inl ⟨rfl,h0⟩) (.inl ⟨h1,rfl⟩))
    · exact hd.2.1 (assemble 0 3 (.inl ⟨rfl,h0⟩) (.inr ⟨h2,rfl⟩))
    · exact hd.2.2 (assemble 1 3 (.inr ⟨rfl,h1⟩) (.inr ⟨h2,rfl⟩))
  intro x y h
  by_contra hn
  have hx : x ∉ D := fun hx => hn (.inl hx)
  have hy : y ∉ D := fun hy => hn (.inr hy)
  rcases lt_or_gt_of_ne (cross x y h) with hl | hl
  · exact bad x y h hl hx hy
  · exact bad y x ((sym x y).mp h) hl hy hx

theorem tripartite_three_requests : TripartiteThreeRequests :=
  fun _ _ _ sym cross => ⟨colored_dag,fun _ => ⟨cover_requests,requests_cover sym cross⟩⟩

#print axioms tripartite_three_requests

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks
