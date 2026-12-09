import Publication.StructuralRounding.Source.Methods35FractionalResidualStatement
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.FractionalResidual

open scoped BigOperators
open SeparatedMarks
open MiddleBoundary

variable {n : ℕ} {G : FourArcs n} {D : Finset (Fin n)}

theorem support_mem (p : List (FourVertex n)) (x : Fin n) :
    x ∈ walkSupport p ↔ Sum.inr x ∈ p := by
  simp only [walkSupport,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,he⟩
    rcases v with i | i
    · cases he
    · change some i = some x at he
      cases he
      exact hv
  · exact fun h => ⟨.inr x,h,rfl⟩

theorem retained_list_to_walk {α : Type} {A : α → α → Prop} {K : α → Prop}
    (p : List α) (x y : α) (hx : K x) (hy : K y)
    (hp : ∀ v ∈ p, K v) (hc : List.IsChain A (x :: (p ++ [y]))) :
    Walk A K x y := by
  induction p generalizing x with
  | nil => exact .step hx (by simpa using hc) (.refl _ hy)
  | cons v p ih =>
    have h : List.IsChain A (x :: v :: (p ++ [y])) := hc
    exact .step hx h.rel (ih v (hp v (by simp)) (fun u hu => hp u (by simp [hu])) h.tail)

theorem retained_walk_to_list {α : Type} {A : α → α → Prop} {K : α → Prop} {x y : α}
    (h : Walk A K x y) :
    x = y ∨ ∃ p : List α, List.IsChain A (x :: (p ++ [y])) ∧ ∀ v ∈ p, K v := by
  induction h with
  | refl => exact .inl rfl
  | @step x y z hx hxy hyz ih =>
    rcases ih with rfl | ⟨p,hp,hkeep⟩
    · exact .inr ⟨[],by simpa using hxy,by simp⟩
    · refine .inr ⟨y::p,?_,?_⟩
      · exact List.IsChain.cons_cons hxy hp
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hyz.first
        · exact hkeep _ hv

theorem requests_no_walk :
    ThreeRequests G D ↔ ∀ a b : Fin 4, Requested a b →
      ¬ Walk G (kept D) (.inl a) (.inl b) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ a b (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h₁
    · exact h₂
    · exact h₃
  · intro h
    exact ⟨h 0 2 (.inl ⟨rfl,rfl⟩),h 0 3 (.inr (.inl ⟨rfl,rfl⟩)),
      h 1 3 (.inr (.inr ⟨rfl,rfl⟩))⟩

theorem forbidden_walk_kept {S : Finset (Fin n)} (h : ForbiddenSupport G S)
    (hk : ∀ x ∈ S, x ∉ D) :
    ∃ a b : Fin 4, Requested a b ∧ Walk G (kept D) (.inl a) (.inl b) := by
  obtain ⟨a,b,p,hr,hp,rfl⟩ := h
  refine ⟨a,b,hr,retained_list_to_walk p _ _ trivial trivial ?_ hp⟩
  intro v hv
  rcases v with i | i
  · trivial
  · exact hk i ((support_mem p i).mpr hv)

theorem forbidden_support_of_walk {a b : Fin 4} (hr : Requested a b)
    (h : Walk G (kept D) (.inl a) (.inl b)) :
    ∃ S, ForbiddenSupport G S ∧ ∀ x ∈ S, x ∉ D := by
  rcases retained_walk_to_list h with he | ⟨p,hp,hkeep⟩
  · have hn : a ≠ b := by
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact (hn (Sum.inl.inj he)).elim
  · exact ⟨walkSupport p,⟨a,b,p,hr,hp,rfl⟩,fun x hx => hkeep (.inr x) ((support_mem p x).mp hx)⟩

theorem requests_hit_support :
    ThreeRequests G D ↔ ∀ S, ForbiddenSupport G S → ∃ x ∈ S, x ∈ D := by
  classical
  constructor
  · intro h S hs
    by_contra hn
    obtain ⟨a,b,hr,hw⟩ := forbidden_walk_kept hs (fun x hx hd => hn ⟨x,hx,hd⟩)
    exact requests_no_walk.mp h a b hr hw
  · intro hh
    apply requests_no_walk.mpr
    intro a b hr hw
    obtain ⟨S,hs,hkeep⟩ := forbidden_support_of_walk hr hw
    obtain ⟨x,hx,hd⟩ := hh S hs
    exact hkeep x hx hd

theorem feasible_source_boundary : FeasibleSourceBoundary := by
  classical
  intro n G
  have first : (∃ D, ThreeRequests G D) ↔ ∀ S, ForbiddenSupport G S → S.Nonempty := by
    constructor
    · rintro ⟨D,hD⟩ S hs
      obtain ⟨x,hx,_⟩ := requests_hit_support.mp hD S hs
      exact ⟨x,hx⟩
    · intro h
      exact ⟨Finset.univ,requests_hit_support.mpr (fun S hs => by
        obtain ⟨x,hx⟩ := h S hs
        exact ⟨x,hx,Finset.mem_univ _⟩)⟩
  refine ⟨first,first.trans ?_⟩
  constructor
  · intro h
    refine ⟨fun _ => 1,fun _ => (by decide : (0 : ℚ) ≤ 1),?_⟩
    intro S hs
    have hpos := Finset.card_pos.mpr (h S hs)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hpos
  · rintro ⟨x,hx⟩ S hs
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hr := hx.2 S hs
    rw [he,Finset.sum_empty] at hr
    exact (by decide : ¬ (1 : ℚ) ≤ 0) hr

#print axioms feasible_source_boundary

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.FractionalResidual
