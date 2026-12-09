import Publication.StructuralRounding.Source.Methods34Geometry
import Mathlib.Tactic.Tauto
import Publication.StructuralRounding.Source.Methods27RouteTools

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks

open MiddleBoundary
open LinearResidual (OrdinaryReach RetainedReach Blocked ExactRepair)

variable {n N d : ℕ} {G : FourArcs n} {D : Finset (Fin n)}

def skeletonKept (D : Finset (Fin n)) : Base n → Prop
  | .inl x => kept D x
  | .inr _ => True

def tokenKept (D : Finset (Fin n)) : Token G → Prop
  | .inl x => skeletonKept D x
  | .inr _ => True

def skeletonOrigin : Base n → FourVertex n
  | .inl x => x
  | .inr false => .inl 0
  | .inr true => .inl 3

def tokenOrigin : Token G → FourVertex n
  | .inl x => skeletonOrigin x
  | .inr ⟨e,_⟩ => skeletonOrigin e.val.1

theorem skeleton_kept_origin (x : Base n) :
    skeletonKept D x ↔ kept D (skeletonOrigin x) := by
  rcases x with x | b
  · rfl
  · cases b <;> rfl

theorem skeleton_step_origin {x y : Base n} (h : baseOrdinary G x y) :
    skeletonOrigin x = skeletonOrigin y ∨ G (skeletonOrigin x) (skeletonOrigin y) := by
  rcases x with x | x <;> rcases y with y | y
  · exact .inr h
  · cases y
    · exact .inl h
    · cases h
  · cases x
    · cases h
    · exact .inl h.symm
  · cases x <;> cases y <;> cases h

theorem ordinary_track_walk (e : BaseEdge G)
    (hl : skeletonKept D e.val.1) (hr : skeletonKept D e.val.2) :
    Walk (nativeOrdinary G) (tokenKept D) (.inl e.val.1) (.inl e.val.2) := by
  let P : Chain (nativeOrdinary G) (tokenKept D) (.inl e.val.1) (.inl e.val.2) (Interior e+1) :=
    ⟨trackVertex e,track_start e,track_end e,track_step e,?_⟩
  · exact P.walk
  · intro i
    rcases track_vertex_cases e i with ⟨_,h⟩ | ⟨j,_,h⟩ | ⟨_,h⟩
    · rw [h]; exact hl
    · rw [h]; trivial
    · rw [h]; exact hr

theorem contract_step {x y : Token G} (h : nativeOrdinary G x y)
    (hx : kept D (tokenOrigin x)) (hy : tokenKept D y) :
    kept D (tokenOrigin y) ∧
      (tokenOrigin x = tokenOrigin y ∨ G (tokenOrigin x) (tokenOrigin y)) := by
  obtain ⟨e,i,rfl,rfl⟩ := ordinary_as_track.mp h
  rcases track_step_cases e i with ⟨j,_,hx',hy'⟩ | ⟨j,k,_,hx',hy'⟩ | ⟨j,hx',hy'⟩
  · rw [hx'] at hx
    rw [hx',hy']
    exact ⟨hx,.inl rfl⟩
  · rw [hx'] at hx
    rw [hx',hy']
    exact ⟨hx,.inl rfl⟩
  · rw [hy'] at hy
    rw [hx',hy']
    exact ⟨(skeleton_kept_origin _).mp hy,skeleton_step_origin e.property⟩

theorem contract_walk {x y : Token G}
    (h : Walk (nativeOrdinary G) (tokenKept D) x y)
    (hx : kept D (tokenOrigin x)) :
    Walk G (kept D) (tokenOrigin x) (tokenOrigin y) := by
  induction h with
  | refl => exact .refl _ hx
  | @step x y z _ hxy hyz ih =>
    obtain ⟨hy,he | he⟩ := contract_step hxy hx hyz.first
    · exact he.symm ▸ ih hy
    · exact .step hx he (ih hy)

theorem lift_walk {x y : FourVertex n} (h : Walk G (kept D) x y) :
    Walk (nativeOrdinary G) (tokenKept D) (.inl (.inl x)) (.inl (.inl y)) := by
  induction h with
  | refl x hx => exact .refl _ hx
  | @step x y z hx hxy hyz ih =>
    let e : BaseEdge G := ⟨(.inl x,.inl y),hxy⟩
    exact (ordinary_track_walk e hx hyz.first).append ih

theorem mapped_delete_iff (enc : Token G ≃ Fin N) (x : Token G) :
    enc x ∉ D.map (core enc) ↔ tokenKept D x := by
  constructor
  · intro h
    rcases x with (x | b) | p
    · rcases x with a | x
      · trivial
      · exact fun hx => h (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
    · trivial
    · trivial
  · intro h he
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp he
    have eq : (Sum.inl (.inl (.inr u)) : Token G) = x := enc.injective he
    subst x
    exact h hu

theorem walk_encode_iff (enc : Token G ≃ Fin N) (w : Fin N → Word d)
    (ord : ∀ x y, Mixed.directedGap 2 w (enc x) (enc y) ↔ nativeOrdinary G x y)
    (x y : Token G) :
    OrdinaryReach w (D.map (core enc)) (enc x) (enc y) ↔
    Walk (nativeOrdinary G) (tokenKept D) x y := by
  constructor
  · intro h
    have hh := walk_map_stutter (B := nativeOrdinary G) (J := tokenKept D) h enc.symm
      (fun a ha => (mapped_delete_iff enc (enc.symm a)).mp (by simpa using ha))
      (fun a b _ _ hab => .inr ((ord (enc.symm a) (enc.symm b)).mp (by simpa using hab)))
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    exact walk_map_stutter h enc (fun a ha => (mapped_delete_iff enc a).mpr ha)
      (fun a b _ _ hab => .inr ((ord a b).mpr hab))

theorem ordinary_reach_source (enc : Token G ≃ Fin N) (w : Fin N → Word d)
    (ord : ∀ x y, Mixed.directedGap 2 w (enc x) (enc y) ↔ nativeOrdinary G x y)
    (a b : Fin 4) :
    OrdinaryReach w (D.map (core enc)) (enc (.inl (.inl (.inl a)))) (enc (.inl (.inl (.inl b)))) ↔
      RetainedReach G (kept D) (.inl a) (.inl b) := by
  rw [walk_encode_iff enc w ord]
  exact ⟨fun h => contract_walk h trivial,lift_walk⟩


theorem native_repair_core (enc : Token G ≃ Fin N) (w : Fin N → Word d) (q : Word d)
    (guard : SeparatedTwoMarkDag w q (enc (.inl (baseTerminal n 0)))
      (enc (.inl (baseTerminal n 3))) (enc (.inl (leftPort n)))
      (enc (.inl (baseTerminal n 1))) (enc (.inl (baseTerminal n 2))) (enc (.inl (rightPort n))))
    (ord : ∀ x y, Mixed.directedGap 2 w (enc x) (enc y) ↔ nativeOrdinary G x y) :
    ExactRepair w q (D.map (core enc)) ↔ ThreeRequests G D := by
  let s := enc (.inl (baseTerminal n 0))
  let t := enc (.inl (baseTerminal n 3))
  let u := enc (.inl (leftPort n))
  let a := enc (.inl (baseTerminal n 1))
  let b := enc (.inl (baseTerminal n 2))
  let z := enc (.inl (rightPort n))
  let B := Blocked (Mixed.directedGap 2 w) (D.map (core enc))
  have hsu : OrdinaryReach w (D.map (core enc)) s u := by
    let e : BaseEdge G := ⟨(baseTerminal n 0,leftPort n),rfl⟩
    exact (walk_encode_iff enc w ord _ _).mpr (ordinary_track_walk e trivial trivial)
  have hzt : OrdinaryReach w (D.map (core enc)) z t := by
    let e : BaseEdge G := ⟨(rightPort n,baseTerminal n 3),rfl⟩
    exact (walk_encode_iff enc w ord _ _).mpr (ordinary_track_walk e trivial trivial)
  have h₁ : B s b ↔ ¬ RetainedReach G (kept D) (.inl 0) (.inl 2) :=
    not_congr (ordinary_reach_source enc w ord 0 2)
  have h₂ : B s t ↔ ¬ RetainedReach G (kept D) (.inl 0) (.inl 3) :=
    not_congr (ordinary_reach_source enc w ord 0 3)
  have h₃ : B a t ↔ ¬ RetainedReach G (kept D) (.inl 1) (.inl 3) :=
    not_congr (ordinary_reach_source enc w ord 1 3)
  have hs : ¬ B s u := fun h => h hsu
  have ht : ¬ B z t := fun h => h hzt
  have repair_eq : ExactRepair w q (D.map (core enc)) ↔
      B s t ∧ (B s u ∨ B a t) ∧ (B s b ∨ B z t) :=
    repair_disjunctions guard.2.1 guard.2.2.1
  rw [repair_eq]
  simp only [hs,ht,false_or,or_false,h₁,h₂,h₃,ThreeRequests]
  tauto

#print axioms native_repair_core
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks
