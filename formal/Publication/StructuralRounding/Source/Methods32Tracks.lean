import Publication.StructuralRounding.Source.Methods32Branches
import Publication.StructuralRounding.Source.Methods27Host
import Mathlib.Data.List.OfFn

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.LinearResidual

open Mixed

theorem consecutive_ofFn {α : Type} {k : ℕ} (f : Fin (k+1) → α) (x y : α) :
    consecutive (List.ofFn f) x y ↔
      ∃ i : Fin k, x = f i.castSucc ∧ y = f i.succ := by
  induction k with
  | zero =>
    simp only [List.ofFn_succ,List.ofFn_zero,consecutive_single]
    exact ⟨False.elim,fun ⟨i,_⟩ => i.elim0⟩
  | succ k ih =>
    have hcons : List.ofFn f = f 0 :: f 1 :: List.ofFn (fun i : Fin k => f i.succ.succ) := by
      rw [List.ofFn_succ,List.ofFn_succ]
      rfl
    rw [hcons,consecutive_pair_cons]
    have htail :
        f 1 :: List.ofFn (fun i : Fin k => f i.succ.succ) =
          List.ofFn (fun i : Fin (k+1) => f i.succ) := by
      rw [List.ofFn_succ]
      rfl
    rw [htail,ih]
    constructor
    · rintro (⟨hx,hy⟩ | ⟨i,hx,hy⟩)
      · exact ⟨0,hx,hy⟩
      · exact ⟨i.succ,hx,hy⟩
    · rintro ⟨i,hx,hy⟩
      revert hx hy
      refine Fin.cases ?_ (fun j => ?_) i
      · exact fun hx hy => .inl ⟨hx,hy⟩
      · exact fun hx hy => .inr ⟨j,hx,hy⟩

variable {n : ℕ} {G : OrderedCut.Arcs n}

abbrev Interior (e : SkeletonEdge G) := ordinaryLength e.val.1 e.val.2 - 1

def trackVertex (e : SkeletonEdge G) : Fin (Interior e+2) → ResidualToken G :=
  Fin.cons (.inl e.val.1) (Fin.snoc (α := fun _ => ResidualToken G) (fun i : Fin (Interior e) => (Sum.inr ⟨e,i⟩ : ResidualToken G)) (.inl e.val.2))

theorem track_start (e : SkeletonEdge G) :
    trackVertex e 0 = .inl e.val.1 := rfl

theorem track_inside (e : SkeletonEdge G) (i : Fin (Interior e)) :
    trackVertex e i.castSucc.succ = .inr ⟨e,i⟩ := by
  change Fin.snoc (α := fun _ => ResidualToken G) (fun i : Fin (Interior e) => (Sum.inr ⟨e,i⟩ : ResidualToken G)) (.inl e.val.2) i.castSucc = _
  rw [Fin.snoc_castSucc]

theorem track_end (e : SkeletonEdge G) :
    trackVertex e (Fin.last (Interior e+1)) = .inl e.val.2 := by
  change Fin.snoc (α := fun _ => ResidualToken G) (fun i : Fin (Interior e) => (Sum.inr ⟨e,i⟩ : ResidualToken G)) (.inl e.val.2) (Fin.last _) = _
  rw [Fin.snoc_last]

theorem track_list (e : SkeletonEdge G) :
    List.ofFn (trackVertex e) =
    [.inl e.val.1] ++ List.ofFn (fun i : Fin (Interior e) => (Sum.inr ⟨e,i⟩ : ResidualToken G)) ++ [.inl e.val.2] := by
  rw [List.ofFn_succ]
  change Sum.inl e.val.1 :: List.ofFn (Fin.snoc (α := fun _ => ResidualToken G) (fun i : Fin (Interior e) =>
    Sum.inr ⟨e,i⟩) (.inl e.val.2)) = _
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]

theorem ordinary_as_track {x y : ResidualToken G} :
    residualOrdinary G x y ↔
      ∃ (e : SkeletonEdge G) (i : Fin (Interior e+1)),
        x = trackVertex e i.castSucc ∧ y = trackVertex e i.succ := by
  unfold residualOrdinary
  exact exists_congr (fun e => by rw [← track_list,consecutive_ofFn])

theorem track_step (e : SkeletonEdge G) (i : Fin (Interior e+1)) :
    residualOrdinary G (trackVertex e i.castSucc) (trackVertex e i.succ) :=
  ordinary_as_track.mpr ⟨e,i,rfl,rfl⟩

theorem track_length_bounds (e : SkeletonEdge G) : 1 ≤ Interior e ∧ Interior e ≤ 7 := by
  unfold Interior ordinaryLength
  omega

theorem track_vertex_cases (e : SkeletonEdge G) (i : Fin (Interior e+2)) :
    (i.val = 0 ∧ trackVertex e i = .inl e.val.1) ∨
    (∃ j : Fin (Interior e), i.val = j.val+1 ∧ trackVertex e i = .inr ⟨e,j⟩) ∨
    (i.val = Interior e+1 ∧ trackVertex e i = .inl e.val.2) := by
  by_cases h0 : i.val = 0
  · have he : i = 0 := Fin.ext h0
    exact .inl ⟨h0,he ▸ track_start e⟩
  · by_cases hL : i.val = Interior e+1
    · have he : i = Fin.last (Interior e+1) := Fin.ext hL
      exact .inr (.inr ⟨hL,he ▸ track_end e⟩)
    · let j : Fin (Interior e) := ⟨i.val-1,by omega⟩
      have hj : i.val = j.val+1 := by dsimp [j]; omega
      have he : i = j.castSucc.succ := Fin.ext hj
      exact .inr (.inl ⟨j,hj,he ▸ track_inside e j⟩)

theorem track_axis (e : SkeletonEdge G) (i : Fin (Interior e+2)) :
    residualAxis (trackVertex e i) =
      Fin.ofNat 7 ((skeletonAxis e.val.1).val + 2*i.val) := by
  rcases track_vertex_cases e i with ⟨hi,h⟩ | ⟨j,hi,h⟩ | ⟨hi,h⟩
  · rw [hi,h]
    apply Fin.ext
    change (skeletonAxis e.val.1).val = ((skeletonAxis e.val.1).val+2*0)%7
    have ha := (skeletonAxis e.val.1).isLt
    omega
  · rw [hi,h]
    rfl
  · rw [hi,h]
    apply Fin.ext
    change (skeletonAxis e.val.2).val =
      ((skeletonAxis e.val.1).val+2*(Interior e+1))%7
    have ha := (skeletonAxis e.val.1).isLt
    have hb := (skeletonAxis e.val.2).isLt
    unfold Interior ordinaryLength
    omega

theorem residual_ordinary_gap {x y : ResidualToken G} (h : residualOrdinary G x y) :
    axGap 2 (residualAxis x) (residualAxis y) := by
  obtain ⟨e,i,rfl,rfl⟩ := ordinary_as_track.mp h
  rw [track_axis,track_axis]
  unfold axGap
  change (((skeletonAxis e.val.1).val+2*(i.val+1))%7 + 7 -
    ((skeletonAxis e.val.1).val+2*i.val)%7)%7 = 2
  omega

theorem residual_mark_gap {x y : ResidualToken G} (h : residualMark x y) :
    axGap 3 (residualAxis x) (residualAxis y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [residualAxis,skeletonAxis,axGap,leftPort,middleTerminal,rightPort]

#print axioms ordinary_as_track
#print axioms residual_ordinary_gap

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.LinearResidual
