import Publication.StructuralRounding.Source.Methods34Exact
import Publication.StructuralRounding.Source.Methods32Tracks
import Publication.StructuralRounding.Source.Methods27Host
import Mathlib.Data.List.OfFn

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks

open Mixed

open LinearResidual (consecutive_ofFn)

variable {n : ℕ} {G : FourArcs n}

abbrev Interior (e : BaseEdge G) := trackLength e.val.1 e.val.2 - 1

def trackVertex (e : BaseEdge G) : Fin (Interior e+2) → Token G :=
  Fin.cons (.inl e.val.1) (Fin.snoc (α := fun _ => Token G) (fun i : Fin (Interior e) => (Sum.inr ⟨e,i⟩ : Token G)) (.inl e.val.2))

theorem track_start (e : BaseEdge G) :
    trackVertex e 0 = .inl e.val.1 := rfl

theorem track_inside (e : BaseEdge G) (i : Fin (Interior e)) :
    trackVertex e i.castSucc.succ = .inr ⟨e,i⟩ := by
  change Fin.snoc (α := fun _ => Token G) (fun i : Fin (Interior e) => (Sum.inr ⟨e,i⟩ : Token G)) (.inl e.val.2) i.castSucc = _
  rw [Fin.snoc_castSucc]

theorem track_end (e : BaseEdge G) :
    trackVertex e (Fin.last (Interior e+1)) = .inl e.val.2 := by
  change Fin.snoc (α := fun _ => Token G) (fun i : Fin (Interior e) => (Sum.inr ⟨e,i⟩ : Token G)) (.inl e.val.2) (Fin.last _) = _
  rw [Fin.snoc_last]

theorem track_list (e : BaseEdge G) :
    List.ofFn (trackVertex e) =
    [.inl e.val.1] ++ List.ofFn (fun i : Fin (Interior e) => (Sum.inr ⟨e,i⟩ : Token G)) ++ [.inl e.val.2] := by
  rw [List.ofFn_succ]
  change Sum.inl e.val.1 :: List.ofFn (Fin.snoc (α := fun _ => Token G) (fun i : Fin (Interior e) =>
    Sum.inr ⟨e,i⟩) (.inl e.val.2)) = _
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]

theorem ordinary_as_track {x y : Token G} :
    nativeOrdinary G x y ↔
      ∃ (e : BaseEdge G) (i : Fin (Interior e+1)),
        x = trackVertex e i.castSucc ∧ y = trackVertex e i.succ := by
  unfold nativeOrdinary
  exact exists_congr (fun e => by rw [← track_list,consecutive_ofFn])

theorem track_step (e : BaseEdge G) (i : Fin (Interior e+1)) :
    nativeOrdinary G (trackVertex e i.castSucc) (trackVertex e i.succ) :=
  ordinary_as_track.mpr ⟨e,i,rfl,rfl⟩

theorem track_length_bounds (e : BaseEdge G) : 1 ≤ Interior e ∧ Interior e ≤ 7 := by
  unfold Interior trackLength
  omega

theorem track_vertex_cases (e : BaseEdge G) (i : Fin (Interior e+2)) :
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

theorem track_axis (e : BaseEdge G) (i : Fin (Interior e+2)) :
    tokenAxis (trackVertex e i) =
      Fin.ofNat 7 ((baseAxis e.val.1).val + 2*i.val) := by
  rcases track_vertex_cases e i with ⟨hi,h⟩ | ⟨j,hi,h⟩ | ⟨hi,h⟩
  · rw [hi,h]
    apply Fin.ext
    change (baseAxis e.val.1).val = ((baseAxis e.val.1).val+2*0)%7
    have ha := (baseAxis e.val.1).isLt
    omega
  · rw [hi,h]
    rfl
  · rw [hi,h]
    apply Fin.ext
    change (baseAxis e.val.2).val =
      ((baseAxis e.val.1).val+2*(Interior e+1))%7
    have ha := (baseAxis e.val.1).isLt
    have hb := (baseAxis e.val.2).isLt
    unfold Interior trackLength
    omega

theorem residual_ordinary_gap {x y : Token G} (h : nativeOrdinary G x y) :
    axGap 2 (tokenAxis x) (tokenAxis y) := by
  obtain ⟨e,i,rfl,rfl⟩ := ordinary_as_track.mp h
  rw [track_axis,track_axis]
  unfold axGap
  change (((baseAxis e.val.1).val+2*(i.val+1))%7 + 7 -
    ((baseAxis e.val.1).val+2*i.val)%7)%7 = 2
  omega

theorem residual_mark_gap {x y : Token G} (h : nativeMark x y) :
    axGap 3 (tokenAxis x) (tokenAxis y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [tokenAxis,baseAxis,axGap,leftPort,baseTerminal,rightPort]

#print axioms ordinary_as_track
#print axioms residual_ordinary_gap

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks
