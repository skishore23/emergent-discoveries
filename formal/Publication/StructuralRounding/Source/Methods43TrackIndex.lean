import Publication.StructuralRounding.Source.Methods43Source
import Mathlib.Data.Fintype.BigOperators

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks
open scoped BigOperators

variable {l h r n : ℕ} (E : TripartiteIncidence l h r)
  (enc : ChainCore l (2*h+l) r ≃ Fin n)

abbrev LH := {e : Fin l × Fin h // E.lh e.1 e.2 = true}
abbrev HR := {e : Fin h × Fin r // E.hr e.1 e.2 = true}
abbrev LR := {e : Fin l × Fin r // E.lr e.1 e.2 = true}

abbrev CoverTrack := Unit ⊕
  Unit ⊕
  Fin l ⊕
  Fin (2*h+l) ⊕
  Fin (2*h+l) ⊕
  Fin r ⊕
  Fin l ⊕
  Fin h ⊕
  Fin h ⊕
  LH E ⊕
  HR E ⊕
  LR E

abbrev tb (i : Fin 4) : Base n := baseTerminal n i
abbrev cb (v : ChainCore l (2*h+l) r) : Base n := .inl (.inr (enc v))

@[simp] theorem cb_inj {v x : ChainCore l (2*h+l) r} : cb enc v = cb enc x ↔ v = x := by
  simp [cb]

@[simp] theorem core_arc {v x : ChainCore l (2*h+l) r} :
    baseOrdinary (sourceGraph (coverAttachments E) enc) (cb enc v) (cb enc x) ↔
      chainArc (coverAttachments E) (.inr v) (.inr x) := by
  simp [baseOrdinary,sourceGraph]

@[simp] theorem src_arc {i : Fin 4} {v : ChainCore l (2*h+l) r} :
    baseOrdinary (sourceGraph (coverAttachments E) enc) (tb i) (cb enc v) ↔
      chainArc (coverAttachments E) (.inl i) (.inr v) := by
  simp [baseOrdinary,sourceGraph,tb,baseTerminal]

@[simp] theorem snk_arc {i : Fin 4} {v : ChainCore l (2*h+l) r} :
    baseOrdinary (sourceGraph (coverAttachments E) enc) (cb enc v) (tb i) ↔
      chainArc (coverAttachments E) (.inr v) (.inl i) := by
  simp [baseOrdinary,sourceGraph,tb,baseTerminal]

def coverTrackEdge : CoverTrack E → BaseEdge (sourceGraph (coverAttachments E) enc)
  | .inl _ => ⟨⟨tb 0,leftPort n⟩,rfl⟩
  | .inr (.inl _) => ⟨⟨rightPort n,tb 3⟩,rfl⟩
  | .inr (.inr (.inl i)) => ⟨⟨tb 0,cb enc (left i)⟩,by exact (src_arc E enc).mpr (rfl)⟩
  | .inr (.inr (.inr (.inl i))) => ⟨⟨tb 1,cb enc (hinge i)⟩,by exact (src_arc E enc).mpr (rfl)⟩
  | .inr (.inr (.inr (.inr (.inl i)))) => ⟨⟨cb enc (hinge i),tb 2⟩,by exact (snk_arc E enc).mpr (rfl)⟩
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => ⟨⟨cb enc (right i),tb 3⟩,by exact (snk_arc E enc).mpr (rfl)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => ⟨⟨cb enc (left i),cb enc (pivot (outerPivot i))⟩,by exact (core_arc E enc).mpr (.inr rfl)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) => ⟨⟨cb enc (pivot (beforeHinge i)),cb enc (hinge (evenHinge i))⟩,by exact (core_arc E enc).mpr (⟨⟨i,rfl⟩,rfl⟩)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))) => ⟨⟨cb enc (hinge (evenHinge i)),cb enc (pivot (afterHinge i))⟩,by exact (core_arc E enc).mpr (⟨⟨i,rfl⟩,rfl⟩)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))) => ⟨⟨cb enc (left i.val.1),cb enc (pivot (beforeHinge i.val.2))⟩,by exact (core_arc E enc).mpr (.inl ⟨i.val.2,rfl,i.property⟩)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) => ⟨⟨cb enc (pivot (afterHinge i.val.1)),cb enc (right i.val.2)⟩,by exact (core_arc E enc).mpr (.inl ⟨i.val.1,rfl,i.property⟩)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i))))))))))) => ⟨⟨cb enc (pivot (outerPivot i.val.1)),cb enc (right i.val.2)⟩,by exact (core_arc E enc).mpr (.inr ⟨i.val.1,rfl,i.property⟩)⟩

theorem track_interior (i : CoverTrack E) :
    trackLength (coverTrackEdge E enc i).val.1 (coverTrackEdge E enc i).val.2 - 1 =
      match i with
      | .inl _ => 6
      | .inr (.inl _) => 2
      | .inr (.inr (.inl _)) => 6
      | .inr (.inr (.inr (.inl _))) => 1
      | .inr (.inr (.inr (.inr (.inl _)))) => 4
      | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 5
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 6
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => 6
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))) => 6
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => 6
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))))) => 6
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (_))))))))))) => 6 := by
  rcases i with i | i | i | i | i | i | i | i | i | i | i | i <;> norm_num [coverTrackEdge,trackLength,baseAxis,tb,cb,baseTerminal,SeparatedMarks.leftPort,SeparatedMarks.rightPort]

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
