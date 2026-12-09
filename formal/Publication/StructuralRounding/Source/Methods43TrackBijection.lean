import Publication.StructuralRounding.Source.Methods43TrackIndex

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks
open scoped BigOperators

variable {l h r n : ℕ} (E : TripartiteIncidence l h r)
  (enc : ChainCore l (2*h+l) r ≃ Fin n)

theorem coverTrack_surjective : Function.Surjective (coverTrackEdge E enc) := by
  rintro ⟨⟨x,y⟩,g⟩
  rcases x with (a | x) | b <;> rcases y with (c | y) | d
  · simp [baseOrdinary,sourceGraph,chainArc] at g
  · obtain ⟨v,rfl⟩ := enc.surjective y
    have ha := (src_arc E enc (i := a) (v := v)).mp g
    rcases v with i | i | i | i <;> simp [chainArc] at ha
    · subst a
      exact ⟨.inr (.inr (.inl i)),rfl⟩
    · subst a
      exact ⟨.inr (.inr (.inr (.inl i))),rfl⟩
  · cases d <;> simp [baseOrdinary] at g
    subst a
    exact ⟨.inl (),rfl⟩
  · obtain ⟨v,rfl⟩ := enc.surjective x
    have ha := (snk_arc E enc (i := c) (v := v)).mp g
    rcases v with i | i | i | i <;> simp [chainArc] at ha
    · subst c
      exact ⟨.inr (.inr (.inr (.inr (.inl i)))),rfl⟩
    · subst c
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inl i))))),rfl⟩
  · obtain ⟨v,rfl⟩ := enc.surjective x
    obtain ⟨u,rfl⟩ := enc.surjective y
    have ha := (core_arc E enc (v := v) (x := u)).mp g
    rcases v with i | i | i | i <;> rcases u with j | j | j | j <;>
      simp [chainArc,coverAttachments] at ha
    · rcases ha with ⟨a,he,hE⟩ | he
      · have eq : j = beforeHinge a := Fin.ext he
        subst j
        exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨⟨i,a⟩,hE⟩ : LH E)))))))))),rfl⟩
      · have eq : j = outerPivot i := Fin.ext he
        subst j
        exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))),rfl⟩
    · obtain ⟨⟨a,ha⟩,he⟩ := ha
      have hj : j = evenHinge a := Fin.ext ha
      have hi : i = beforeHinge a := Fin.ext (he.trans ha)
      subst i
      subst j
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))),rfl⟩
    · rcases ha with ⟨a,he,hE⟩ | ⟨a,he,hE⟩
      · have eq : i = afterHinge a := Fin.ext he
        subst i
        exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨⟨a,j⟩,hE⟩ : HR E))))))))))),rfl⟩
      · have eq : i = outerPivot a := Fin.ext he
        subst i
        exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((⟨⟨a,j⟩,hE⟩ : LR E)))))))))))),rfl⟩
    · obtain ⟨⟨a,ha⟩,he⟩ := ha
      have hi : i = evenHinge a := Fin.ext ha
      have hj : j = afterHinge a := Fin.ext (by change j.val = 2*a.val+1; omega)
      subst i
      subst j
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))),rfl⟩
  · cases d <;> simp [baseOrdinary] at g
  · cases b <;> simp [baseOrdinary] at g
    subst c
    exact ⟨.inr (.inl ()),rfl⟩
  · cases b <;> simp [baseOrdinary] at g
  · cases b <;> cases d <;> simp [baseOrdinary] at g

@[simp] theorem before_val (i : Fin h) : (beforeHinge (l := l) i).val = 2*i.val := rfl
@[simp] theorem after_val (i : Fin h) : (afterHinge (l := l) i).val = 2*i.val+1 := rfl
@[simp] theorem even_val (i : Fin h) : (evenHinge (l := l) i).val = 2*i.val := rfl
@[simp] theorem outer_val (i : Fin l) : (outerPivot (h := h) i).val = 2*h+i.val := rfl

set_option maxHeartbeats 1200000 in
theorem coverTrack_injective : Function.Injective (coverTrackEdge E enc) := by
  intro x y he
  have hxy := congrArg Subtype.val he
  clear he
  rcases x with x | x | x | x | x | x | x | x | x | x | x | x <;>
    rcases y with y | y | y | y | y | y | y | y | y | y | y | y <;>
    simp [coverTrackEdge,tb,cb,baseTerminal,SeparatedMarks.leftPort,SeparatedMarks.rightPort,
      left,pivot,hinge,right] at hxy ⊢
  all_goals first
    | exact hxy
    | rcases hxy with ⟨ha,hb⟩
      first
      | exact ha
      | apply Subtype.ext
        apply Prod.ext
        · first | exact ha | apply Fin.ext; have hh := congrArg Fin.val ha; simp at hh; omega
        · first | exact hb | apply Fin.ext; have hh := congrArg Fin.val hb; simp at hh; omega
      | have hh := congrArg Fin.val hb
        simp at hh
        omega
      | have hh := congrArg Fin.val ha
        simp at hh
        omega

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
