import Publication.StructuralRounding.Source.Methods33SeparatedMarksStatement
import Publication.StructuralRounding.Source.Methods32Branches

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks

open MiddleBoundary Mixed LinearResidual

variable {N d : ℕ} {w : Fin N → Word d} {q : Word d}
variable {s t u a b z : Fin N} {D : Finset (Fin N)}

theorem repair_disjunctions (guard : literalGuard w q s t)
    (marks : ∀ x y, directedGap 3 w x y ↔ (x = u ∧ y = a) ∨ (x = b ∧ y = z)) :
    ExactRepair w q D ↔
    Blocked (directedGap 2 w) D s t ∧
      (Blocked (directedGap 2 w) D s u ∨ Blocked (directedGap 2 w) D a t) ∧
      (Blocked (directedGap 2 w) D s b ∨ Blocked (directedGap 2 w) D z t) := by
  classical
  obtain ⟨yes,no,force_s,force_t⟩ := terminal_forces guard
  rw [exact_repair_iff_keep]
  have from_walk {a b : Node N}
      (hw : Walk (Arc w) (fun x : Node N => x.1 ∉ D) a b)
      (ha : ForceTrue w q a) (hb : ForceFalse w q b) :
      ¬ ∃ f, repaired w q f ∧ keptOn (Finset.univ \ D) f :=
    conflict_impossible (hw.weaken (fun _ h => by simpa using h)) ha hb
  have one {a b : Fin N} (h₁ : OrdinaryReach w D s a) (he : directedGap 3 w a b)
      (h₂ : OrdinaryReach w D b t) :
      ¬ ∃ f, repaired w q f ∧ keptOn (Finset.univ \ D) f :=
    from_walk ((ordinary_threshold h₁ true).append
      (.step h₁.last (.crossed a b he) (ordinary_threshold h₂ false))) (yes true) (no false)
  constructor
  · intro hf
    refine ⟨fun hw => from_walk (ordinary_threshold hw true) (yes true) (no true) hf,?_,?_⟩
    · by_cases h : OrdinaryReach w D s u
      · exact .inr (fun ht => one h ((marks u a).mpr (.inl ⟨rfl,rfl⟩)) ht hf)
      · exact .inl h
    · by_cases h : OrdinaryReach w D s b
      · exact .inr (fun ht => one h ((marks b z).mpr (.inr ⟨rfl,rfl⟩)) ht hf)
      · exact .inl h
  · rintro ⟨hs,hm₁,hm₂⟩
    apply repair_from_no_conflict guard.2.1
    intro a b h ha hb
    have h₁ := force_s a ha
    have h₂ := force_t b hb
    rcases threshold_walk_cases (h.weaken (fun _ h => (Finset.mem_sdiff.mp h).2)) with
      ho | ⟨_,_,x,y,hl,he,hr⟩
    · exact hs (h₁ ▸ h₂ ▸ ho)
    · rw [h₁] at hl
      rw [h₂] at hr
      rcases (marks x y).mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hm₁.elim (fun h => h hl) (fun h => h hr)
      · exact hm₂.elim (fun h => h hl) (fun h => h hr)

theorem native_separated_exact : NativeSeparatedExact := by
  intro N d w q s t u a b z g D _ _
  exact repair_disjunctions g.2.1 g.2.2.1

#print axioms native_separated_exact

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks
