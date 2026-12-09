import Publication.PhaseQuotient.Spec

namespace Emergent.RepresentationObstruction

universe u v

variable {Vertex : Type u} {Action : Type v}

theorem exact_path_labels (native : Vertex → Vertex → Prop)
    (extra : Action → Vertex → Vertex → Prop) (enabled : Action → Prop)
    (s t : Vertex) : ExactPathLabels native extra enabled s t := by
  constructor
  · intro valid
    induction valid with
    | nil =>
      exact ⟨[], .nil, fun _ member => nomatch member⟩
    | step prior edge ih =>
      obtain ⟨used, tracked, live⟩ := ih
      rcases edge with base | ⟨a, use, additional⟩
      · exact ⟨used, .nativeStep tracked base, live⟩
      · refine ⟨a :: used, .extraStep tracked additional, ?_⟩
        intro b presence
        rcases List.mem_cons.mp presence with rfl | previous
        · exact use
        · exact live b previous
  · rintro ⟨used, tracked, live⟩
    induction tracked with
    | nil => exact .nil
    | nativeStep _ edge ih =>
      exact .step (ih live) (Or.inl edge)
    | @extraStep _ _ used a _ edge ih =>
      exact .step (ih (fun b member => live b (List.mem_cons_of_mem a member)))
        (Or.inr ⟨a, live a List.mem_cons_self, edge⟩)

theorem exact_obstruction_language (native : (Action → Prop) → Vertex → Vertex → Prop)
    (extra : (Action → Prop) → Action → Vertex → Vertex → Prop)
    (enabled : Action → Prop) (s t : Vertex) :
    ExactObstructionLanguage native extra enabled s t := by
  classical
  constructor
  · intro safe retained used failure
    apply Classical.byContradiction
    intro noDisabled
    have allEnabled : ∀ a, a ∈ used → enabled a := by
      intro a member
      apply Classical.byContradiction
      intro disabled
      exact noDisabled ⟨a, member, disabled⟩
    have added := (exact_path_labels (native retained) (extra retained) enabled s t).mpr
      ⟨used, failure.1, allEnabled⟩
    exact failure.2 (safe retained added)
  · intro excludes retained augmented
    apply Classical.byContradiction
    intro notNative
    obtain ⟨used, tracked, allEnabled⟩ :=
      (exact_path_labels (native retained) (extra retained) enabled s t).mp augmented
    obtain ⟨a, member, disabled⟩ := excludes retained used ⟨tracked, notNative⟩
    exact disabled (allEnabled a member)

theorem result : statement := by
  intro Vertex Action native extra enabled s t
  exact exact_obstruction_language native extra enabled s t

#print axioms result
#print axioms exact_path_labels
#print axioms exact_obstruction_language

end Emergent.RepresentationObstruction
