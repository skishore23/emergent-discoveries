import Publication.StructuralRounding.Source.Methods21MiddleBoundaryStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.MiddleBoundary

variable {V : Type} {r S T : V → V → Prop}

inductive Walk (r : V → V → Prop) (keep : V → Prop) : V → V → Prop
  | refl (x) : keep x → Walk r keep x x
  | step {x y z} : keep x → r x y → Walk r keep y z → Walk r keep x z

namespace Walk

variable {keep keep' : V → Prop} {x y z : V}

theorem first (h : Walk r keep x y) : keep x := by
  cases h <;> assumption

theorem last (h : Walk r keep x y) : keep y := by
  induction h <;> assumption

theorem weaken (h : Walk r keep x y) (hk : ∀ v, keep v → keep' v) : Walk r keep' x y := by
  induction h with
  | refl x hx => exact .refl _ (hk _ hx)
  | step hx hr _ ih => exact .step (hk _ hx) hr ih

theorem append (h : Walk r keep x y) (h' : Walk r keep y z) : Walk r keep x z := by
  induction h with
  | refl => exact h'
  | step hx hr _ ih => exact .step hx hr (ih h')

theorem snoc (h : Walk r keep x y) (hr : r y z) (hz : keep z) : Walk r keep x z :=
  h.append (.step h.last hr (.refl _ hz))

theorem reverse (h : Walk r keep x y) : Walk (fun u v => r v u) keep y x := by
  induction h with
  | refl x hx => exact .refl _ hx
  | step hx hr _ ih => exact ih.snoc hr hx

theorem propagate (h : Walk r keep x y) {P : V → Prop}
    (step : ∀ u v, keep u → keep v → r u v → P u → P v)
    (hx : P x) : P y := by
  induction h with
  | refl => exact hx
  | step ha hab hb ih => exact ih (step _ _ ha hb.first hab hx)

/-- Stop at the first hit. The prefix excludes the sought predicate before
    its last edge, and the remaining walk may revisit any retained state. -/
theorem first_hit (h : Walk r keep x y) (P : V → Prop) :
    Walk r (fun v => keep v ∧ ¬ P v) x y ∨
    ∃ t, P t ∧
      (x = t ∨ ∃ z, Walk r (fun v => keep v ∧ ¬ P v) x z ∧ r z t) ∧
      Walk r keep t y := by
  classical
  induction h with
  | refl x hx =>
    by_cases hp : P x
    · exact Or.inr ⟨x,hp,Or.inl rfl,.refl _ hx⟩
    · exact Or.inl (.refl _ ⟨hx,hp⟩)
  | @step x y z hx hr ht ih =>
    by_cases hp : P x
    · exact Or.inr ⟨x,hp,Or.inl rfl,.step hx hr ht⟩
    · rcases ih with hh | ⟨t,hpt,he | ⟨v,hv,hvt⟩,hrest⟩
      · exact Or.inl (.step ⟨hx,hp⟩ hr hh)
      · subst t
        exact Or.inr ⟨y,hpt,Or.inr ⟨x,.refl _ ⟨hx,hp⟩,hr⟩,hrest⟩
      · exact Or.inr ⟨t,hpt,Or.inr ⟨v,.step ⟨hx,hp⟩ hr hv,hvt⟩,hrest⟩

end Walk

#print axioms Walk.first_hit

end Emergent.StructuralMethods.VertexCoverTransfer.MiddleBoundary
