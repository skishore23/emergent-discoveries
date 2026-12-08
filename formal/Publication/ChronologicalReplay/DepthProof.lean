module

public import Publication.ChronologicalReplay.DepthExclusion
public import Publication.ChronologicalReplay.DepthLift

@[expose] public section

namespace ChronologicalReplay.Depth

private theorem faces : TwoStepObstruction := by
  intro op P Q R a ha qSquare rSquare hN hS hA pqId pqA qrId qrMove
  apply Order.transported_faces_flipping_contradiction P Q R a ha (applyMark op true)
    _ _ qSquare rSquare hN hS hA pqId pqA qrId qrMove
  · intro p
    cases op <;> rfl
  · intro p q different
    cases op <;> simpa [applyMark, Order.H, Order.A] using different

theorem sharp_depth_widths : statement := by
  intro n ops a ha hb
  constructor
  · intro good
    refine ⟨no_early_A_width_three ops a ha hb good, ?_⟩
    rintro k hk ⟨G,h⟩
    have lower := at_least_three ops a ha.ne' G.tail (anchors_of_realization ops a G h)
    omega
  · intro early
    refine ⟨every_schedule_width_four ops a ha hb, ?_⟩
    rintro k hk ⟨G,h⟩
    have anchored := anchors_of_realization ops a G h
    have lower := at_least_three ops a ha.ne' G.tail anchored
    have eq : k = 3 := by omega
    subst k
    exact early (no_early_of_anchored faces ops a ha G.tail anchored)

#print axioms sharp_depth_widths
end ChronologicalReplay.Depth
