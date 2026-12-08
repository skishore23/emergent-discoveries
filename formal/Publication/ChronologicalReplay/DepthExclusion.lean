module

public import Publication.ChronologicalReplay.DepthBridge

@[expose] public section

namespace ChronologicalReplay.Depth

/-- The boundary between the native chart proof and the two-step face
obstruction. The final inverse chart can use either actual operation. -/
def TwoStepObstruction : Prop :=
  ∀ (op : Map) (P Q R : Fin 3 → Point) (a : ℝ), 0 < a →
    (∀ i, inSquare (Q i)) → (∀ i, inSquare (R i)) →
    Order.InHull P north → Order.InHull P south → Order.InHull P (a,0) →
    (∀ i, Order.InHull Q (P i)) → (∀ i, Order.InHull Q (Order.A (P i))) →
    (∀ i, Order.InHull R (Q i)) → (∀ i, Order.InHull R (applyMark op true (Q i))) → False

theorem no_early_of_anchored (geom : TwoStepObstruction) {n : ℕ} (ops : Schedule n)
    (a : ℝ) (ha : 0 < a) (tail : Tail 3 n) (h : Anchored ops a tail) : NoEarlyA ops := by
  induction ops with
  | nil => trivial
  | @cons n op later ih =>
    cases tail with
    | step K rest =>
      have sub := anchors_after_identity op later a K rest h
      change (0 < n → op = .H) ∧ NoEarlyA later
      refine ⟨?_, ih rest sub⟩
      intro hn
      cases op with
      | H => rfl
      | A =>
        cases later with
        | nil => omega
        | cons following after =>
          cases rest with
          | step L last =>
            have sub₂ := anchors_after_identity following after a L last sub
            obtain ⟨P, rp, _, iP⟩ := chart_at_cut (.cons .A (.cons following after)) a ha.ne'
              (.step K (.step L last)) h
            obtain ⟨Q, rq, qSquare, _⟩ := chart_at_cut (.cons following after) a ha.ne' (.step L last) sub
            obtain ⟨R, rr, rSquare, _⟩ := chart_at_cut after a ha.ne' last sub₂
            exfalso
            exact geom following P Q R a ha qSquare rSquare
              (by simpa only [Order.initial0] using iP 0)
              (by simpa only [Order.initial1] using iP 1)
              (by simpa only [Order.initial2] using iP 2)
              (fun s => by simpa [applyMark] using linked_next .A (.cons following after) K (.step L last) P Q rp rq s false)
              (fun s => by simpa [applyMark] using linked_next .A (.cons following after) K (.step L last) P Q rp rq s true)
              (fun t => by simpa [applyMark] using linked_next following after L last Q R rq rr t false)
              (fun t => linked_next following after L last Q R rq rr t true)

end ChronologicalReplay.Depth
