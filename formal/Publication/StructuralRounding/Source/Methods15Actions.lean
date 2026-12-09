import Publication.StructuralRounding.Source.Methods15Tracks
import Mathlib.Tactic.FinCases

namespace Emergent.StructuralMethods.VertexCoverTransfer.Mixed

variable {n d₀ : ℕ} {old : Fin n → Word d₀} {q₀ : Word d₀}

theorem old_unary (u : Fin n) (s : Fin 3) :
    apart (shift (old u) s) q₀ ↔
      ¬ expose old q₀ (base old u) ∨ ¬ near (moved (old u 0) s) (q₀ 0) := by
  classical
  constructor
  · rintro ⟨k,hk⟩
    refine Fin.cases (fun h => Or.inr h) (fun k h => Or.inl ?_) k hk
    exact fun h' => h (h' k)
  · rintro (h | h)
    · obtain ⟨k,hk⟩ := not_forall.mp h
      exact ⟨k.succ,hk⟩
    · exact ⟨0,h⟩

theorem old_pair {u v : Fin n} (hne : u ≠ v) (s t : Fin 3) :
    apart (shift (old u) s) (shift (old v) t) ↔
      ¬ transNear old u v ∨ ¬ near (moved (old u 0) s) (moved (old v 0) t) := by
  classical
  constructor
  · rintro ⟨k,hk⟩
    refine Fin.cases (fun h => Or.inr h) (fun k h => Or.inl ?_) k hk
    exact fun h' => h (h'.2 k)
  · rintro (h | h)
    · obtain ⟨k,hk⟩ := not_forall.mp (fun ht => h ⟨hne,ht⟩)
      exact ⟨k.succ,hk⟩
    · exact ⟨0,h⟩

theorem transNear_sym {u v : Fin n} : transNear old u v ↔ transNear old v u := by
  constructor <;> intro h
  · exact ⟨h.1.symm,fun k => (near_swap _ _).mp (h.2 k)⟩
  · exact ⟨h.1.symm,fun k => (near_swap _ _).mp (h.2 k)⟩

theorem old_four (hpack : ∀ i j, i ≠ j → apart (old i) (old j))
    {u v : Fin n} (h : transNear old u v) :
    directedGap 2 old u v ∨ directedGap 2 old v u ∨
      directedGap 3 old u v ∨ directedGap 3 old v u := by
  obtain ⟨k,hk⟩ := hpack u v h.1
  have hx : ¬ near (old u 0) (old v 0) :=
    Fin.cases id (fun i hi => (hi (h.2 i)).elim) k hk
  have hr := transNear_sym.mp h
  rcases all_gaps _ _ hx with hn | hn | hn | hn
  · exact Or.inl ⟨h,hn⟩
  · exact Or.inr (Or.inl ⟨hr,hn⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,hn⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hr,hn⟩))

def legal (old : Fin n → Word d₀) (q₀ : Word d₀) (a : Token old) (s : Fin 3) : Prop :=
  ¬ expose old q₀ a ∨ ¬ near (moved (axis old a) s) (q₀ 0)

def TrackAction (old : Fin n → Word d₀) (q₀ : Word d₀) (f : Token old → Option (Fin 3)) : Prop :=
  (∀ a s, f a = some s → legal old q₀ a s) ∧
  (∀ a b, TrackArrow old a b → ∀ s t, f a = some s → f b = some t → s ≤ t) ∧
  (∀ a b, PortArrow old a b → ∀ s t, f a = some s → f b = some t → ¬ (s = 2 ∧ t = 0))

def plan (g : Fin n → Option (Fin 3)) : Token old → Option (Fin 3)
  | .inl u => g u
  | .inr (p,false,_) => some ((g p.val.1).getD 0)
  | .inr (p,true,_) => some ((g p.val.2).getD 2)

theorem plan_action {g : Fin n → Option (Fin 3)} (hg : repaired old q₀ g) :
    TrackAction old q₀ (plan (old := old) g) := by
  refine ⟨?_,?_,?_⟩
  · intro a s hs
    rcases a with u | x
    · exact (old_unary u s).mp (hg.1 u s hs)
    · exact Or.inl (fun h => h)
  · intro a b h s t hs ht
    cases h with
    | baseEdge u v h =>
      exact (gap_order _ _ s t h.2).mp (((old_pair h.1.1 s t).mp
        (hg.2 u v h.1.1 s t hs ht)).resolve_left (fun hn => hn h.1))
    | first p =>
      change g p.val.1 = some s at hs
      have hh := Option.some.inj ht
      change (g p.val.1).getD 0 = t at hh
      simpa [hs] using le_of_eq hh
    | leftStep p k => exact le_of_eq ((Option.some.inj hs).symm.trans (Option.some.inj ht))
    | rightStep p k => exact le_of_eq ((Option.some.inj hs).symm.trans (Option.some.inj ht))
    | last p =>
      change g p.val.2 = some t at ht
      have hh := Option.some.inj hs
      change (g p.val.2).getD 2 = s at hh
      simpa [ht] using le_of_eq hh.symm
  · intro a b h s t hs ht
    obtain ⟨p,rfl,rfl⟩ := h
    intro ⟨h2,h0⟩
    subst s
    subst t
    have hu := Option.some.inj hs
    have hv := Option.some.inj ht
    change (g p.val.1).getD 0 = 2 at hu
    change (g p.val.2).getD 2 = 0 at hv
    have hgu : g p.val.1 = some 2 := by cases he : g p.val.1 <;> simp_all
    have hgv : g p.val.2 = some 0 := by cases he : g p.val.2 <;> simp_all
    have hp := ((old_pair p.property.1.1 2 0).mp
      (hg.2 _ _ p.property.1.1 2 0 hgu hgv)).resolve_left (fun hn => hn p.property.1)
    exact (gap_three_table _ _ _ _ p.property.2).mp hp ⟨rfl,rfl⟩

noncomputable def projected (f : Token old → Option (Fin 3)) (keep : Fin n → Prop)
    (u : Fin n) : Option (Fin 3) := by
  classical
  exact if keep u then f (base old u) else none

theorem project_action (hpack : ∀ i j, i ≠ j → apart (old i) (old j))
    (f : Token old → Option (Fin 3)) (hf : TrackAction old q₀ f)
    (keep : Fin n → Prop)
    (hk : ∀ a, keep (tokenOwner old a) → ∃ s, f a = some s) :
    repaired old q₀ (projected f keep) := by
  classical
  let phase (a : Token old) := (f a).getD 0
  have hp (a : Token old) (ha : keep (tokenOwner old a)) : f a = some (phase a) := by
    obtain ⟨s,hs⟩ := hk a ha
    simp [phase,hs]
  have step {a b : Token old} (h : TrackArrow old a b)
      (ha : keep (tokenOwner old a)) (hb : keep (tokenOwner old b)) :
      phase a ≤ phase b := hf.2.1 a b h _ _ (hp a ha) (hp b hb)
  have projected_eq (u : Fin n) (s : Fin 3) (h : projected f keep u = some s) :
      keep u ∧ f (base old u) = some s := by
    unfold projected at h
    split at h
    · exact ⟨by assumption,h⟩
    · contradiction
  have left_mono (p : GapThreeArc old) (hu : keep p.val.1) (k : Fin 7) :
      phase (base old p.val.1) ≤ phase (left old p k) := by
    induction k using Fin.induction with
    | zero => exact step (TrackArrow.first p) hu hu
    | succ k ih => exact ih.trans (step (TrackArrow.leftStep p k) hu hu)
  have right_mono (p : GapThreeArc old) (hv : keep p.val.2) (k : Fin 7) :
      phase (right old p k) ≤ phase (base old p.val.2) := by
    induction k using Fin.reverseInduction with
    | last => exact step (TrackArrow.last p) hv hv
    | cast k ih => exact (step (TrackArrow.rightStep p k) hv hv).trans ih
  have cross {u v : Fin n} (h : directedGap 3 old u v)
      (hu : keep u) (hv : keep v) {s t : Fin 3}
      (hs : f (base old u) = some s) (ht : f (base old v) = some t) :
      ¬ near (moved (old u 0) s) (moved (old v 0) t) := by
    apply (gap_three_table _ _ _ _ h.2).mpr
    intro hbad
    let p : GapThreeArc old := ⟨(u,v),h⟩
    have hl := left_mono p hu 6
    have hr := right_mono p hv 0
    have h2 : (2 : Fin 3) ≤ phase (left old p 6) := by
      have he : phase (base old u) = s := by simp [phase,hs]
      change phase (base old u) ≤ _ at hl
      rwa [he,hbad.1] at hl
    have h0 : phase (right old p 0) ≤ (0 : Fin 3) := by
      have he : phase (base old v) = t := by simp [phase,ht]
      change _ ≤ phase (base old v) at hr
      rwa [he,hbad.2] at hr
    exact hf.2.2 _ _ ⟨p,rfl,rfl⟩ _ _ (hp _ hu) (hp _ hv)
      ⟨le_antisymm (Fin.le_last _) h2,le_antisymm h0 (Fin.zero_le _)⟩
  constructor
  · intro u s hs
    exact (old_unary u s).mpr (hf.1 _ _ (projected_eq u s hs).2)
  · intro u v hne s t hs ht
    obtain ⟨hu,hs⟩ := projected_eq u s hs
    obtain ⟨hv,ht⟩ := projected_eq v t ht
    apply (old_pair hne s t).mpr
    by_cases h : transNear old u v
    · rcases old_four hpack h with h | h | h | h
      · exact Or.inr ((gap_order _ _ s t h.2).mpr (hf.2.1 _ _ (TrackArrow.baseEdge u v h) _ _ hs ht))
      · exact Or.inr ((near_swap _ _).not.mpr
          ((gap_order _ _ t s h.2).mpr (hf.2.1 _ _ (TrackArrow.baseEdge v u h) _ _ ht hs)))
      · exact Or.inr (cross h hu hv hs ht)
      · exact Or.inr ((near_swap _ _).not.mpr (cross h hv hu ht hs))
    · exact Or.inl h

#print axioms plan_action
#print axioms project_action

end Emergent.StructuralMethods.VertexCoverTransfer.Mixed
