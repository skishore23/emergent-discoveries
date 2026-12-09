import Publication.StructuralRounding.Source.Methods12OrderedCutStatement
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

namespace Emergent.StructuralMethods.VertexCoverTransfer.OrderedCut

variable {n : ℕ} {G : Arcs n}

theorem rejected_direct (a b : Fin 3) (h : b < a) (hG : G (.inl a) (.inl b)) :
    (∀ D, ¬ avoidsBackwards G D) ∧ (∀ x, ¬ fracOrderedCover G x) := by
  have bad : backwards G a b [] := ⟨h,by simpa using hG⟩
  constructor
  · intro D hD
    obtain ⟨u,hu,_⟩ := hD a b [] bad
    simp at hu
  · intro x hx
    have hh := hx.2 a b [] bad
    simp at hh
    exact (by decide : ¬ (1 : ℚ) ≤ 0) hh

theorem action_chain {g : Fin n → Option (Fin 3)} (hg : orderedAction G g)
    (p : List (Fin n)) (i j : Vertex n) (s t : Fin 3)
    (hi : labelAt g i = some s) (hj : labelAt g j = some t)
    (hp : ∀ u ∈ p, ∃ r, g u = some r)
    (hc : List.IsChain G (i :: (p.map Sum.inr ++ [j]))) : s ≤ t := by
  induction p generalizing i s with
  | nil =>
    exact hg i j (by simpa using hc) s t hi hj
  | cons u p ih =>
    obtain ⟨r,hr⟩ := hp u (by simp)
    have hh : G i (.inr u) ∧ List.IsChain G (.inr u :: (p.map Sum.inr ++ [j])) := by
      simpa only [List.map_cons,List.cons_append,List.isChain_cons_cons] using hc
    exact (hg i (.inr u) hh.1 s r hi hr).trans
      (ih (.inr u) r hr (fun v hv => hp v (List.mem_cons_of_mem _ hv)) hh.2)

theorem action_hits {g : Fin n → Option (Fin 3)} (hg : orderedAction G g) :
    avoidsBackwards G (discarded g) := by
  classical
  intro a b p hp
  by_contra! h
  have hall (u : Fin n) (hu : u ∈ p) : ∃ r, g u = some r := by
    cases he : g u with
    | some s => exact ⟨s,rfl⟩
    | none =>
      exact (h u (by simpa using hu) (by simp [discarded,he])).elim
  exact (not_le_of_gt hp.1) (action_chain hg p (.inl a) (.inl b) a b rfl rfl hall hp.2)

inductive Reach (G : Arcs n) (D : Finset (Fin n)) (a : Fin 3) : Fin n → Prop
  | start (u) : G (.inl a) (.inr u) → u ∉ D → Reach G D a u
  | step {u v} : Reach G D a u → G (.inr u) (.inr v) → v ∉ D → Reach G D a v

theorem reach_walk {D : Finset (Fin n)} {a : Fin 3} {u : Fin n}
    (h : Reach G D a u) :
    ∃ p : List (Fin n), (∀ v ∈ p ++ [u], v ∉ D) ∧
      List.IsChain G (.inl a :: (p.map Sum.inr ++ [.inr u])) := by
  induction h with
  | start u hA hD => exact ⟨[],by simpa using hD,by simpa using hA⟩
  | @step u v hR hA hD ih =>
    obtain ⟨p,hp,hC⟩ := ih
    refine ⟨p ++ [u],?_,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hh | hh
      · exact hp w hh
      · simpa using (List.mem_singleton.mp hh) ▸ hD
    · have hh := (List.isChain_append_cons_cons (l₁ := .inl a :: p.map Sum.inr)
          (l₂ := []) (b := .inr u) (c := .inr v) (R := G)).mpr
          ⟨hC,hA,List.IsChain.singleton _⟩
      simpa [List.map_append,List.append_assoc] using hh

theorem reach_upper {D : Finset (Fin n)} (hD : avoidsBackwards G D)
    {a b : Fin 3} {u : Fin n} (hR : Reach G D a u) (hA : G (.inr u) (.inl b)) :
    a ≤ b := by
  by_contra! h
  obtain ⟨p,hp,hC⟩ := reach_walk hR
  have hh := (List.isChain_append_cons_cons (l₁ := .inl a :: p.map Sum.inr)
      (l₂ := []) (b := .inr u) (c := .inl b) (R := G)).mpr
      ⟨hC,hA,List.IsChain.singleton _⟩
  have hb : backwards G a b (p ++ [u]) := ⟨h,by simpa [List.map_append,List.append_assoc] using hh⟩
  obtain ⟨v,hv,hv'⟩ := hD a b (p ++ [u]) hb
  exact hp v (by simpa [or_comm] using hv) hv'

noncomputable def reachedPhase (G : Arcs n) (D : Finset (Fin n)) (u : Fin n) : Fin 3 := by
  classical
  exact if Reach G D 2 u then 2 else if Reach G D 1 u then 1 else 0

theorem reach_le {D : Finset (Fin n)} {a : Fin 3} {u : Fin n}
    (h : Reach G D a u) : a ≤ reachedPhase G D u := by
  classical
  fin_cases a
  · exact Fin.zero_le _
  · unfold reachedPhase
    change Reach G D 1 u at h
    split
    · decide
    · exact le_rfl
  · unfold reachedPhase
    change Reach G D 2 u at h
    rw [ite_eq_left h]
    exact le_rfl

theorem reached_positive {D : Finset (Fin n)} {u : Fin n}
    (h : reachedPhase G D u ≠ 0) : Reach G D (reachedPhase G D u) u := by
  classical
  unfold reachedPhase at *
  split
  · assumption
  · split
    · assumption
    · exact (h (by simp_all)).elim

theorem action_characterization (hG : noDirectBackward G) (D : Finset (Fin n)) :
    avoidsBackwards G D ↔ ∃ g, orderedAction G g ∧ discarded g = D := by
  classical
  constructor
  · intro hD
    let g (u : Fin n) : Option (Fin 3) := if u ∈ D then none else some (reachedPhase G D u)
    have hg (u : Fin n) (s : Fin 3) (h : g u = some s) :
        u ∉ D ∧ s = reachedPhase G D u := by
      unfold g at h
      split at h
      · contradiction
      · exact ⟨by assumption,(Option.some.inj h).symm⟩
    refine ⟨g,?_,?_⟩
    · intro i j hij s t hs ht
      rcases i with a | u <;> rcases j with b | v
      · have hsa : s = a := (Option.some.inj hs).symm
        have htb : t = b := (Option.some.inj ht).symm
        rw [hsa,htb]
        exact le_of_not_gt (fun h => hG a b h hij)
      · rw [(Option.some.inj hs).symm,(hg v t ht).2]
        exact reach_le (Reach.start v hij (hg v t ht).1)
      · rw [(hg u s hs).2,(Option.some.inj ht).symm]
        by_cases h : reachedPhase G D u = 0
        · simp [h]
        · exact reach_upper hD (reached_positive h) hij
      · rw [(hg u s hs).2,(hg v t ht).2]
        by_cases h : reachedPhase G D u = 0
        · simp [h]
        · exact reach_le (Reach.step (reached_positive h) hij (hg v t ht).1)
    · ext u
      by_cases hu : u ∈ D <;> simp [discarded,g,hu]
  · rintro ⟨g,hg,rfl⟩
    exact action_hits hg

-- A crossed interval forces its original vertex, and hence its singleton row.
theorem crossed_guard (u : Fin n) (a b : Fin 3) (h : b < a)
    (hl : G (.inl a) (.inr u)) (hr : G (.inr u) (.inl b)) :
    backwards G a b [u] := by
  refine ⟨h,?_⟩
  simpa using And.intro hl hr

#print axioms rejected_direct
#print axioms action_characterization
#print axioms crossed_guard

end Emergent.StructuralMethods.VertexCoverTransfer.OrderedCut
