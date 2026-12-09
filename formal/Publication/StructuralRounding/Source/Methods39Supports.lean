import Publication.StructuralRounding.Source.Methods38ThirdsChainStatement
import Publication.StructuralRounding.Source.Methods36Source
import Publication.StructuralRounding.Source.Methods27RouteTools
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks FractionalResidual MiddleBoundary

variable {l k r n : ℕ} {A : Attachments l k r} {enc : ChainCore l k r ≃ Fin n}

abbrev left (i : Fin l) : ChainCore l k r := .inl i
abbrev pivot (i : Fin (k+1)) : ChainCore l k r := .inr (.inl i)
abbrev hinge (i : Fin k) : ChainCore l k r := .inr (.inr (.inl i))
abbrev right (i : Fin r) : ChainCore l k r := .inr (.inr (.inr i))

inductive Triple (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n) :
    Finset (Fin n) → Prop
  | lr (x p y) : A.enter x p → A.exitTo p y →
      Triple A enc {enc (left x),enc (pivot p),enc (right y)}
  | lh (x p h) : A.enter x p → A.intoHinge p h →
      Triple A enc {enc (left x),enc (pivot p),enc (hinge h)}
  | hr (h p y) : A.outOfHinge h p → A.exitTo p y →
      Triple A enc {enc (hinge h),enc (pivot p),enc (right y)}

theorem triple_forbidden {S : Finset (Fin n)} (h : Triple A enc S) :
    ForbiddenSupport (sourceGraph A enc) S := by
  cases h with
  | lr x p y hx hy =>
    refine ⟨0,3,[.inr (enc (left x)),.inr (enc (pivot p)),.inr (enc (right y))],
      .inr (.inl ⟨rfl,rfl⟩),?_,by classical ext z; simp [support_mem]⟩
    simpa [sourceGraph,chainArc] using And.intro hx hy
  | lh x p h hx hh =>
    refine ⟨0,2,[.inr (enc (left x)),.inr (enc (pivot p)),.inr (enc (hinge h))],
      .inl ⟨rfl,rfl⟩,?_,by classical ext z; simp [support_mem]⟩
    simpa [sourceGraph,chainArc] using And.intro hx hh
  | hr h p y hh hy =>
    refine ⟨1,3,[.inr (enc (hinge h)),.inr (enc (pivot p)),.inr (enc (right y))],
      .inr (.inr ⟨rfl,rfl⟩),?_,by classical ext z; simp [support_mem]⟩
    simpa [sourceGraph,chainArc] using And.intro hh hy

abbrev ChainVertex (l k r : ℕ) := Fin 4 ⊕ ChainCore l k r

def decodedKeep (enc : ChainCore l k r ≃ Fin n) (D : Finset (Fin n)) :
    ChainVertex l k r → Prop
  | .inl _ => True
  | .inr i => enc i ∉ D

theorem decode_walk {x y : FourVertex n} {D : Finset (Fin n)}
    (h : Walk (sourceGraph A enc) (kept D) x y) :
    Walk (chainArc A) (decodedKeep enc D) (x.map id enc.symm) (y.map id enc.symm) := by
  apply walk_map_stutter h (fun x => x.map id enc.symm)
  · intro x hx
    rcases x with i | i
    · trivial
    · simpa [decodedKeep,kept] using hx
  · exact fun _ _ _ _ h => .inr h

theorem triples_cut (D : Finset (Fin n))
    (hit : ∀ S, Triple A enc S → ∃ x ∈ S, x ∈ D) :
    ThreeRequests (sourceGraph A enc) D := by
  let ps : ChainVertex l k r → Prop
    | .inl i => i = 0
    | .inr (.inl _) => True
    | .inr (.inr (.inl p)) => ∃ x, A.enter x p ∧ enc (left x) ∉ D
    | _ => False
  let pa : ChainVertex l k r → Prop
    | .inl i => i = 1 ∨ i = 2
    | .inr (.inr (.inr (.inl _))) => True
    | .inr (.inr (.inl p)) => ∃ h, A.outOfHinge h p ∧ enc (hinge h) ∉ D
    | _ => False
  have noLR (x : Fin l) (p : Fin (k+1)) (y : Fin r)
      (hx : A.enter x p) (hy : A.exitTo p y)
      (nx : enc (left x) ∉ D) (np : enc (pivot p) ∉ D) (ny : enc (right y) ∉ D) : False := by
    obtain ⟨i,hi,hd⟩ := hit _ (.lr x p y hx hy)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> first | exact nx hd | exact np hd | exact ny hd
  have noLH (x : Fin l) (p : Fin (k+1)) (h : Fin k)
      (hx : A.enter x p) (hh : A.intoHinge p h)
      (nx : enc (left x) ∉ D) (np : enc (pivot p) ∉ D) (nh : enc (hinge h) ∉ D) : False := by
    obtain ⟨i,hi,hd⟩ := hit _ (.lh x p h hx hh)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> first | exact nx hd | exact np hd | exact nh hd
  have noHR (h : Fin k) (p : Fin (k+1)) (y : Fin r)
      (hh : A.outOfHinge h p) (hy : A.exitTo p y)
      (nh : enc (hinge h) ∉ D) (np : enc (pivot p) ∉ D) (ny : enc (right y) ∉ D) : False := by
    obtain ⟨i,hi,hd⟩ := hit _ (.hr h p y hh hy)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> first | exact nh hd | exact np hd | exact ny hd
  have passS (x y : ChainVertex l k r) (hx : decodedKeep enc D x)
      (hy : decodedKeep enc D y) (e : chainArc A x y) (px : ps x) : ps y := by
    rcases x with i | (i | i | i | i) <;> rcases y with j | (j | j | j | j) <;>
      simp only [chainArc,ps,decodedKeep] at *
    all_goals first
      | exact ⟨i,e,hx⟩
      | exact px.elim (fun u h => noLH u i j h.1 e h.2 hx hy)
      | exact px.elim (fun u h => noLR u i j h.1 e h.2 hx hy)
      | (rw [px] at e; contradiction)
  have passA (x y : ChainVertex l k r) (hx : decodedKeep enc D x)
      (hy : decodedKeep enc D y) (e : chainArc A x y) (px : pa x) : pa y := by
    rcases x with i | (i | i | i | i) <;> rcases y with j | (j | j | j | j) <;>
      simp only [chainArc,pa,decodedKeep] at *
    all_goals first
      | exact .inr e
      | exact ⟨i,e,hx⟩
      | exact px.elim (fun u h => noHR u i j h.1 e h.2 hx hy)
      | (rw [e] at px; rcases px with hh | hh <;> contradiction)
  refine ⟨?_,?_,?_⟩
  · intro h
    exact (by decide : (2 : Fin 4) ≠ 0) ((decode_walk h).propagate (P := ps) passS rfl)
  · intro h
    exact (by decide : (3 : Fin 4) ≠ 0) ((decode_walk h).propagate (P := ps) passS rfl)
  · intro h
    have hp := (decode_walk h).propagate (P := pa) passA (.inl rfl)
    exact hp.elim (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)

theorem forbidden_contains_triple {S : Finset (Fin n)} (h : ForbiddenSupport (sourceGraph A enc) S) :
    ∃ T, Triple A enc T ∧ T ⊆ S := by
  classical
  by_contra hn
  have hr : ThreeRequests (sourceGraph A enc) (Finset.univ \ S) := by
    apply triples_cut
    intro T hT
    by_contra hm
    apply hn
    refine ⟨T,hT,fun i hi => ?_⟩
    by_contra hi'
    exact hm ⟨i,hi,by simp [hi']⟩
  obtain ⟨i,hi,hd⟩ := requests_hit_support.mp hr S h
  exact (Finset.mem_sdiff.mp hd).2 hi

theorem triple_lp_iff (mass : Fin n → Fin 4) :
    OrdinaryPathLP (sourceGraph A enc) (thirdMass mass) ↔
      ∀ S, Triple A enc S → 1 ≤ ∑ i ∈ S, thirdMass mass i := by
  have hpos (i) : 0 ≤ thirdMass mass i := div_nonneg (Nat.cast_nonneg _) (by decide)
  constructor
  · exact fun h S hs => h.2 S (triple_forbidden hs)
  · intro h
    refine ⟨hpos,fun S hs => ?_⟩
    obtain ⟨T,hT,hsub⟩ := forbidden_contains_triple hs
    exact (h T hT).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hpos i))

theorem triple_mass_sum (mass : Fin n → Fin 4) {i j e : Fin n}
    (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (h : 1 ≤ ∑ x ∈ ({i,j,e} : Finset (Fin n)), thirdMass mass x) :
    3 ≤ (mass i).val + (mass j).val + (mass e).val := by
  simp [Finset.sum_insert,Finset.mem_insert,hij,hie,hje,thirdMass] at h
  have hh : (3 : ℚ) ≤ (mass i).val + (mass j).val + (mass e).val := by linarith
  exact_mod_cast hh

#print axioms triple_lp_iff

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
