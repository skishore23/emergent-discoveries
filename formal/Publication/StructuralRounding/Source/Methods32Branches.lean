import Publication.StructuralRounding.Source.Methods31LinearResidualStatement
import Publication.StructuralRounding.Source.Methods25Reduction
import Mathlib.Tactic.Tauto

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.LinearResidual

open MiddleBoundary Mixed
open AdaptiveOwners (restrictAction repair_restrict keep_restrict)

variable {N d : ℕ} {w : Fin N → Word d} {q : Word d}
variable {s t u v z : Fin N} {D : Finset (Fin N)}

abbrev OrdinaryReach (w : Fin N → Word d) (D : Finset (Fin N)) (x y : Fin N) :=
  RetainedReach (directedGap 2 w) (fun a => a ∉ D) x y

theorem exact_repair_iff_keep :
    ExactRepair w q D ↔ ∃ f, repaired w q f ∧ keptOn (Finset.univ \ D) f := by
  classical
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f,hf,?_⟩
    intro x hx
    cases hh : f x with
    | none => exact ((Finset.mem_sdiff.mp hx).2 ((he x).mp hh)).elim
    | some p => exact ⟨p,rfl⟩
  · rintro ⟨f,hf,hk⟩
    refine ⟨restrictAction (Finset.univ \ D) f,repair_restrict hf,?_⟩
    intro x
    by_cases h : x ∈ D
    · simp [restrictAction,h]
    · have hx : x ∈ Finset.univ \ D := by simp [h]
      obtain ⟨p,hp⟩ := hk x hx
      simp [restrictAction,h,hp]

theorem threshold_stays_lower {x y : Node N}
    (h : Walk (Arc w) (fun x : Node N => x.1 ∉ D) x y)
    (hx : x.2 = false) : y.2 = false := by
  induction h with
  | refl => exact hx
  | step _ h _ ih =>
    cases h with
    | down => exact ih rfl
    | ordered => exact ih hx
    | crossed => cases hx

theorem threshold_walk_cases {x y : Node N}
    (h : Walk (Arc w) (fun x : Node N => x.1 ∉ D) x y) :
    OrdinaryReach w D x.1 y.1 ∨
    (x.2 = true ∧ y.2 = false ∧
      ∃ a b, OrdinaryReach w D x.1 a ∧ directedGap 3 w a b ∧ OrdinaryReach w D b y.1) := by
  induction h with
  | refl x hx => exact .inl (.refl _ hx)
  | @step x y z hx he hr ih =>
    cases he with
    | down i =>
      rcases ih with h | ⟨hf,_,_⟩
      · exact .inl h
      · cases hf
    | ordered i j b ho =>
      rcases ih with h | ⟨hb,hz,a,c,ha,hac,hc⟩
      · exact .inl (.step hx ho h)
      · exact .inr ⟨hb,hz,a,c,.step hx ho ha,hac,hc⟩
    | crossed i j hc =>
      rcases ih with h | ⟨hf,_,_⟩
      · exact .inr ⟨rfl,threshold_stays_lower hr rfl,i,j,.refl _ hx,hc,h⟩
      · cases hf

theorem ordinary_threshold {x y : Fin N} (h : OrdinaryReach w D x y) (b : Bool) :
    Walk (Arc w) (fun x : Node N => x.1 ∉ D) (x,b) (y,b) := by
  induction h with
  | refl x hx => exact .refl _ hx
  | @step x y z hx hxy hw ih => exact .step hx (.ordered x y b hxy) ih

theorem terminal_forces (guard : literalGuard w q s t) :
    (∀ b, ForceTrue w q (s,b)) ∧ (∀ b, ForceFalse w q (t,b)) ∧
    (∀ x, ForceTrue w q x → x.1 = s) ∧ (∀ x, ForceFalse w q x → x.1 = t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b p hp
    have hh := (guard.2.2.2.1 p).mp hp
    subst p
    exact bit_top _
  · intro b p hp
    have hh := (guard.2.2.2.2.1 p).mp hp
    subst p
    exact bit_bottom _
  · intro x h
    by_contra hs
    have hlegal : apart (shift (w x.1) 0) q := by
      by_cases ht : x.1 = t
      · rw [ht]
        exact (guard.2.2.2.2.1 0).mpr rfl
      · exact guard.2.2.2.2.2 _ hs ht _
    exact bit_bottom _ (h _ hlegal)
  · intro x h
    by_contra ht
    have hlegal : apart (shift (w x.1) 2) q := by
      by_cases hs : x.1 = s
      · rw [hs]
        exact (guard.2.2.2.1 2).mpr rfl
      · exact guard.2.2.2.2.2 _ hs ht _
    exact h _ hlegal (bit_top _)

theorem repair_disjunctions (guard : literalGuard w q s t)
    (marks : ∀ x y, directedGap 3 w x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = z)) :
    ExactRepair w q D ↔
    Blocked (directedGap 2 w) D s t ∧
      (Blocked (directedGap 2 w) D s u ∨ Blocked (directedGap 2 w) D v t) ∧
      (Blocked (directedGap 2 w) D s v ∨ Blocked (directedGap 2 w) D z t) := by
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
      · exact .inr (fun ht => one h ((marks u v).mpr (.inl ⟨rfl,rfl⟩)) ht hf)
      · exact .inl h
    · by_cases h : OrdinaryReach w D s v
      · exact .inr (fun ht => one h ((marks v z).mpr (.inr ⟨rfl,rfl⟩)) ht hf)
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

theorem no_back_across_marks
    (marks : ∀ x y, directedGap 3 w x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = z))
    (rank : Fin N → ℕ) (inc : ∀ x y, projected w x y → rank x < rank y) :
    Blocked (directedGap 2 w) D z u := by
  intro h
  have huv := inc u v (.inr ((marks u v).mpr (.inl ⟨rfl,rfl⟩)))
  have hvz := inc v z (.inr ((marks v z).mpr (.inr ⟨rfl,rfl⟩)))
  have hzu := h.propagate (P := fun x => rank z ≤ rank x)
    (fun x y _ _ he hx => hx.trans (inc x y (.inl he)).le) le_rfl
  omega

theorem native_four_branch_exact : NativeFourBranchExact := by
  classical
  intro N d w q s t u v z g D hs ht
  obtain ⟨_,guard,marks,rank,inc⟩ := g
  rw [repair_disjunctions guard marks]
  have hb := no_back_across_marks (D := D) marks rank inc
  by_cases hv : v ∈ D
  · have hsv : Blocked (directedGap 2 w) D s v := fun h => h.last hv
    have hvt : Blocked (directedGap 2 w) D v t := fun h => h.first hv
    simp only [FourBranches,LinearCutOn,SetCut,Finset.mem_insert,Finset.mem_singleton,
      or_imp,forall_and,forall_eq,hs,ht,hv,hb,hsv,hvt]
    tauto
  · simp only [FourBranches,LinearCutOn,SetCut,Finset.mem_insert,Finset.mem_singleton,
      or_imp,forall_and,forall_eq,hs,ht,hv,hb]
    tauto

theorem native_four_branch_budget : NativeFourBranchBudget := by
  intro N d w q s t u v z g p _ budget
  constructor
  · rintro ⟨D,hs,ht,hc,hr⟩
    exact ⟨D,hs,ht,hc,(native_four_branch_exact N d w q s t u v z g D hs ht).mp hr⟩
  · rintro ⟨D,hs,ht,hc,hr⟩
    exact ⟨D,hs,ht,hc,(native_four_branch_exact N d w q s t u v z g D hs ht).mpr hr⟩

#print axioms native_four_branch_exact
#print axioms native_four_branch_budget

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.LinearResidual
