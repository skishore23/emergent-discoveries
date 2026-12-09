import Publication.StructuralRounding.Source.Methods24AdaptiveOwnersStatement
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Emergent.StructuralMethods.VertexCoverTransfer.AdaptiveOwners

open scoped BigOperators
open MiddleBoundary (leftCore middleCore rightCore)

variable {N d : ℕ} {w : Fin N → Word d} {q : Word d}

abbrev Feasible (w : Fin N → Word d) (q : Word d) (S : Finset (Fin N)) : Prop :=
  ∃ f, repaired w q f ∧ keptOn S f

abbrev mid : Owner := middleCore 3 3

def restrictAction (S : Finset (Fin N)) (f : Fin N → Option (Fin 3)) (x : Fin N) :=
  if x ∈ S then f x else none

theorem repair_restrict {S : Finset (Fin N)} {f : Fin N → Option (Fin 3)}
    (hf : repaired w q f) : repaired w q (restrictAction S f) := by
  have present (x : Fin N) (s : Fin 3) (hx : restrictAction S f x = some s) :
      f x = some s := by
    by_cases h : x ∈ S
    · simpa [restrictAction,h] using hx
    · simp [restrictAction,h] at hx
  exact ⟨fun x s hx => hf.1 x s (present x s hx),
    fun x y hn s t hx hy => hf.2 x y hn s t (present x s hx) (present y t hy)⟩

theorem keep_restrict {S : Finset (Fin N)} {f : Fin N → Option (Fin 3)}
    (hf : keptOn S f) : keptOn S (restrictAction S f) := by
  intro x hx
  simpa [restrictAction,hx] using hf x hx

theorem spend_zero {B : OwnerPartition N} {f : Fin N → Option (Fin 3)}
    {c : Fin N → ℚ} {v : Owner} (hf : keptOn (B.bundle v) f) :
    ownerSpend B c f v = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨s,hs⟩ := hf x hx
  simp [hs]

theorem spend_filter (B : OwnerPartition N) (c : Fin N → ℚ)
    (f : Fin N → Option (Fin 3)) (v : Owner) :
    ownerSpend B c f v = ∑ x ∈ (B.bundle v).filter (fun x => f x = none), c x := by
  rw [Finset.sum_filter]
  rfl

theorem bundle_ne (B : OwnerPartition N) {u v : Owner} (h : u ≠ v)
    {x : Fin N} (hu : x ∈ B.bundle u) (hv : x ∈ B.bundle v) : False :=
  Finset.disjoint_left.mp (B.bundles_disjoint u v h) hu hv

theorem protect_ne (B : OwnerPartition N) {v : Owner}
    {x : Fin N} (hp : x ∈ B.protectedSet) (hv : x ∈ B.bundle v) : False :=
  Finset.disjoint_left.mp (B.protected_disjoint v) hp hv

def leftTest (B : OwnerPartition N) (F : Finset (Fin N)) (g : Fin N) (i : Fin 3) :=
  B.bundle (leftCore i) ∪ insert g F

def rightTest (B : OwnerPartition N) (F : Finset (Fin N)) (g : Fin N) (k : Fin 3) :=
  B.bundle (rightCore k) ∪ insert g F

def outerTest (B : OwnerPartition N) (F : Finset (Fin N)) (i k : Fin 3) :=
  B.bundle (leftCore i) ∪ B.bundle (rightCore k) ∪ F

def tripleTest (B : OwnerPartition N) (F : Finset (Fin N)) (g : Fin N) (i k : Fin 3) :=
  B.bundle (leftCore i) ∪ B.bundle (rightCore k) ∪ insert g F

structure BundleTests (w : Fin N → Word d) (q : Word d)
    (B : OwnerPartition N) (F : Finset (Fin N)) (g : Fin N) : Prop where
  gate_middle : g ∈ B.bundle mid
  feasible_left : ∀ i, Feasible w q (leftTest B F g i)
  feasible_right : ∀ k, Feasible w q (rightTest B F g k)
  feasible_outer : ∀ i k, Feasible w q (outerTest B F i k)
  blocked : ∀ i k : Fin 3, (¬ Feasible w q (tripleTest B F g i k)) ↔ 2 ≤ i.val + k.val

theorem extract_tests {B : OwnerPartition N} {p : Owner → ℚ} {c : Fin N → ℚ}
    (pos : ∀ v, 0 < p v) (forward : ForwardLift w q B p c)
    (recover : ReverseRecovery w q B p c) :
    ∃ F g, BundleTests w q B F g := by
  classical
  have middleCover : StaircaseCover {mid} := fun _ _ _ => Or.inr (Or.inl (by simp))
  obtain ⟨f,hf,keep,cap⟩ := forward {mid} middleCover
  obtain ⟨C,hC,paid⟩ := recover f hf
  have paid_mid : mid ∈ C := by
    rcases hC 0 2 (by decide) with h | h | h
    · have hp := paid _ h
      rw [spend_zero (keep _ (by decide))] at hp
      exact (not_le_of_gt (pos _) hp).elim
    · exact h
    · have hp := paid _ h
      rw [spend_zero (keep _ (by decide))] at hp
      exact (not_le_of_gt (pos _) hp).elim
  have exact_price : ownerSpend B c f mid = p mid :=
    le_antisymm (cap mid (by simp)) (paid _ paid_mid)
  let D := (B.bundle mid).filter (fun x => f x = none)
  have sumD : (∑ x ∈ D, c x) = p mid := (spend_filter B c f mid).symm.trans exact_price
  have exists_gate : ∃ g ∈ D, 0 < c g := by
    by_contra hn
    push Not at hn
    have hle : (∑ x ∈ D, c x) ≤ 0 := Finset.sum_nonpos hn
    exact (not_le_of_gt (pos mid)) (sumD ▸ hle)
  obtain ⟨g,hg,hcg⟩ := exists_gate
  have hgmem : g ∈ B.bundle mid := (Finset.mem_filter.mp hg).1
  let F := B.protectedSet ∪ (B.bundle mid \ D)
  have keepF : keptOn F f := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hf.2 x hx
    · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
      cases he : f x with
      | none => exact (hn (Finset.mem_filter.mpr ⟨hm,he⟩)).elim
      | some s => exact ⟨s,rfl⟩
  have keepL (i : Fin 3) := keep (leftCore i) (by simp [mid,leftCore,middleCore])
  have keepR (k : Fin 3) := keep (rightCore k) (by simp [mid,rightCore,middleCore])
  have project (S : Finset (Fin N)) {j : Fin N → Option (Fin 3)}
      (hj : protectedRepair w q B j) (hm : keptOn (B.bundle mid) j)
      (hs : ∀ x ∈ S, x ∈ insert g F) : keptOn S j := by
    intro x hx
    have h : x = g ∨ x ∈ B.protectedSet ∨ x ∈ B.bundle mid \ D := by
      simpa only [F,Finset.mem_insert,Finset.mem_union] using hs x hx
    rcases h with he | h | h
    · rw [he]
      exact hm g hgmem
    · exact hj.2 x h
    · exact hm x (Finset.mem_sdiff.mp h).1
  have from_selection (U : Finset Owner) (hU : StaircaseCover (Finset.univ \ U)) :
      ∃ j, protectedRepair w q B j ∧ ∀ v ∈ U, keptOn (B.bundle v) j := by
    obtain ⟨j,hj,hkeep,_⟩ := forward (Finset.univ \ U) hU
    exact ⟨j,hj,fun v hv => hkeep v (by simp [hv])⟩
  refine ⟨F,g,hgmem,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨j,hj,hkeep⟩ := from_selection {leftCore i,mid} (by
      intro a k _
      exact Or.inr (Or.inr (by simp [rightCore,leftCore,middleCore,mid])))
    refine ⟨j,hj.1,?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hl | hm
    · exact hkeep _ (by simp) x hl
    · exact project (insert g F) hj (hkeep _ (by simp)) (fun _ h => h) x hm
  · intro k
    obtain ⟨j,hj,hkeep⟩ := from_selection {mid,rightCore k} (by
      intro i a _
      exact Or.inl (by simp [rightCore,leftCore,middleCore,mid]))
    refine ⟨j,hj.1,?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hr | hm
    · exact hkeep _ (by simp) x hr
    · exact project (insert g F) hj (hkeep _ (by simp)) (fun _ h => h) x hm
  · intro i k
    refine ⟨f,hf.1,?_⟩
    intro x hx
    simp only [outerTest,Finset.mem_union] at hx
    rcases hx with (hl | hr) | hm
    · exact keepL i x hl
    · exact keepR k x hr
    · exact keepF x hm
  · intro i k
    constructor
    · intro hb
      by_contra hn
      obtain ⟨j,hj,hkeep⟩ := from_selection {leftCore i,mid,rightCore k} (by
        intro a b hab
        by_cases ha : a = i
        · by_cases hk : b = k
          · subst a; subst b; exact (hn hab).elim
          · exact Or.inr (Or.inr (by simpa [rightCore,leftCore,middleCore,mid] using hk))
        · exact Or.inl (by simpa [rightCore,leftCore,middleCore,mid] using ha))
      apply hb
      refine ⟨j,hj.1,?_⟩
      intro x hx
      simp only [tripleTest,Finset.mem_union] at hx
      rcases hx with (hl | hr) | hm
      · exact hkeep _ (by simp) x hl
      · exact hkeep _ (by simp) x hr
      · exact project (insert g F) hj (hkeep _ (by simp)) (fun _ h => h) x hm
    · intro hrow
      rintro ⟨j,hj,hkeep⟩
      let S := tripleTest B F g i k
      let j' := restrictAction S j
      have hk' : keptOn S j' := keep_restrict hkeep
      have kp : keptOn B.protectedSet j' := fun x hx =>
        hk' x (by simp [S,tripleTest,F,hx])
      have zl : ownerSpend B c j' (leftCore i) = 0 :=
        spend_zero (fun x hx => hk' x (by simp [S,tripleTest,hx]))
      have zr : ownerSpend B c j' (rightCore k) = 0 :=
        spend_zero (fun x hx => hk' x (by simp [S,tripleTest,hx]))
      have absent : (B.bundle mid).filter (fun x => j' x = none) = D.erase g := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_erase]
        constructor
        · rintro ⟨hm,hn⟩
          have hns : x ∉ S := by
            intro hs
            obtain ⟨s,he⟩ := hk' x hs
            rw [hn] at he
            contradiction
          refine ⟨fun he => hns (by simp [S,tripleTest,he]),?_⟩
          by_contra hnd
          exact hns (by simp [S,tripleTest,F,hm,hnd])
        · rintro ⟨hne,hd⟩
          have hm := (Finset.mem_filter.mp hd).1
          refine ⟨hm,?_⟩
          have hns : x ∉ S := by
            intro hs
            simp only [S,tripleTest,F,Finset.mem_union,Finset.mem_insert,Finset.mem_sdiff] at hs
            rcases hs with (hl | hr) | he | hp | ⟨_,hn⟩
            · exact bundle_ne B (by simp [mid,leftCore,middleCore]) hm hl
            · exact bundle_ne B (by simp [mid,rightCore,middleCore]) hm hr
            · exact hne he
            · exact protect_ne B hp hm
            · exact hn hd
          simp [j',restrictAction,hns]
      have zmid : ownerSpend B c j' mid < p mid := by
        rw [spend_filter,absent,← sumD,← Finset.sum_erase_add D c hg]
        exact lt_add_of_pos_right _ hcg
      obtain ⟨E,hE,he⟩ := recover j' ⟨repair_restrict hj,kp⟩
      rcases hE i k hrow with h | h | h
      · exact not_le_of_gt (pos _) ((zl ▸ he _ h))
      · exact not_le_of_gt zmid (he _ h)
      · exact not_le_of_gt (pos _) ((zr ▸ he _ h))

#print axioms extract_tests
end Emergent.StructuralMethods.VertexCoverTransfer.AdaptiveOwners
