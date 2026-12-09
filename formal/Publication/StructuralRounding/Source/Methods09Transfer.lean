import Publication.StructuralRounding.Source.Methods08VertexCoverStatement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Emergent.StructuralMethods.VertexCoverTransfer

variable {n N d : ℕ} {A : Type} [Fintype A]

abbrev Parts (n : ℕ) (A : Type) := Fin n ⊕ (A × Fin (n+1))

def coreIndex (e : Parts n A ≃ Fin N) : Fin n ↪ Fin N :=
  ⟨fun u => e (.inl u), fun _ _ h => Sum.inl.inj (e.injective h)⟩

def copyIndex (e : Parts n A ≃ Fin N) (a : A) (r : Fin (n+1)) : Fin N :=
  e (.inr (a,r))

omit [Fintype A] in
theorem core_ne_copy (e : Parts n A ≃ Fin N) (u : Fin n) (a : A) (r : Fin (n+1)) :
    coreIndex e u ≠ copyIndex e a r := by
  intro h
  have hh : Sum.inl u = (Sum.inr (a,r) : Parts n A) := e.injective h
  cases hh

theorem sum_parts {M : Type} [AddCommMonoid M] (e : Parts n A ≃ Fin N)
    (z : Fin N → M) :
    (∑ i, z i) = (∑ u, z (coreIndex e u)) + ∑ a, ∑ r, z (copyIndex e a r) := by
  classical
  rw [← e.sum_comp z, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem protected_copy (e : Parts n A ≃ Fin N) (f : Fin N → Option (Fin 3))
    (h : unitCost f ≤ n) (a : A) : ∃ r s, f (copyIndex e a r) = some s := by
  classical
  by_contra! hf
  have hd (r : Fin (n+1)) : f (copyIndex e a r) = none := by
    cases hs : f (copyIndex e a r) with
    | none => rfl
    | some s => exact (hf r s hs).elim
  unfold unitCost at h
  rw [sum_parts e] at h
  have ha : (∑ r : Fin (n+1), if f (copyIndex e a r) = none then 1 else 0) ≤
      ∑ b : A, ∑ r : Fin (n+1), if f (copyIndex e b r) = none then 1 else 0 :=
    Finset.single_le_sum
      (f := fun b : A => ∑ r : Fin (n+1), if f (copyIndex e b r) = none then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  simp [hd] at ha
  omega

theorem integer_from_representatives (e : Parts n A ≃ Fin N)
    {E : Fin n → Fin n → Prop} {w : Fin N → Word d} {q : Word d}
    (block : ∀ (r : A → Fin (n+1)) (u v : Fin n), E u v →
      ∀ f, repaired w q f → (∀ a, ∃ s, f (copyIndex e a (r a)) = some s) →
      ∀ s t, f (coreIndex e u) = some s → f (coreIndex e v) = some t → False)
    (f : Fin N → Option (Fin 3)) (hf : repaired w q f) (h : unitCost f ≤ n) :
    ∃ D : Finset (Fin n), graphCover E D ∧
      (∀ u, u ∈ D ↔ f (coreIndex e u) = none) ∧ D.card ≤ unitCost f := by
  classical
  choose r hr using protected_copy e f h
  let D := Finset.univ.filter (fun u => f (coreIndex e u) = none)
  have mem (u : Fin n) : u ∈ D ↔ f (coreIndex e u) = none := by simp [D]
  refine ⟨D, ?_, mem, ?_⟩
  · intro u v huv
    cases hu : f (coreIndex e u) with
    | none => exact Or.inl ((mem u).mpr hu)
    | some s =>
      cases hv : f (coreIndex e v) with
      | none => exact Or.inr ((mem v).mpr hv)
      | some t => exact (block r u v huv f hf hr s t hu hv).elim
  · unfold unitCost
    rw [sum_parts e]
    have hs : (∑ u, if f (coreIndex e u) = none then 1 else 0) = D.card := by
      rw [Finset.card_eq_sum_ones D]
      unfold D
      rw [Finset.sum_filter]
    omega

theorem fractional_lift (e : Parts n A ≃ Fin N)
    {E : Fin n → Fin n → Prop} {w : Fin N → Word d} {q : Word d}
    (irref : ∀ u, ¬ E u u)
    (lift : ∀ D : Finset (Fin n), graphCover E D →
      ∃ f, repaired w q f ∧ (∀ u, f (coreIndex e u) = none ↔ u ∈ D) ∧
        (∀ i, (∀ u, coreIndex e u ≠ i) → ∃ s, f i = some s) ∧ unitCost f = D.card)
    (x : Fin n → ℚ) (hx : fracGraphCover E x) :
    ∃ z, fracNativeCover w q z ∧ (∀ u, z (coreIndex e u) = x u) ∧
      (∀ i, (∀ u, coreIndex e u ≠ i) → z i = 0) ∧
      (∑ i, z i) = ∑ u, x u := by
  classical
  let z : Fin N → ℚ := fun i => (e.symm i).elim x (fun _ => 0)
  have zcore (u : Fin n) : z (coreIndex e u) = x u := by
    change (e.symm (e (.inl u))).elim x (fun _ => 0) = x u
    rw [e.symm_apply_apply]
    rfl
  have zcopy (a : A) (r : Fin (n+1)) : z (copyIndex e a r) = 0 := by
    simp [z, copyIndex]
  have hz (i : Fin N) : 0 ≤ z i := by
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i with
    | inl u => exact (zcore u).symm ▸ hx.1 u
    | inr p => exact (zcopy p.1 p.2).symm ▸ le_rfl
  refine ⟨z, ⟨hz, ?_⟩, zcore, ?_, ?_⟩
  · intro S hS
    by_contra! hsmall
    let D := Finset.univ.filter (fun u => coreIndex e u ∉ S)
    have hD : graphCover E D := by
      intro u v huv
      by_contra! hn
      have hu : coreIndex e u ∈ S := by simpa [D] using hn.1
      have hv : coreIndex e v ∈ S := by simpa [D] using hn.2
      have hne : u ≠ v := by
        intro h
        subst v
        exact irref u huv
      have hp : ({coreIndex e u, coreIndex e v} : Finset _) ⊆ S :=
        Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => hz i)
      rw [Finset.sum_pair (fun he => hne ((coreIndex e).injective he)), zcore, zcore] at hsum
      exact (not_le_of_gt hsmall) ((hx.2 u v huv).trans hsum)
    obtain ⟨f,hf,hcore,haux,_⟩ := lift D hD
    apply hS
    refine ⟨f,hf,?_⟩
    intro i hi
    by_cases h : ∃ u, coreIndex e u = i
    · obtain ⟨u,rfl⟩ := h
      have hn : f (coreIndex e u) ≠ none := by
        intro he
        have hd := (hcore u).mp he
        simp [D,hi] at hd
      cases he : f (coreIndex e u) with
      | none => exact (hn he).elim
      | some s => exact ⟨s,rfl⟩
    · exact haux i (fun u hu => h ⟨u,hu⟩)
  · intro i hi
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl u => exact (hi u rfl).elim
    | inr p => exact zcopy p.1 p.2
  · simp [sum_parts e z, zcore, zcopy]

theorem fractional_from_representatives (e : Parts n A ≃ Fin N)
    {E : Fin n → Fin n → Prop} {w : Fin N → Word d} {q : Word d}
    (irref : ∀ u, ¬ E u u)
    (block : ∀ (r : A → Fin (n+1)) (u v : Fin n), E u v →
      ∀ f, repaired w q f → (∀ a, ∃ s, f (copyIndex e a (r a)) = some s) →
      ∀ s t, f (coreIndex e u) = some s → f (coreIndex e v) = some t → False)
    (z : Fin N → ℚ) (hz : fracNativeCover w q z) :
    ∃ x, fracGraphCover E x ∧ (∑ u, x u) ≤ ∑ i, z i := by
  classical
  have hmin (a : A) : ∃ r : Fin (n+1), ∀ s, z (copyIndex e a r) ≤ z (copyIndex e a s) :=
    Finite.exists_min _
  choose r hr using hmin
  let T := ∑ a, z (copyIndex e a (r a))
  have hT : 0 ≤ T := Finset.sum_nonneg (fun _ _ => hz.1 _)
  let x : Fin n → ℚ := fun u => z (coreIndex e u) + T
  refine ⟨x, ⟨fun u => add_nonneg (hz.1 _) hT, ?_⟩, ?_⟩
  · intro u v huv
    let G := ({coreIndex e u, coreIndex e v} : Finset _)
    let C := Finset.univ.image (fun a => copyIndex e a (r a))
    have hu : coreIndex e u ∈ G := by simp [G]
    have hv : coreIndex e v ∈ G := by simp [G]
    have hc (a : A) : copyIndex e a (r a) ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have bad : ¬ ∃ f, repaired w q f ∧ keptOn (G ∪ C) f := by
      rintro ⟨f,hf,hkeep⟩
      obtain ⟨s,hs⟩ := hkeep _ (Finset.mem_union_left _ hu)
      obtain ⟨t,ht⟩ := hkeep _ (Finset.mem_union_left _ hv)
      exact block r u v huv f hf (fun a => hkeep _ (Finset.mem_union_right _ (hc a))) s t hs ht
    have hdisj : Disjoint G C := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
      change copyIndex e a (r a) ∈ ({coreIndex e u, coreIndex e v} : Finset _) at hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      exact hi.elim (fun h => core_ne_copy e u a (r a) h.symm)
        (fun h => core_ne_copy e v a (r a) h.symm)
    have hne : coreIndex e u ≠ coreIndex e v := by
      intro he
      have hh := (coreIndex e).injective he
      subst v
      exact irref u huv
    have hsum := hz.2 _ bad
    rw [Finset.sum_union hdisj] at hsum
    have hC : (∑ i ∈ C, z i) = T := by
      unfold C T
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact congrArg Prod.fst (Sum.inr.inj (e.injective hab))
    change 1 ≤ (∑ i ∈ ({coreIndex e u, coreIndex e v} : Finset _), z i) + ∑ i ∈ C, z i at hsum
    rw [Finset.sum_pair hne, hC] at hsum
    dsimp [x]
    linarith
  · rw [sum_parts e z]
    dsimp [x]
    rw [Finset.sum_add_distrib]
    apply add_le_add_right
    calc
      _ = ∑ a : A, ∑ _ : Fin n, z (copyIndex e a (r a)) := by
        unfold T
        rw [Finset.sum_comm]
      _ ≤ ∑ a : A, ∑ s : Fin (n+1), z (copyIndex e a s) := by
        apply Finset.sum_le_sum
        intro a _
        calc
          _ ≤ ∑ s : Fin (n+1), z (copyIndex e a (r a)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            exact nsmul_le_nsmul_left (hz.1 _) (Nat.le_succ n)
          _ ≤ _ := Finset.sum_le_sum (fun s _ => hr a s)

#print axioms protected_copy
#print axioms integer_from_representatives
#print axioms fractional_lift
#print axioms fractional_from_representatives

end Emergent.StructuralMethods.VertexCoverTransfer
