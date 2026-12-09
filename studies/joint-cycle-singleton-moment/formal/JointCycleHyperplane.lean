import JointCycleSpec
import Mathlib.Tactic

open Finset

namespace JointCycle

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [Fintype K]

/-- A single nonzero coefficient eliminates one free field coordinate. -/
def hyperplaneEquiv (a : I → K) (b : K) (j : I) (hj : a j ≠ 0) :
    {x : I → K // ∑ i, a i * x i = b} ≃ ({i : I // i ≠ j} → K) where
  toFun x i := x.1 i
  invFun y := by
    let c := (b - ∑ i : {i : I // i ≠ j}, a i * y i) / a j
    let x (i : I) := if h : i = j then c else y ⟨i, h⟩
    refine ⟨x, ?_⟩
    have hx : (∑ i ∈ univ.erase j, a i * x i) =
        ∑ i : {i : I // i ≠ j}, a i * y i := by
      rw [← sum_attach]
      apply sum_bij (fun i _ => ⟨i.1, (mem_erase.mp i.2).1⟩)
      · intro i _
        exact mem_univ _
      · intro i _ k _ he
        exact Subtype.ext (congrArg (fun k : {k : I // k ≠ j} => k.val) he)
      · intro i _
        exact ⟨⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩⟩, mem_attach _ _, rfl⟩
      · intro i _
        simp [x, (mem_erase.mp i.2).1]
    rw [← sum_erase_add _ _ (mem_univ j), hx]
    simp only [x, dite_eq_left rfl, c, mul_div_cancel₀ _ hj]
    ring
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if i = j then (b - ∑ k : {k : I // k ≠ j}, a k * x.1 k) / a j
      else x.1 i) = x.1 i
    split
    · rename_i he
      subst i
      apply (div_eq_iff hj).mpr
      have hx := x.2
      rw [← sum_erase_add _ _ (mem_univ j)] at hx
      have hs : (∑ k : {k : I // k ≠ j}, a k * x.1 k) = ∑ k ∈ univ.erase j, a k * x.1 k :=
        (sum_subtype (univ.erase j) (fun k => by simp) (fun k => a k * x.1 k)).symm
      rw [hs]
      linear_combination -hx
    · rfl
  right_inv y := funext fun i => by simp [i.2]

theorem hyperplane_card [DecidableEq K] (a : I → K) (b : K) (j : I) (hj : a j ≠ 0) :
    Nat.card {x : I → K // ∑ i, a i * x i = b} = Fintype.card K ^ (Fintype.card I - 1) := by
  rw [Nat.card_congr (hyperplaneEquiv a b j hj), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_subtype_compl (fun i : I => i = j)]
  simp

/-- Fixing one coordinate still leaves an affine hyperplane when a different
coordinate has a nonzero coefficient. -/
def sliceEquiv (a : I → K) (b c : K) (i : I) :
    {x : I → K // (∑ j, a j * x j = b) ∧ x i = c} ≃
      {y : {j : I // j ≠ i} → K // ∑ j : {j : I // j ≠ i}, a j * y j = b - a i * c} := by
  let elim := Equiv.piSplitAt i (fun _ : I => K)
  have he (x : I → K) :
      (∑ j, a j * x j) = a i * x i + ∑ j : {j : I // j ≠ i}, a j * x j := by
    rw [← sum_erase_add _ _ (mem_univ i), add_comm]
    congr 1
    exact sum_subtype (univ.erase i) (fun j => by simp) (fun j => a j * x j)
  let e : {x : I → K // (∑ j, a j * x j = b) ∧ x i = c} ≃
      {p : K × ({j : I // j ≠ i} → K) // p.1 = c ∧
        ∑ j : {j : I // j ≠ i}, a j * p.2 j = b - a i * c} :=
    elim.subtypeEquiv fun x => by
      change _ ↔ x i = c ∧ ∑ j : {j : I // j ≠ i}, a j * x j = b - a i * c
      rw [he]
      constructor
      · rintro ⟨h, hxi⟩
        refine ⟨hxi, ?_⟩
        rw [hxi] at h
        linear_combination h
      · rintro ⟨hxi, h⟩
        refine ⟨?_, hxi⟩
        rw [hxi]
        linear_combination h
  exact e.trans
    { toFun := fun p => ⟨p.1.2, p.2.2⟩
      invFun := fun y => ⟨(c, y.1), rfl, y.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.2.1.symm rfl)
      right_inv := fun _ => rfl }

theorem slice_card [DecidableEq K] (a : I → K) (b c : K) (i : I)
    (j : {j : I // j ≠ i}) (hj : a j ≠ 0) :
    Nat.card {x : I → K // (∑ j, a j * x j = b) ∧ x i = c} =
      Fintype.card K ^ (Fintype.card I - 2) := by
  rw [Nat.card_congr (sliceEquiv a b c i), hyperplane_card _ _ j hj,
    Fintype.card_subtype_compl (fun j : I => j = i)]
  simp [Nat.sub_sub]


/-- Removing the coordinate hyperplanes loses at most one slice per coordinate. -/
theorem nonzero_hyperplane_card_bounds [DecidableEq K]
    (a : I → K) (b : K) (j₀ j₁ : I) (hne : j₀ ≠ j₁) (h₀ : a j₀ ≠ 0) (h₁ : a j₁ ≠ 0) :
    let M := Nat.card {x : I → K // (∑ i, a i * x i = b) ∧ ∀ i, x i ≠ 0}
    let q := Fintype.card K
    M ≤ q ^ (Fintype.card I - 1) ∧
      q ^ (Fintype.card I - 1) ≤ M + Fintype.card I * q ^ (Fintype.card I - 2) := by
  classical
  dsimp only
  let H := {x : I → K // ∑ i, a i * x i = b}
  let : Fintype H := Fintype.ofFinite _
  let Z (i : I) := (univ : Finset H).filter (fun x => x.val i = 0)
  let excluded := (univ : Finset I).biUnion Z
  let S := (univ : Finset H) \ excluded
  let e : {x : I → K // (∑ i, a i * x i = b) ∧ ∀ i, x i ≠ 0} ≃ ↥S :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, mem_sdiff.mpr ⟨mem_univ _, fun hx => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
        exact x.2.2 i (mem_filter.mp hi).2⟩⟩
      invFun := fun x => ⟨x.1.1, x.1.2, fun i hi => (mem_sdiff.mp x.2).2
        (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZ (i : I) : (Z i).card = Fintype.card K ^ (Fintype.card I - 2) := by
    let eZ : ↥(Z i) ≃ {x : I → K // (∑ j, a j * x j = b) ∧ x i = 0} :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, mem_filter.mpr ⟨mem_univ _, x.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eZ]
    by_cases hi : i = j₀
    · exact slice_card a b 0 i ⟨j₁, hi ▸ hne.symm⟩ h₁
    · exact slice_card a b 0 i ⟨j₀, Ne.symm hi⟩ h₀
  have hex : excluded.card ≤ Fintype.card I * Fintype.card K ^ (Fintype.card I - 2) := by
    simpa only [card_univ] using card_biUnion_le_card_mul (univ : Finset I) Z _
      (fun i _ => (hZ i).le)
  have ht := card_sdiff_add_card_eq_card (subset_univ excluded)
  change S.card + excluded.card = Fintype.card H at ht
  rw [← Nat.card_eq_fintype_card, hyperplane_card a b j₀ h₀] at ht
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

end JointCycle
