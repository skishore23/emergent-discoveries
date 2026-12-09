import ArbitraryAffineWindows

open scoped BigOperators

namespace ArbitraryAffine

section Counts

variable {p q : ℕ} [NeZero p]

instance (q : ℕ) (s a : ZMod p) : Decidable (InWindow q s a) :=
  inferInstanceAs (Decidable ((a - s).val < q))

theorem windowStarts_card (hq : q ≤ p) (a : ZMod p) :
    (Finset.univ.filter (fun s : ZMod p => InWindow q s a)).card = q := by
  classical
  let f (k : Fin q) := a - (k.val : ZMod p)
  have hinj : Function.Injective f := by
    intro x y he
    have hh : (x.val : ZMod p) = y.val := sub_right_inj.mp he
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (x.isLt.trans_le hq),
      ZMod.val_natCast_of_lt (y.isLt.trans_le hq)] using congrArg ZMod.val hh
  have he : Finset.univ.filter (fun s : ZMod p => InWindow q s a) = Finset.univ.image f := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hs
      exact ⟨⟨(a - s).val, hs⟩, by simp [f]⟩
    · rintro ⟨x, rfl⟩
      simp [f, InWindow, ZMod.val_natCast_of_lt (x.isLt.trans_le hq), x.isLt]
  rw [he, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

noncomputable def restricted {X J : Type*} [Fintype J] [DecidableEq J] (D : Finset X)
    (b : X → J → ZMod p) (q : ℕ) (s : J → ZMod p) : Finset X := by
  classical
  exact D.filter (fun x => ∀ j, InWindow q (s j) (b x j))

omit [NeZero p] in
theorem mem_restricted {X J : Type*} [Fintype J] [DecidableEq J] {D : Finset X}
    {b : X → J → ZMod p} {s : J → ZMod p} {x : X} :
    x ∈ restricted D b q s ↔ x ∈ D ∧ ∀ j, InWindow q (s j) (b x j) :=
  by
    classical
    exact Finset.mem_filter

private theorem productStarts_card {J : Type*} [Fintype J] [DecidableEq J] (hq : q ≤ p)
    (b : J → ZMod p) :
    (Finset.univ.filter (fun s : J → ZMod p => ∀ j, InWindow q (s j) (b j))).card =
      q ^ Fintype.card J := by
  classical
  let A := Finset.univ.filter (fun s : J → ZMod p => ∀ j, InWindow q (s j) (b j))
  let B (j : J) := Finset.univ.filter (fun s : ZMod p => InWindow q s (b j))
  let e : A ≃ ((j : J) → B j) :=
    { toFun := fun s j => ⟨s.val j, show s.val j ∈ B j from Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp s.property).2 j⟩⟩
      invFun := fun s => ⟨fun j => (s j).val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp (s j).property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  rw [Fintype.card_pi] at he
  have he' : A.card = ∏ j, (B j).card := by simpa only [Fintype.card_coe] using he
  change A.card = _
  rw [he']
  have hc (j : J) : (B j).card = q := windowStarts_card hq (b j)
  simp [hc]

/-- Product windows have exactly the stated total incidence with a finite domain. -/
theorem sum_restricted_card {X J : Type*} [Fintype J] [DecidableEq J] (hq : q ≤ p)
    (D : Finset X) (b : X → J → ZMod p) :
    (∑ s : J → ZMod p, (restricted D b q s).card) = D.card * q ^ Fintype.card J := by
  classical
  have he (s : J → ZMod p) : (restricted D b q s).card =
      ∑ x ∈ D, if ∀ j, InWindow q (s j) (b x j) then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm]
  simp [Finset.sum_boole, productStarts_card hq]

theorem exists_restriction_large {X J : Type*} [Fintype J] [DecidableEq J] (hq : q ≤ p)
    (D : Finset X) (b : X → J → ZMod p) :
    ∃ s : J → ZMod p, D.card * q ^ Fintype.card J ≤
      (restricted D b q s).card * p ^ Fintype.card J := by
  classical
  obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ (fun s => (restricted D b q s).card)
    (show (Finset.univ : Finset (J → ZMod p)).Nonempty from ⟨fun _ => 0, Finset.mem_univ _⟩)
  refine ⟨s, ?_⟩
  rw [← sum_restricted_card hq D b]
  calc
    _ ≤ ∑ _ : J → ZMod p, (restricted D b q s).card := Finset.sum_le_sum hs
    _ = _ := by simp [ZMod.card, Nat.mul_comm]

end Counts

end ArbitraryAffine
