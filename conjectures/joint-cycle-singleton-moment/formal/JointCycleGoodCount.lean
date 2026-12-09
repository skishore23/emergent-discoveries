import JointCycleIdentity

open Finset

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] {t : ℕ} [Fact t.Prime]

def Allowed (x : K) : Prop := ∃ h : x ≠ 0, Good t (⟨x, h⟩ : Alphabet K)

omit [Fact t.Prime] in
theorem cardinal_forbidden :
    Nat.card {x : K // ¬ Allowed (t := t) x} = 1 + Nat.card {a : Alphabet K // ¬ Good t a} := by
  classical
  let F := {x : K // ¬ Allowed (t := t) x}
  let F₀ := {x : F // x.val = 0}
  let F₁ := {x : F // x.val ≠ 0}
  let e₀ : F₀ ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⟨0, fun ⟨h, _⟩ => h rfl⟩, rfl⟩
      left_inv := fun x => Subtype.ext (Subtype.ext x.2.symm)
      right_inv := fun _ => rfl }
  let e₁ : F₁ ≃ {a : Alphabet K // ¬ Good t a} :=
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, fun h => x.1.2 ⟨x.2, h⟩⟩
      invFun := fun a => ⟨⟨a.1.1, fun ⟨_, h⟩ => a.2 h⟩, a.1.2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => rfl }
  have he := Nat.card_congr (Equiv.sumCompl (fun x : F => x.val = 0))
  change Nat.card (F₀ ⊕ F₁) = Nat.card F at he
  rw [Nat.card_sum, Nat.card_congr e₀, Nat.card_congr e₁] at he
  simpa only [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] using he.symm

theorem goodBranch_card_le_field {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K) :
    Nat.card (Branch (t := t) (fun _ => True) z) ≤ Fintype.card K := by
  rw [Nat.card_congr (goodRootEquiv z), ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

theorem field_le_goodBranch_card_add_error {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K)
    (hz : IdentityReturn (t := t) z) :
    Fintype.card K ≤ Nat.card (Branch (t := t) (fun _ => True) z) +
      (l + 1) * (1 + Nat.card {a : Alphabet K // ¬ Good t a}) := by
  classical
  let tr (x : K) (i : Fin (l + 1)) := trajectory (goodSlope (t := t) z) (goodShift (t := t) z) x i
  let bad (i : Fin (l + 1)) : Finset K := univ.filter fun x => ¬ Allowed (t := t) (tr x i)
  let excluded := (univ : Finset (Fin (l + 1))).biUnion bad
  have hbad (i : Fin (l + 1)) : (bad i).card ≤ 1 + Nat.card {a : Alphabet K // ¬ Good t a} := by
    rw [← cardinal_forbidden, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_le_of_injective
      (fun x : ↥(bad i) => (⟨tr x.1 i, (mem_filter.mp x.2).2⟩ : {x : K // ¬ Allowed (t := t) x}))
    intro x y he
    apply Subtype.ext
    exact walk_injective _ _ i.val (fun _ _ => goodSlope_ne_zero z _) (congrArg Subtype.val he)
  have hcard : excluded.card ≤ (l + 1) * (1 + Nat.card {a : Alphabet K // ¬ Good t a}) := by
    simpa only [card_univ, Fintype.card_fin] using
      card_biUnion_le_card_mul (univ : Finset (Fin (l + 1))) bad _ (fun i _ => hbad i)
  let e : GoodRoot (t := t) z ≃ ↥((univ : Finset K) \ excluded) :=
    { toFun := fun x => ⟨x.1, mem_sdiff.mpr ⟨mem_univ _, fun hx => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hi).2 (x.2.2 i)⟩⟩
      invFun := fun x => ⟨x.1, hz _, fun i => by
        by_contra hh
        exact (mem_sdiff.mp x.2).2 (mem_biUnion.mpr
          ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hh⟩⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (goodRootEquiv z), Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have htotal := card_sdiff_add_card_eq_card (subset_univ excluded)
  rw [card_univ] at htotal
  omega


/-- Outside identity returns, the all-good fiber is empty or a singleton. -/
theorem goodBranch_card_le_one_of_not_identity {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K)
    (hz : ¬ IdentityReturn (t := t) z) :
    Nat.card (Branch (t := t) (fun _ => True) z) ≤ 1 := by
  let a := periodic (goodSlope (t := t) z)
  let b := periodic (goodShift (t := t) z)
  let M := (prefixCoeffs a b (l + 1)).1
  let B := (prefixCoeffs a b (l + 1)).2
  by_cases hm : M = 1
  · have hB : B ≠ 0 := by
      intro h
      apply hz
      intro x
      change M * x + B = x
      simp [hm, h]
    rw [Nat.card_congr (goodRootEquiv z)]
    have : IsEmpty (GoodRoot (t := t) z) := ⟨fun x => by
      have hx := x.2.1
      change M * x.val + B = x.val at hx
      rw [hm, one_mul] at hx
      exact hB (add_left_cancel (hx.trans (add_zero _).symm))⟩
    simp
  · exact goodBranch_card_le_one_of_return_slope_ne_one z hm

end JointCycle
