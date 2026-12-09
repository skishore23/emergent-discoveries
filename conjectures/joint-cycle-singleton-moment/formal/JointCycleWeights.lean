import JointCycleIdentity

open Finset

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] {t : ℕ} [Fact t.Prime]

abbrev PowerWeights (K : Type*) [Field K] (t : ℕ) :=
  (powMonoidHom (t - 1) : Kˣ →* Kˣ).range

abbrev RightChoices {K : Type*} [Field K] (t : ℕ) (p : Alphabet K) (w : PowerWeights K t) :=
  {v : Alphabet K // (p.val / v.val) ^ (t - 1) = w.val.val}

private noncomputable def weightRoot (w : PowerWeights K t) :
    {u : Kˣ // u ^ (t - 1) = w.val} :=
  ⟨Classical.choose w.property, Classical.choose_spec w.property⟩

noncomputable def rightChoicesEquiv (p : Alphabet K) (w : PowerWeights K t) :
    RightChoices t p w ≃ (powMonoidHom (t - 1) : Kˣ →* Kˣ).ker := by
  let r := weightRoot w
  let a := Units.mk0 p.val p.property
  let e : Alphabet K ≃ Kˣ :=
    unitsEquivNeZero.symm.trans ((Equiv.divLeft a).trans (Equiv.divRight r.val))
  apply e.subtypeEquiv
  intro v
  have he : e v = (a / Units.mk0 v.val v.property) / r.val := rfl
  rw [MonoidHom.mem_ker]
  change _ ↔ (e v) ^ (t - 1) = 1
  rw [he, div_pow (a / Units.mk0 v.val v.property), r.property, div_eq_one]
  constructor
  · intro h
    apply Units.ext
    simpa [a] using h
  · intro h
    simpa [a] using congrArg Units.val h

omit [Fact t.Prime] in
theorem exponent_dvd_card_units (hK : Fintype.card K = t ^ 3) :
    t - 1 ∣ Nat.card Kˣ := by
  rw [Nat.card_units, Nat.card_eq_fintype_card, hK]
  simpa using Nat.pow_sub_one_dvd_pow_sub_one t (show 1 ∣ 3 by decide)

omit [Fact t.Prime] in
theorem rightChoices_card (hK : Fintype.card K = t ^ 3) (p : Alphabet K) (w : PowerWeights K t) :
    Nat.card (RightChoices t p w) = t - 1 := by
  rw [Nat.card_congr (rightChoicesEquiv p w), IsCyclic.card_powMonoidHom_ker,
    Nat.gcd_eq_right (exponent_dvd_card_units hK)]

omit [Fact t.Prime] in
theorem powerWeights_card (hK : Fintype.card K = t ^ 3) :
    Nat.card (PowerWeights K t) = (t ^ 3 - 1) / (t - 1) := by
  rw [IsCyclic.card_powMonoidHom_range, Nat.gcd_eq_right (exponent_dvd_card_units hK),
    Nat.card_units, Nat.card_eq_fintype_card, hK]

def WeightedParameters (K : Type*) [Field K] (t l : ℕ) :=
  {pw : (Fin (l + 1) → Alphabet K) × (Fin (l + 1) → PowerWeights K t) //
    (pw.1 0).val = 1 ∧ ∑ i, ((pw.1 i).val - (pw.1 (next i)).val) * (pw.2 i).val.val = 0}

def RightArray {l : ℕ} (pw : WeightedParameters K t l) :=
  ∀ i, RightChoices t (pw.val.1 (next i)) (pw.val.2 i)

private def weightOf (p v : Alphabet K) : PowerWeights K t :=
  ⟨(Units.mk0 p.val p.property / Units.mk0 v.val v.property) ^ (t - 1), ⟨_, rfl⟩⟩

omit [Fintype K] [Fact t.Prime] in
private theorem weightOf_val (p v : Alphabet K) :
    (weightOf (t := t) p v).val.val = (p.val / v.val) ^ (t - 1) := by
  simp [weightOf]

omit [Fintype K] [Fact t.Prime] in
private theorem rightArray_heq {l : ℕ} {p q : WeightedParameters K t l}
    (he : p = q) {v : RightArray p} {w : RightArray q}
    (h : ∀ i, (v i).val = (w i).val) : HEq v w := by
  subst q
  exact heq_of_eq (funext fun i => Subtype.ext (h i))

/-- Retaining the independent right-label choices gives a bijection, even for
repeated output symbols or repeated weights. -/
def identityWeightsEquiv {l : ℕ} :
    IdentityParameters K t l ≃ Sigma (RightArray (K := K) (t := t) (l := l)) where
  toFun pv := by
    let w i := weightOf (t := t) (pv.val.1 (next i)) (pv.val.2 i)
    let pw : WeightedParameters K t l := ⟨(pv.val.1, w), pv.property.1, by
      simpa [w, weightOf_val, additiveSum, weight] using pv.property.2⟩
    exact ⟨pw, fun i => ⟨pv.val.2 i, (weightOf_val _ _).symm⟩⟩
  invFun wv := by
    refine ⟨(wv.1.val.1, fun i => (wv.2 i).val), wv.1.property.1, ?_⟩
    unfold additiveSum weight
    exact (sum_congr rfl (fun i _ => congrArg (_ * ·) (wv.2 i).property)).trans wv.1.property.2
  left_inv _ := rfl
  right_inv wv := by
    have hw : (fun i => weightOf (t := t) (wv.1.val.1 (next i)) (wv.2 i).val) = wv.1.val.2 := by
      funext i
      exact Subtype.ext (Units.ext ((weightOf_val _ _).trans (wv.2 i).property))
    apply Sigma.ext
    · exact Subtype.ext (Prod.ext rfl hw)
    · apply rightArray_heq
      · exact Subtype.ext (Prod.ext rfl hw)
      · intro i
        rfl

omit [Fact t.Prime] in
theorem rightArray_card {l : ℕ} (hK : Fintype.card K = t ^ 3)
    (pw : WeightedParameters K t l) :
    Nat.card (RightArray (K := K) (t := t) pw) = (t - 1) ^ (l + 1) := by
  unfold RightArray
  rw [Nat.card_pi]
  simp_rw [rightChoices_card hK]
  simp

theorem identityReturn_card [CharP K t] {l : ℕ} (hK : Fintype.card K = t ^ 3) :
    Nat.card {z : Fin (l + 1) → Alphabet K × Alphabet K // IdentityReturn (t := t) z} =
      Nat.card (WeightedParameters K t l) * (t - 1) ^ (l + 1) := by
  classical
  let : Fintype (WeightedParameters K t l) := by
    unfold WeightedParameters PowerWeights
    infer_instance
  let : ∀ p : WeightedParameters K t l, Finite (RightArray p) := by
    intro p
    unfold RightArray RightChoices
    infer_instance
  rw [← Nat.card_congr (identityParametersEquiv (K := K) (t := t) (l := l)),
    Nat.card_congr identityWeightsEquiv, Nat.card_sigma]
  simp_rw [rightArray_card hK]
  simp [Nat.card_eq_fintype_card]

end JointCycle
