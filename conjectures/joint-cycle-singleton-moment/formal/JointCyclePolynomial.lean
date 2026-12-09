import JointCycleField

open Finset Polynomial

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {t : ℕ} [Fact t.Prime]

/-- A nontrivial linearized equation has at most t roots, even in the full field. -/
theorem linearized_card_le (A B : K) (h : A ≠ 0 ∨ B ≠ 0) :
    (univ.filter fun x : K => A * x ^ t + B * x = 0).card ≤ t := by
  let p : K[X] := C A * X ^ t + C B * X ^ (1 : ℕ)
  have ht := (Fact.out : t.Prime).one_lt
  have hp : p ≠ 0 := by
    intro hz
    rcases h with hA | hB
    · have he := congrArg (fun p : K[X] => p.coeff t) hz
      have ht' : t ≠ 1 := by omega
      apply hA
      simpa only [p, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_right ht', ite_eq_right (Ne.symm ht'),
        ite_true, add_zero, coeff_zero] using he
    · have he := congrArg (fun p : K[X] => p.coeff 1) hz
      have ht' : t ≠ 1 := by omega
      apply hB
      simpa only [p, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_right ht', ite_eq_right (Ne.symm ht'),
        ite_true, zero_add, coeff_zero] using he
  have hs : (univ.filter fun x : K => A * x ^ t + B * x = 0).val ⊆ p.roots := by
    intro x hx
    apply (mem_roots hp).mpr
    change p.eval x = 0
    have hroot := (mem_filter.mp (Finset.mem_val.mp hx)).2
    simpa [p] using hroot
  exact (card_le_degree_of_subset_roots hs).trans (natDegree_add_le_of_degree_le
    (natDegree_C_mul_X_pow_le A t) ((natDegree_C_mul_X_pow_le B 1).trans ht.le))

/-- A ratio at a mixed vertex has at most t right-label witnesses for a fixed
nonzero target multiplier. The two cases are the branch return and the
hypothetical all-good return. -/
theorem mixed_vertex_card_le {a : Alphabet K} (ha : Good t a) {κ : K} (hκ : κ ≠ 0)
    (j : ℕ) (hj : j = 1 ∨ j = t) :
    (univ.filter fun y : Alphabet K => (localTable t a y).val ^ j = κ * y.val).card ≤ t := by
  let S := univ.filter fun y : Alphabet K => (localTable t a y).val ^ j = κ * y.val
  let A := if j = 1 then -κ * a.val else 1 - κ * a.val
  let B := if j = 1 then 1 - κ else -κ
  have hcoef : A ≠ 0 ∨ B ≠ 0 := by
    by_cases hh : j = 1
    · exact Or.inl (by simpa [A, hh] using And.intro hκ a.property)
    · exact Or.inr (by simp [B, hh, hκ])
  have him : S.image (fun y => (localTable t a y).val) ⊆
      univ.filter (fun x : K => A * x ^ t + B * x = 0) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have hy' := (mem_filter.mp hy).2
    have hy0 := (localTable_good_iff (y := y) ha).mp rfl
    unfold rowMap at hy0
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hj with hj | hj
    · simp only [A, B, hj, ite_true, pow_one] at *
      linear_combination hy' - κ * hy0
    · have ht : t ≠ 1 := (Fact.out : t.Prime).one_lt.ne'
      simp only [A, B, hj, ite_eq_right ht] at *
      linear_combination hy' - κ * hy0
  have hi : Function.Injective (fun y => (localTable t a y).val) :=
    fun _ _ he => localTable_row_injective a (Subtype.ext he)
  rw [← card_image_of_injective S hi]
  exact (card_le_card him).trans (linearized_card_le A B hcoef)

/-- For distinct good rows, a prescribed ratio of their outputs has at most t witnesses. -/
theorem good_vertex_card_le {a b : Alphabet K} (ha : Good t a) (hb : Good t b)
    (hab : a ≠ b) {κ : K} :
    (univ.filter fun y : Alphabet K => (localTable t a y).val = κ * (localTable t b y).val).card ≤ t := by
  let S := univ.filter fun y : Alphabet K => (localTable t a y).val = κ * (localTable t b y).val
  let A := a.val * κ ^ t - b.val
  let B := κ - 1
  have hcoef : A ≠ 0 ∨ B ≠ 0 := by
    by_cases h : κ = 1
    · exact Or.inl (by simpa [A, h, sub_ne_zero] using fun h' => hab (Subtype.ext h'))
    · exact Or.inr (sub_ne_zero.mpr h)
  have him : S.image (fun y => (localTable t b y).val) ⊆
      univ.filter (fun x : K => A * x ^ t + B * x = 0) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have hy' := (mem_filter.mp hy).2
    have hy₁ := (localTable_good_iff (y := y) ha).mp rfl
    have hy₂ := (localTable_good_iff (y := y) hb).mp rfl
    unfold rowMap at hy₁ hy₂
    rw [hy', mul_pow] at hy₁
    exact mem_filter.mpr ⟨mem_univ _, by dsimp [A, B]; linear_combination hy₁ - hy₂⟩
  have hi : Function.Injective (fun y => (localTable t b y).val) :=
    fun _ _ he => localTable_row_injective b (Subtype.ext he)
  rw [← card_image_of_injective S hi]
  exact (card_le_card him).trans (linearized_card_le A B hcoef)

end JointCycle
