module

public import Publication.Replay.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ReplaySpec

namespace CalibratedReplay

open scoped BigOperators

variable {n m : ℕ}

abbrev First (l : Law ℝ n m) : Prop := l.firstUniform
abbrev Second (l : Law ℝ n m) : Prop := l.secondUniform

lemma first_eq (l : Law ℝ n m) (i : Fin n) :
    (∑ j, l.joint i j) = ∑ s, l.w s * l.a s i := by
  unfold Law.joint
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, l.btotal]
  simp

lemma second_eq (l : Law ℝ n m) (j : Fin n) :
    (∑ i, l.joint i j) = ∑ s, l.w s * l.b s j := by
  unfold Law.joint
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ∑ i, (l.w s * l.b s j) * l.a s i :=
      Finset.sum_congr rfl (fun i _ => mul_right_comm _ _ _)
    _ = _ := by simp [← Finset.mul_sum, l.atotal]

lemma exact_calibrated (l : Law ℝ n m) (h : First l ∨ Second l) :
    (∀ i, l.joint i i ≤ 1/(n : ℝ)) ∧ (∑ i, l.joint i i) ≤ (m : ℝ)/(n : ℝ) := by
  have nonnegA : ∀ s i, 0 ≤ l.w s * l.a s i := fun s i => mul_nonneg (l.wn s) (l.an s i)
  have nonnegB : ∀ s i, 0 ≤ l.w s * l.b s i := fun s i => mul_nonneg (l.wn s) (l.bn s i)
  rcases h with h | h
  · have boundA (s : Fin m) (i : Fin n) : l.w s*l.a s i ≤ 1/(n : ℝ) := by
      rw [← h i, first_eq]
      exact Finset.single_le_sum (fun t _ => nonnegA t i) (Finset.mem_univ s)
    constructor
    · intro i
      rw [← h i]
      exact Finset.single_le_sum (fun j _ => l.joint_nonnegative i j) (Finset.mem_univ i)
    · unfold Law.joint
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ s : Fin m, ∑ i : Fin n, (1/(n : ℝ))*l.b s i :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (boundA s i) (l.bn s i)
        _ = _ := by simp [← Finset.mul_sum, l.btotal, nsmul_eq_mul, div_eq_mul_inv]
  · have boundB (s : Fin m) (i : Fin n) : l.w s*l.b s i ≤ 1/(n : ℝ) := by
      rw [← h i, second_eq]
      exact Finset.single_le_sum (fun t _ => nonnegB t i) (Finset.mem_univ s)
    constructor
    · intro i
      rw [← h i]
      exact Finset.single_le_sum (fun j _ => l.joint_nonnegative j i) (Finset.mem_univ i)
    · unfold Law.joint
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ s : Fin m, ∑ i : Fin n, (1/(n : ℝ))*l.a s i :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right (boundB s i) (l.an s i)
        _ = _ := by simp [← Finset.mul_sum, l.atotal, nsmul_eq_mul, div_eq_mul_inv]

theorem lower (hn : 0 < n) (l : Law ℝ n m) (h : First l ∨ Second l) :
    1 - (m : ℝ)/(n : ℝ) ≤ l.tv := by
  obtain ⟨diag, trace⟩ := exact_calibrated l h
  rw [l.tv_eq_overlap hn.ne']
  simp_rw [min_eq_right (diag _)]
  exact sub_le_sub_left trace 1

private def classSize (bucket : Fin n → Fin m) (s : Fin m) : ℕ :=
  (Finset.univ.filter (fun i => bucket i = s)).card

private noncomputable def classConditional (bucket : Fin n → Fin m) (s : Fin m) (i : Fin n) : ℝ :=
  if bucket i = s then 1 / (classSize bucket s : ℝ) else 0

private lemma class_pos (bucket : Fin n → Fin m) (onto : Function.Surjective bucket) (s : Fin m) :
    0 < classSize bucket s := by
  obtain ⟨i,hi⟩ := onto s
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

private lemma class_total (bucket : Fin n → Fin m) :
    ∑ s, classSize bucket s = n := by
  unfold classSize
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private noncomputable def law (hn : 0 < n) (bucket : Fin n → Fin m)
    (onto : Function.Surjective bucket) : Law ℝ n m := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have cpos (s : Fin m) : 0 < (classSize bucket s : ℝ) := by exact_mod_cast class_pos bucket onto s
  have cond_nn (s : Fin m) (i : Fin n) : 0 ≤ classConditional bucket s i := by
    unfold classConditional
    split_ifs
    · exact div_nonneg zero_le_one (cpos s).le
    · exact le_rfl
  have cond_total (s : Fin m) : ∑ i, classConditional bucket s i = 1 := by
    unfold classConditional
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
    change (classSize bucket s : ℝ) * (classSize bucket s : ℝ)⁻¹ = 1
    exact mul_inv_cancel₀ (cpos s).ne'
  have wt : ∑ s, (classSize bucket s : ℝ) = n := by exact_mod_cast class_total bucket
  exact { w := fun s => (classSize bucket s : ℝ) / n
          a := classConditional bucket
          b := classConditional bucket
          wn := fun s => div_nonneg (Nat.cast_nonneg _) npos.le
          an := cond_nn
          bn := cond_nn
          wt := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, wt]
            exact mul_inv_cancel₀ npos.ne'
          atotal := cond_total
          btotal := cond_total }

private lemma weightedConditional (hn : 0 < n) (bucket : Fin n → Fin m)
    (onto : Function.Surjective bucket) (s : Fin m) (i : Fin n) :
    (law hn bucket onto).w s * classConditional bucket s i =
      if bucket i = s then (1 : ℝ) / n else 0 := by
  change (classSize bucket s : ℝ) / (n : ℝ) * classConditional bucket s i = _
  unfold classConditional
  split_ifs
  · have cpos : 0 < (classSize bucket s : ℝ) := by exact_mod_cast class_pos bucket onto s
    have npos : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
  · simp

theorem attain (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ l : Law ℝ n m, First l ∧ Second l ∧ l.tv = 1 - (m : ℝ)/(n : ℝ) := by
  let bucket (i : Fin n) : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
  have onto : Function.Surjective bucket := by
    intro s
    refine ⟨⟨s.val, s.isLt.trans_le hmn⟩, ?_⟩
    apply Fin.ext
    exact Nat.mod_eq_of_lt s.isLt
  let result := law hn bucket onto
  have weightedA (s : Fin m) (i : Fin n) : result.w s * result.a s i =
      if bucket i = s then (1 : ℝ) / n else 0 := weightedConditional hn bucket onto s i
  have aeqb (s : Fin m) (i : Fin n) : result.a s i = result.b s i := rfl
  have first : First result := by
    intro i
    rw [first_eq]
    simp_rw [weightedA]
    simp
  have second : Second result := by
    intro i
    rw [second_eq]
    simp_rw [← aeqb, weightedA]
    simp
  have trace : (∑ i, result.joint i i) = (m : ℝ)/(n : ℝ) := by
    unfold Law.joint
    rw [Finset.sum_comm]
    simp_rw [weightedA, ← aeqb, ite_mul, zero_mul]
    have cond_zero (s : Fin m) (i : Fin n) : bucket i ≠ s → result.a s i = 0 := by
      intro h
      change classConditional bucket s i = 0
      simp [classConditional, h]
    have per (s : Fin m) : (∑ i, if bucket i = s then 1/(n : ℝ) * result.a s i else 0) =
        1/(n : ℝ) := by
      calc
        _ = ∑ i, 1/(n : ℝ) * result.a s i := by
          apply Finset.sum_congr rfl
          intro i _
          split_ifs with h
          · rfl
          · rw [cond_zero s i h, mul_zero]
        _ = _ := by rw [← Finset.mul_sum, result.atotal, mul_one]
    simp_rw [per]
    simp [nsmul_eq_mul, div_eq_mul_inv]
  refine ⟨result, first, second, ?_⟩
  rw [result.tv_eq_overlap hn.ne']
  have diag := (exact_calibrated result (.inl first)).1
  simp_rw [min_eq_right (diag _), trace]


end CalibratedReplay

end ReplaySpec
