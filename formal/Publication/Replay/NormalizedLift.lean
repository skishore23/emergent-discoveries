module

public import Publication.ReplaySpec
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Publication.Replay.Lemmas

@[expose] public section

namespace ReplaySpec

namespace NormalizedLift

open scoped BigOperators

variable {n m : ℕ}

noncomputable def rowSum (root : Fin m → Fin n → ℝ) (s : Fin m) : ℝ :=
  ∑ i, root s i

noncomputable def conditionals (root : Fin m → Fin n → ℝ) (s : Fin m) (i : Fin n) : ℝ :=
  if rowSum root s = 0 then 1 / (n : ℝ) else root s i / rowSum root s

lemma row_nonnegative (root : Fin m → Fin n → ℝ) (hr : ∀ s i, 0 ≤ root s i) (s : Fin m) :
    0 ≤ rowSum root s :=
  Finset.sum_nonneg (fun i _ => hr s i)

noncomputable def law (root : Fin m → Fin n → ℝ) (hn : 0 < n)
    (hr : ∀ s i, 0 ≤ root s i) (budget : ∑ s, (rowSum root s)^2 = (n : ℝ)) : Law ℝ n m := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcond : ∀ s, ∑ i, conditionals root s i = 1 := by
    intro s
    unfold conditionals
    split_ifs with h
    · simp [nsmul_eq_mul, npos.ne']
    · simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ h
  have pcond : ∀ s i, 0 ≤ conditionals root s i := by
    intro s i
    unfold conditionals
    split_ifs
    · exact div_nonneg zero_le_one npos.le
    · exact div_nonneg (hr s i) (row_nonnegative root hr s)
  exact { w := fun s => (rowSum root s)^2 / (n : ℝ)
          a := conditionals root
          b := conditionals root
          wn := fun s => div_nonneg (sq_nonneg _) npos.le
          an := pcond
          bn := pcond
          wt := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, budget]
            exact mul_inv_cancel₀ npos.ne'
          atotal := hcond
          btotal := hcond }

lemma diagonal_eq (root : Fin m → Fin n → ℝ) (hn : 0 < n)
    (hr : ∀ s i, 0 ≤ root s i) (budget : ∑ s, (rowSum root s)^2 = (n : ℝ)) (i : Fin n) :
    (law root hn hr budget).joint i i = (∑ s, (root s i)^2) / (n : ℝ) := by
  classical
  unfold Law.joint
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  change (rowSum root s)^2 / (n : ℝ) * conditionals root s i * conditionals root s i = _
  unfold conditionals
  split_ifs with h
  · have le : root s i ≤ rowSum root s :=
      Finset.single_le_sum (fun j _ => hr s j) (Finset.mem_univ i)
    have zero : root s i = 0 := le_antisymm (h ▸ le) (hr s i)
    simp [h, zero]
  · have hnn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

lemma clipped_eq (root : Fin m → Fin n → ℝ) (hn : 0 < n)
    (hr : ∀ s i, 0 ≤ root s i) (hi : ∀ s i, root s i ≤ 1)
    (disjoint : ∀ i s t, root s i ≠ 0 → root t i ≠ 0 → s = t)
    (budget : ∑ s, (rowSum root s)^2 = (n : ℝ)) :
    (law root hn hr budget).clipped = ∑ s, ∑ i, (root s i)^2 := by
  classical
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold Law.clipped
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal_eq, mul_div_cancel₀ _ npos.ne']
  apply min_eq_right
  by_cases h : ∃ s, root s i ≠ 0
  · obtain ⟨s, hs⟩ := h
    rw [Finset.sum_eq_single s]
    · nlinarith [mul_nonneg (hr s i) (sub_nonneg.mpr (hi s i))]
    · intro t _ hts
      have ht : root t i = 0 := by by_contra hne; exact hts (disjoint i t s hne hs)
      simp [ht]
    · exact fun ns => (ns (Finset.mem_univ s)).elim
  · have zeros : ∀ s, root s i = 0 := by
      intro s
      by_contra hne
      exact h ⟨s, hne⟩
    simp [zeros]


end NormalizedLift

end ReplaySpec
