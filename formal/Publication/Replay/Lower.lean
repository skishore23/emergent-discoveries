module

public import Publication.Replay.Bridge

@[expose] public section

namespace ReplaySpec

open scoped BigOperators
open Finset

namespace ExactTV

private theorem uniqueParts (a b : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1)
    (eq : (a : ℝ)+x = (b : ℝ)+y) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with hab | hba
  · have hcast : (a : ℝ)+1 ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  · have hcast : (b : ℝ)+1 ≤ (a : ℝ) := by exact_mod_cast hba
    linarith

theorem corner_budget_lower {n m q r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : r ≤ m)
    (f : ℝ) (hf : 0 ≤ f) (hf1 : f < 1)
    (u : Fin m → Fin n → ℝ) (box : ∀ s i, 0 ≤ u s i ∧ u s i ≤ 1)
    (total : (∑ s, ∑ i, u s i) = ((m*q+r : ℕ) : ℝ)+f^2) :
    balancedCost q r m f ≤ GeometricCost.cost u := by
  obtain ⟨v,vbox,vsum,vcost,vsingle⟩ := Corner.clipped_root_corner u box
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at vsum
  obtain ⟨marked,count,g,hg,hg1,counts,cost⟩ := corner_counts hn hm v vbox vsingle
  have eq := counts.symm.trans (vsum.trans total)
  have cnt := uniqueParts (∑ s, count s) (m*q+r) (g^2) (f^2)
    (sq_nonneg _) (by nlinarith) (sq_nonneg _) (by nlinarith) eq
  rw [cnt] at eq
  have sq : g*g = f*f := by nlinarith only [eq]
  have roots : g = f := le_antisymm ((mul_self_le_mul_self_iff hg hf).mpr sq.le)
    ((mul_self_le_mul_self_iff hf hg).mpr sq.ge)
  have integer := IntegerBalance.balance_sum marked count q r (by simpa using hr)
    (by simpa using cnt) g hg hg1.le
  rw [← cost, roots] at integer
  exact (show balancedCost q r m f ≤ GeometricCost.cost v by
    simpa [balancedCost] using integer).trans vcost

theorem cut_clipped_feasible {n m : ℕ} (l : Law ℝ n m) :
    ∃ u : Fin m → Fin n → ℝ, (∀ s i, 0 ≤ u s i ∧ u s i ≤ 1) ∧
      (∑ s, ∑ i, u s i) = l.clipped ∧ GeometricCost.cost u ≤ (n : ℝ) := by
  classical
  have nc : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  let raw (i : Fin n) (s : Fin m) := (n : ℝ)*l.w s*l.a s i*l.b s i
  have rawNon (i s) : 0 ≤ raw i s :=
    mul_nonneg (mul_nonneg (mul_nonneg nc (l.wn s)) (l.an s i)) (l.bn s i)
  choose u us ub using fun i => split_clipped (raw i) (rawNon i)
  refine ⟨fun s i => u i s, fun s i => ⟨(ub i s).1,(ub i s).2.2⟩, ?_, ?_⟩
  · rw [sum_comm]
    unfold Law.clipped Law.joint
    apply sum_congr rfl
    intro i _
    rw [us, mul_sum]
    simp only [raw, mul_assoc]
  · unfold GeometricCost.cost
    exact l.cut_budget (fun s i => √(u i s)) (fun s => √((n : ℝ)*l.w s))
      (fun _ _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (fun s => Real.sq_sqrt (mul_nonneg nc (l.wn s)))
      (fun s i => by rw [Real.sq_sqrt (ub i s).1]; exact (ub i s).2.1)

theorem cost_scale {n m : ℕ} (u : Fin m → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    GeometricCost.cost (fun s i => c*u s i) = c*GeometricCost.cost u := by
  unfold GeometricCost.cost
  simp_rw [Real.sqrt_mul hc, ← mul_sum, mul_pow, Real.sq_sqrt hc]
  exact (mul_sum _ _ _).symm

theorem clipped_le_target {n m q r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : r ≤ m)
    (f : ℝ) (hf : 0 ≤ f) (hf1 : f < 1)
    (budget : balancedCost q r m f = (n : ℝ)) (l : Law ℝ n m) :
    l.clipped ≤ ((m*q+r : ℕ) : ℝ)+f^2 := by
  let T : ℝ := ((m*q+r : ℕ) : ℝ)+f^2
  have tn : 0 ≤ T := add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_contra! h
  change T < l.clipped at h
  have positive : 0 < l.clipped := tn.trans_lt h
  let c := T/l.clipped
  have cn : 0 ≤ c := div_nonneg tn positive.le
  have c1 : c < 1 := (div_lt_iff₀ positive).mpr (by simpa using h)
  obtain ⟨u, ub, ut, uc⟩ := cut_clipped_feasible l
  have scaledBox (s i) : 0 ≤ c*u s i ∧ c*u s i ≤ 1 :=
    ⟨mul_nonneg cn (ub s i).1, (mul_le_mul c1.le (ub s i).2 (ub s i).1 zero_le_one).trans_eq (one_mul _)⟩
  have scaledTotal : (∑ s, ∑ i, c*u s i) = T := by
    simp_rw [← mul_sum, ut]
    exact div_mul_cancel₀ _ positive.ne'
  have scaledCost : GeometricCost.cost (fun s i => c*u s i) < (n : ℝ) := by
    rw [cost_scale u c cn]
    have np : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left uc cn).trans_lt
      (by simpa using mul_lt_mul_of_pos_right c1 np)
  have lo := corner_budget_lower hn hm hr f hf hf1 _ scaledBox scaledTotal
  rw [budget] at lo
  exact (not_lt_of_ge lo) scaledCost

theorem law_tv_lower {n m q r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : r ≤ m)
    (f : ℝ) (hf : 0 ≤ f) (hf1 : f < 1)
    (budget : balancedCost q r m f = (n : ℝ)) (l : Law ℝ n m) :
    1 - (((m*q+r : ℕ) : ℝ)+f^2)/(n : ℝ) ≤ l.tv := by
  have np : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := clipped_le_target hn hm hr f hf hf1 budget l
  have id : l.clipped = (n : ℝ) * ∑ i, min (1/(n : ℝ)) (l.joint i i) := by
    unfold Law.clipped
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_min_of_nonneg _ _ np.le]
    simp [np.ne']
  rw [id, mul_comm] at h
  rw [l.tv_eq_overlap hn.ne']
  exact sub_le_sub_left ((le_div_iff₀ np).mpr h) 1

end ExactTV

end ReplaySpec
