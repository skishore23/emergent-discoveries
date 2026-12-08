import CanonicalExtension
import MetricSpec

namespace SpectralAccumulation

open AsymptoticSpectrumDistance AsymptoticSpectrumGraphs SimpleGraph

private theorem bitAssignmentCount {N : ℕ} (i j : Fin N) (distinct : i ≠ j) :
    (∑ f : Fin N → Bool, if f i = true ∧ f j = false then (1 : ℝ) else 0) =
      (Fintype.card (Fin N → Bool) : ℝ) / 4 := by
  classical
  let count (a b : Bool) : ℝ := ∑ f : Fin N → Bool, if f i = a ∧ f j = b then (1 : ℝ) else 0
  have same (a b : Bool) : count a b = count true false := by
    let turn (f : Fin N → Bool) (k : Fin N) :=
      if (k = i ∧ a = false) ∨ (k = j ∧ b = true) then !f k else f k
    have inverse (f : Fin N → Bool) : turn (turn f) = f := by
      funext k
      simp only [turn]
      split_ifs <;> simp
    let flip : (Fin N → Bool) ≃ (Fin N → Bool) := ⟨turn, turn, inverse, inverse⟩
    change (∑ f : Fin N → Bool, if f i = a ∧ f j = b then (1 : ℝ) else 0) = _
    rw [← Equiv.sum_comp flip (fun f => if f i = a ∧ f j = b then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro f _
    cases a <;> cases b <;> cases hi : f i <;> cases hj : f j <;>
      simp [flip, turn, hi, hj, distinct, distinct.symm]
  have all : count true true + count true false + count false true + count false false =
      (Fintype.card (Fin N → Bool) : ℝ) := by
    simp only [count, ← Finset.sum_add_distrib]
    calc _ = ∑ _f : Fin N → Bool, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro f _
          cases f i <;> cases f j <;> simp
      _ = _ := by simp
  rw [same true true, same false true, same false false] at all
  change count true false = _
  linarith

/-- Each finite induced subgraph has fractional clique cover at most four. -/
theorem shiftFiniteBound (m : ℕ) (s : Finset (shiftConfusability m).V) :
    fracCover (finiteRestriction (shiftConfusability m) s) ≤ 4 := by
  classical
  let G := finiteRestriction (shiftConfusability m) s
  let endpoint1 (v : G.V) := v.val.2.val.1
  let endpoint2 (v : G.V) := v.val.2.val.2
  let bound := (Finset.univ : Finset G.V).sup endpoint2
  let N := bound + 1
  have upper (v : G.V) : endpoint2 v < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := endpoint2) (Finset.mem_univ v))
  have ordered (v : G.V) : endpoint1 v < endpoint2 v := v.val.2.property
  let i (v : G.V) : Fin N := ⟨endpoint1 v, (ordered v).trans (upper v)⟩
  let j (v : G.V) : Fin N := ⟨endpoint2 v, upper v⟩
  let cut (f : Fin N → Bool) : Finset G.V :=
    Finset.univ.filter (fun v => f (i v) = true ∧ f (j v) = false)
  have clique (f : Fin N → Bool) : G.graph.IsClique (cut f) := by
    intro u hu v hv distinct
    have a := (Finset.mem_filter.mp hu).2
    have b := (Finset.mem_filter.mp hv).2
    change u.val ≠ v.val ∧ ¬(distinguishability m).Adj u.val v.val
    refine ⟨fun eq => distinct (Subtype.ext eq), ?_⟩
    rintro ⟨_, forward | backward⟩
    · have equal : j u = i v := Fin.ext forward
      rw [equal, b.1] at a
      exact Bool.noConfusion a.2
    · have equal : j v = i u := Fin.ext backward
      rw [equal, a.1] at b
      exact Bool.noConfusion b.2
  change fractionalCliqueCoverNumber G.graph ≤ 4
  rw [lp_duality]
  haveI := FractionalIndependentSet.exists_zero G.graph
  apply ciSup_le
  intro p
  let M : ℝ := Fintype.card (Fin N → Bool)
  have pos : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => true⟩)
  have total : (∑ f : Fin N → Bool, (cut f).sum p.weights) = (M / 4) * p.totalWeight := by
    unfold FractionalIndependentSet.totalWeight
    simp only [cut, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have two := bitAssignmentCount (i v) (j v) (fun eq => (ordered v).ne (congrArg Fin.val eq))
    change _ = (M / 4) * p.weights v
    rw [← two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp
  have budget : (∑ f : Fin N → Bool, (cut f).sum p.weights) ≤ M := by
    calc _ ≤ ∑ _f : Fin N → Bool, (1 : ℝ) := Finset.sum_le_sum fun f _ => p.clique_bound _ (clique f)
      _ = _ := by simp [M]
  rw [total] at budget
  by_contra! greater
  have impossible := mul_lt_mul_of_pos_left greater (div_pos pos (by norm_num : (0 : ℝ) < 4))
  linarith

end SpectralAccumulation

#print axioms SpectralAccumulation.shiftFiniteBound
