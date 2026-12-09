import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace RelabeledInverse

open scoped BigOperators

/-- The generating function for the number of exact matches in a fixed
    set of coordinates of a uniform pentagon word. -/
theorem matching_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Finset ι) (a : ι → ZMod 5) (t : ℚ) :
    (∑ w : ι → ZMod 5, t ^ (p.filter fun i => w i = a i).card) =
      5 ^ Fintype.card ι * ((4 + t) / 5) ^ p.card := by
  have hprod (w : ι → ZMod 5) :
      t ^ (p.filter fun i => w i = a i).card =
        ∏ i, if i ∈ p ∧ w i = a i then t else 1 := by
    have hfilter : (Finset.univ.filter fun i => i ∈ p ∧ w i = a i) =
        p.filter (fun i => w i = a i) := by
      ext i
      simp
    rw [← Finset.prod_filter, hfilter, Finset.prod_const]
  simp only [hprod]
  rw [← Fintype.prod_sum (κ := fun _ : ι => ZMod 5)
    (fun i z => if i ∈ p ∧ z = a i then t else 1)]
  have hlocal (i : ι) :
      (∑ z : ZMod 5, if i ∈ p ∧ z = a i then t else 1) =
        5 * (if i ∈ p then (4 + t) / 5 else 1) := by
    by_cases hi : i ∈ p
    · simp only [hi, true_and, ite_true]
      have he (z : ZMod 5) :
          (if z = a i then t else (1 : ℚ)) = 1 + (if z = a i then t - 1 else 0) := by
        split <;> ring
      simp_rw [he, Finset.sum_add_distrib]
      norm_num [ZMod.card]
      ring
    · simp [hi, ZMod.card]
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Finset.prod_filter]
  have hfilter : (Finset.univ.filter fun i => i ∈ p) = p := by
    ext i
    simp
  rw [hfilter, Finset.prod_const]

/-- Adaptive second pivots give the nested two-stage thinning law.
    The pivot set can depend arbitrarily on the first word, subject to
    its size equaling the first match count. -/
theorem twoStageMatchingSum {k : ℕ} (a b : Fin k → ZMod 5)
    (p : (Fin k → ZMod 5) → Finset (Fin k))
    (hp : ∀ u, (p u).card = (Finset.univ.filter fun i => u i = a i).card)
    (t : ℚ) :
    (∑ u : Fin k → ZMod 5, ∑ v : Fin k → ZMod 5,
        t ^ ((p u).filter fun i => v i = b i).card) =
      5 ^ (2 * k) * ((24 + t) / 25) ^ k := by
  simp only [matching_sum, Fintype.card_fin, hp]
  rw [← Finset.mul_sum, matching_sum]
  simp only [Fintype.card_fin, Finset.card_univ]
  rw [two_mul, pow_add]
  have ht : (4 + (4 + t) / 5) / 5 = (24 + t) / 25 := by ring
  rw [ht, mul_assoc]

theorem twoStagePentagonMoment {k : ℕ} (a b : Fin k → ZMod 5)
    (p : (Fin k → ZMod 5) → Finset (Fin k))
    (hp : ∀ u, (p u).card = (Finset.univ.filter fun i => u i = a i).card) :
    (∑ u : Fin k → ZMod 5, ∑ v : Fin k → ZMod 5,
        (7 / 8 : ℚ) ^ ((p u).filter fun i => v i = b i).card) /
        5 ^ (2 * k) = (199 / 200 : ℚ) ^ k := by
  rw [twoStageMatchingSum a b p hp]
  norm_num

end RelabeledInverse
