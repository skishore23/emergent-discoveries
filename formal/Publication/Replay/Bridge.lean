module

public import Publication.Replay.Corner
public import Publication.Replay.Lemmas
public import Publication.Replay.IntegerBalance

@[expose] public section

namespace ReplaySpec

open scoped BigOperators
open Finset

namespace ExactTV

private theorem cornerAtom {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (u : Fin m → Fin n → ℝ) (box : ∀ s i, 0 ≤ u s i ∧ u s i ≤ 1)
    (single : ∀ p q : Fin m × Fin n, 0 < u p.1 p.2 → u p.1 p.2 < 1 →
      0 < u q.1 q.2 → u q.1 q.2 < 1 → p = q) :
    ∃ (p : Fin m × Fin n) (t : ℝ), 0 ≤ t ∧ t < 1 ∧
      ∀ s i, u s i = (if u s i = 1 then 1 else 0) + (if (s,i) = p then t else 0) := by
  classical
  by_cases he : ∃ p : Fin m × Fin n, 0 < u p.1 p.2 ∧ u p.1 p.2 < 1
  · obtain ⟨p, hp, hp'⟩ := he
    refine ⟨p, u p.1 p.2, hp.le, hp', ?_⟩
    intro s i
    by_cases h : (s,i) = p
    · have hb : u s i < 1 := by simpa [← h] using hp'
      have hval : u p.1 p.2 = u s i := by rw [← h]
      simp [h, ne_of_lt hb, hval]
    · have bounds := box s i
      by_cases hz : u s i = 0
      · simp [hz, h]
      · have h1 : u s i = 1 := by
          by_contra! hneq
          exact h (single _ _ (lt_of_le_of_ne bounds.1 (Ne.symm hz))
            (lt_of_le_of_ne bounds.2 hneq) hp hp')
        simp [h1, h]
  · refine ⟨(⟨0,hm⟩,⟨0,hn⟩), 0, le_rfl, zero_lt_one, ?_⟩
    intro s i
    have bounds := box s i
    by_cases hz : u s i = 0
    · simp [hz]
    · have h1 : u s i = 1 := by
        by_contra! hneq
        exact he ⟨(s,i), lt_of_le_of_ne bounds.1 (Ne.symm hz),
          lt_of_le_of_ne bounds.2 hneq⟩
      simp [h1]

theorem corner_counts {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (u : Fin m → Fin n → ℝ) (box : ∀ s i, 0 ≤ u s i ∧ u s i ≤ 1)
    (single : ∀ p q : Fin m × Fin n, 0 < u p.1 p.2 → u p.1 p.2 < 1 →
      0 < u q.1 q.2 → u q.1 q.2 < 1 → p = q) :
    ∃ (marked : Fin m) (count : Fin m → ℕ) (root : ℝ), 0 ≤ root ∧ root < 1 ∧
      (∑ s, ∑ i, u s i) = (↑(∑ s, count s) : ℝ)+root^2 ∧
      GeometricCost.cost u = (∑ s, (count s : ℝ)^2)+2*(count marked : ℝ)*root+root^2 := by
  classical
  obtain ⟨p,t,ht,ht',eq⟩ := cornerAtom hn hm u box single
  let count (s : Fin m) := (univ.filter fun i => u s i = 1).card
  have ind (s : Fin m) : (∑ i : Fin n, if u s i = 1 then (1 : ℝ) else 0) = count s := by
    simp [count]
  have point (s : Fin m) (a : ℝ) :
      (∑ i : Fin n, if (s,i) = p then a else 0) = if s = p.1 then a else 0 := by
    rcases p with ⟨ps,pi⟩
    by_cases h : s = ps <;> simp [Prod.mk.injEq, h]
  have row (s : Fin m) : (∑ i, u s i) = (count s : ℝ)+(if s = p.1 then t else 0) := by
    calc
      _ = ∑ i, ((if u s i = 1 then 1 else 0) + (if (s,i) = p then t else 0)) :=
        sum_congr rfl (fun i _ => eq s i)
      _ = _ := by rw [sum_add_distrib, ind, point]
  have rootAtom (s : Fin m) (i : Fin n) :
      √(u s i) = (if u s i = 1 then 1 else 0) + (if (s,i) = p then √t else 0) := by
    have e := eq s i
    by_cases h : u s i = 1 <;> by_cases hp : (s,i) = p
    · simp [h,hp] at e
      simp [h,hp,e]
    · simp [h,hp]
    · simp [h,hp] at e ⊢
      exact congrArg Real.sqrt e
    · simp [h,hp] at e ⊢
      simp [e]
  have rowRoot (s : Fin m) :
      (∑ i, √(u s i)) = (count s : ℝ)+(if s = p.1 then √t else 0) := by
    simp_rw [rootAtom, sum_add_distrib, ind, point]
  have extSq (s : Fin m) :
      ((count s : ℝ)+(if s = p.1 then √t else 0))^2 =
        (count s : ℝ)^2 + (if s = p.1 then 2*(count p.1 : ℝ)*√t+(√t)^2 else 0) := by
    by_cases e : s = p.1
    · simp [e]
      ring
    · simp [e]
  refine ⟨p.1,count,√t,Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht'), ?_, ?_⟩
  · simp_rw [row, sum_add_distrib, Real.sq_sqrt ht]
    simp
  · unfold GeometricCost.cost
    simp_rw [rowRoot, extSq, sum_add_distrib]
    simp
    ring

end ExactTV

end ReplaySpec
