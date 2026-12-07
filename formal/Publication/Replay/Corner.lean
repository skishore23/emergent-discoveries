module

public import Publication.Replay.GeometricCost
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ReplaySpec

open scoped BigOperators
open Finset

namespace Corner

variable {A : Type*} [Fintype A] [DecidableEq A]

def InBox (u : A → ℝ) : Prop := ∀ i, 0 ≤ u i ∧ u i ≤ 1

noncomputable def fractions (u : A → ℝ) : Finset A := by
  classical
  exact univ.filter (fun i => 0 < u i ∧ u i < 1)

omit [DecidableEq A] in
theorem mem_fractions (u : A → ℝ) (i : A) :
    i ∈ fractions u ↔ 0 < u i ∧ u i < 1 := by simp [fractions]

def step (u : A → ℝ) (i j : A) (d : ℝ) (k : A) : ℝ :=
  u k + (if k = i then d else 0) - (if k = j then d else 0)

theorem step_sum (u : A → ℝ) (i j : A) (d : ℝ) :
    ∑ k, step u i j d k = ∑ k, u k := by
  simp [step, sum_add_distrib, sum_sub_distrib]

private theorem shrink (u v : A → ℝ) (i j : A)
    (hi : i ∈ fractions u) (hj : j ∈ fractions u)
    (unchanged : ∀ k, k ≠ i → k ≠ j → v k = u k)
    (lost : i ∉ fractions v ∨ j ∉ fractions v) :
    (fractions v).card < (fractions u).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    by_cases hki : k = i
    · simpa [hki] using hi
    by_cases hkj : k = j
    · simpa [hkj] using hj
    simpa only [mem_fractions, unchanged k hki hkj] using (mem_fractions v k).mp hk
  · intro eq
    rcases lost with gone | gone
    · exact gone (eq ▸ hi)
    · exact gone (eq ▸ hj)

theorem pivot (cost : (A → ℝ) → ℝ)
    (conc : ∀ x y : A → ℝ, InBox x → InBox y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t*cost x+(1-t)*cost y ≤ cost (fun k => t*x k+(1-t)*y k))
    (u : A → ℝ) (box : InBox u) (i j : A) (ne : i ≠ j)
    (hi : i ∈ fractions u) (hj : j ∈ fractions u) :
    ∃ v, InBox v ∧ (∑ k, v k) = ∑ k, u k ∧ cost v ≤ cost u ∧
      (fractions v).card < (fractions u).card := by
  obtain ⟨hi0,hi1⟩ := (mem_fractions u i).mp hi
  obtain ⟨hj0,hj1⟩ := (mem_fractions u j).mp hj
  let p := min (1-u i) (u j)
  let q := min (u i) (1-u j)
  have pp : 0 < p := lt_min (by linarith) hj0
  have qp : 0 < q := lt_min hi0 (by linarith)
  let x := step u i j p
  let y := step u i j (-q)
  have xi : x i = u i+p := by simp [x, step, ne]
  have xj : x j = u j-p := by simp [x, step, ne.symm]
  have yi : y i = u i-q := by simp [y, step, ne, sub_eq_add_neg]
  have yj : y j = u j+q := by simp [y, step, ne.symm]
  have xu : ∀ k, k ≠ i → k ≠ j → x k = u k := by
    intro k hki hkj
    simp [x, step, hki, hkj]
  have yu : ∀ k, k ≠ i → k ≠ j → y k = u k := by
    intro k hki hkj
    simp [y, step, hki, hkj]
  have pl : p ≤ 1-u i := min_le_left _ _
  have pr : p ≤ u j := min_le_right _ _
  have ql : q ≤ u i := min_le_left _ _
  have qr : q ≤ 1-u j := min_le_right _ _
  have xb : InBox x := by
    intro k
    by_cases hki : k = i
    · subst k
      rw [xi]
      constructor <;> linarith
    by_cases hkj : k = j
    · subst k
      rw [xj]
      constructor <;> linarith
    rw [xu k hki hkj]
    exact box k
  have yb : InBox y := by
    intro k
    by_cases hki : k = i
    · subst k
      rw [yi]
      constructor <;> linarith
    by_cases hkj : k = j
    · subst k
      rw [yj]
      constructor <;> linarith
    rw [yu k hki hkj]
    exact box k
  have xlost : i ∉ fractions x ∨ j ∉ fractions x := by
    simp only [mem_fractions, xi, xj]
    rcases le_total (1-u i) (u j) with h | h
    · left
      simp only [p, min_eq_left h]
      intro hf
      linarith [hf.2]
    · right
      simp [p, min_eq_right h]
  have ylost : i ∉ fractions y ∨ j ∉ fractions y := by
    simp only [mem_fractions, yi, yj]
    rcases le_total (u i) (1-u j) with h | h
    · left
      simp [q, min_eq_left h]
    · right
      simp only [q, min_eq_right h]
      intro hf
      linarith [hf.2]
  let t := q/(p+q)
  have hpq : 0 < p+q := add_pos pp qp
  have t0 : 0 ≤ t := div_nonneg qp.le hpq.le
  have t1 : t ≤ 1 := (div_le_iff₀ hpq).mpr (by linarith)
  have eqt : t*(p+q) = q := div_mul_cancel₀ _ hpq.ne'
  have mix : (fun k => t*x k+(1-t)*y k) = u := by
    funext k
    by_cases hki : k = i
    · subst k
      rw [xi, yi]
      nlinarith only [eqt]
    by_cases hkj : k = j
    · subst k
      rw [xj, yj]
      nlinarith only [eqt]
    rw [xu k hki hkj, yu k hki hkj]
    ring
  have c := conc x y xb yb t t0 t1
  rw [mix] at c
  by_cases cx : cost x ≤ cost u
  · exact ⟨x, xb, step_sum u i j p, cx, shrink u x i j hi hj xu xlost⟩
  · have cy : cost y ≤ cost u := by
      by_contra! h
      have hx : 0 < cost x-cost u := sub_pos.mpr (lt_of_not_ge cx)
      have hy : 0 < cost y-cost u := sub_pos.mpr h
      have he : 0 < t*(cost x-cost u)+(1-t)*(cost y-cost u) := by
        rcases eq_or_lt_of_le t0 with hz | hp
        · rw [← hz]
          simpa using hy
        · exact add_pos_of_pos_of_nonneg (mul_pos hp hx)
            (mul_nonneg (sub_nonneg.mpr t1) hy.le)
      linarith
    exact ⟨y, yb, step_sum u i j (-q), cy, shrink u y i j hi hj yu ylost⟩

theorem reduce_to_corner (cost : (A → ℝ) → ℝ)
    (conc : ∀ x y : A → ℝ, InBox x → InBox y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t*cost x+(1-t)*cost y ≤ cost (fun k => t*x k+(1-t)*y k))
    (u : A → ℝ) (box : InBox u) :
    ∃ v, InBox v ∧ (∑ k, v k) = ∑ k, u k ∧ cost v ≤ cost u ∧
      (fractions v).card ≤ 1 := by
  suffices h : ∀ n : ℕ, ∀ w : A → ℝ, InBox w → (fractions w).card = n →
      ∃ v, InBox v ∧ (∑ k, v k) = ∑ k, w k ∧ cost v ≤ cost w ∧
        (fractions v).card ≤ 1 by
    exact h _ u box rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w wb count
    by_cases small : (fractions w).card ≤ 1
    · exact ⟨w, wb, rfl, le_rfl, small⟩
    · obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp (by omega : 1 < (fractions w).card)
      obtain ⟨v, vb, sumv, cv, decrease⟩ := pivot cost conc w wb i j ne hi hj
      obtain ⟨z, zb, sumz, cz, done⟩ := ih _ (count ▸ decrease) v vb rfl
      exact ⟨z, zb, sumz.trans sumv, cz.trans cv, done⟩

theorem clipped_root_corner {S I : Type*} [Fintype S] [Fintype I]
    (u : S → I → ℝ) (box : ∀ s i, 0 ≤ u s i ∧ u s i ≤ 1) :
    ∃ v : S → I → ℝ, (∀ s i, 0 ≤ v s i ∧ v s i ≤ 1) ∧
      (∑ k : S × I, v k.1 k.2) = (∑ k : S × I, u k.1 k.2) ∧
      GeometricCost.cost v ≤ GeometricCost.cost u ∧
      (∀ p q : S × I, 0 < v p.1 p.2 → v p.1 p.2 < 1 →
        0 < v q.1 q.2 → v q.1 q.2 < 1 → p = q) := by
  classical
  let C (w : S × I → ℝ) := GeometricCost.cost (fun s i => w (s,i))
  have conc (x y : S × I → ℝ) (xb : InBox x) (yb : InBox y)
      (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      t*C x+(1-t)*C y ≤ C (fun k => t*x k+(1-t)*y k) :=
    GeometricCost.cost_concave _ _ (fun s i => (xb (s,i)).1) (fun s i => (yb (s,i)).1) t ht ht'
  obtain ⟨w, wb, ws, wc, wn⟩ :=
    reduce_to_corner C conc (fun k => u k.1 k.2) (fun k => box k.1 k.2)
  refine ⟨fun s i => w (s,i), fun s i => wb (s,i), ?_, wc, ?_⟩
  · simpa using ws
  · intro p q hp hp' hq hq'
    exact card_le_one.mp wn p ((mem_fractions w p).mpr ⟨hp,hp'⟩)
      q ((mem_fractions w q).mpr ⟨hq,hq'⟩)


end Corner

end ReplaySpec
