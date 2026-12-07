module

public import Publication.Replay.NormalizedLift
public import Publication.Replay.Lemmas
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Embedding

@[expose] public section

namespace ReplaySpec

open scoped BigOperators
open Finset

namespace Attainment

abbrev Labels (m q r : ℕ) (f : ℝ) :=
  Sum (Fin m × Fin q) (Sum (Fin r) (Fin (if f = 0 then 0 else 1)))

def owner {m q r : ℕ} {f : ℝ} (hr : r < m) : Labels m q r f → Fin m
  | .inl p => p.1
  | .inr (.inl j) => ⟨j.val, j.isLt.trans hr⟩
  | .inr (.inr _) => ⟨r, hr⟩

def amplitude {m q r : ℕ} {f : ℝ} : Labels m q r f → ℝ
  | .inr (.inr _) => f
  | _ => 1

def raw {m q r : ℕ} {f : ℝ} (hr : r < m) (s : Fin m) (j : Labels m q r f) : ℝ :=
  if owner hr j = s then amplitude j else 0

theorem label_capacity {n m q r : ℕ} {f : ℝ} (hr : r < m) (hf : 0 ≤ f)
    (budget : balancedCost q r m f = (n : ℝ)) :
    Fintype.card (Labels m q r f) ≤ n := by
  have mq : (m : ℝ) = ((m-r : ℕ) : ℝ) + (r : ℝ) := by rw [Nat.cast_sub hr.le]; ring
  have sq (k : ℕ) : (k : ℝ) ≤ (k : ℝ)^2 := by
    cases k with
    | zero => norm_num
    | succ j =>
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      push_cast
      nlinarith [sq_nonneg (j : ℝ)]
  have lo1 := mul_le_mul_of_nonneg_left (sq q) (Nat.cast_nonneg (m-r) : (0 : ℝ) ≤ _)
  have lo2 := mul_le_mul_of_nonneg_left (sq (q+1)) (Nat.cast_nonneg r : (0 : ℝ) ≤ _)
  push_cast at lo2
  have add : 0 ≤ 2*(q : ℝ)*f := mul_nonneg (by positivity) hf
  have low : ((m*q+r : ℕ) : ℝ)+f^2 ≤ (n : ℝ) := by
    rw [← budget]
    unfold balancedCost
    push_cast
    rw [mq]
    linarith only [lo1,lo2,add]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  split_ifs with h
  · have hle : ((m*q+r : ℕ) : ℝ) ≤ (n : ℝ) := by linarith [sq_nonneg f]
    have hn : m*q+r ≤ n := by exact_mod_cast hle
    omega
  · have hlt : ((m*q+r : ℕ) : ℝ) < (n : ℝ) := by nlinarith [sq_pos_of_ne_zero h]
    have hn : m*q+r < n := by exact_mod_cast hlt
    omega

private theorem extra_sum {m r : ℕ} (s : Fin m) :
    (∑ j : Fin r, if j.val = s.val then (1 : ℝ) else 0) = if s.val < r then 1 else 0 := by
  by_cases h : s.val < r
  · let x : Fin r := ⟨s.val,h⟩
    have iff' (j : Fin r) : j.val = s.val ↔ j = x :=
      ⟨fun e => Fin.ext (show j.val = x.val from e), fun e => congrArg Fin.val e⟩
    simp [iff',h]
  · have ne (j : Fin r) : j.val ≠ s.val := fun eq => h (eq ▸ j.isLt)
    simp [ne,h]

theorem raw_row {m q r : ℕ} {f : ℝ} (hr : r < m) (s : Fin m) :
    (∑ j : Labels m q r f, raw hr s j) =
      (q : ℝ)+(if s.val < r then 1 else 0)+(if s.val = r then f else 0) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, raw, owner, amplitude, Fin.ext_iff]
  have base (i : Fin m) : (∑ _ : Fin q, if i.val = s.val then (1 : ℝ) else 0) =
      if i = s then (q : ℝ) else 0 := by
    by_cases h : i = s
    · simp [h]
    · have hn : i.val ≠ s.val := fun e => h (Fin.ext e)
      simp [h,hn]
  simp only [base, sum_ite_eq', mem_univ, ite_true]
  rw [extra_sum s]
  by_cases h : f = 0 <;> simp [h, eq_comm, add_assoc]

theorem raw_squares {m q r : ℕ} {f : ℝ} (hr : r < m) :
    (∑ s : Fin m, ∑ j : Labels m q r f, (raw hr s j)^2) =
      ((m*q+r : ℕ) : ℝ) + f^2 := by
  rw [sum_comm]
  have col (j : Labels m q r f) : (∑ s : Fin m, (raw hr s j)^2) = (amplitude j)^2 := by
    simp [raw, apply_ite (fun x : ℝ => x^2)]
  simp only [col, Fintype.sum_sum_type, amplitude, one_pow,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  by_cases h : f = 0 <;> simp [h, mul_comm, add_assoc]

theorem raw_budget {m q r : ℕ} {f : ℝ} (hr : r < m) :
    (∑ s : Fin m, (∑ j : Labels m q r f, raw hr s j)^2) = balancedCost q r m f := by
  have sq (s : Fin m) :
      ((q : ℝ)+(if s.val < r then 1 else 0)+(if s.val = r then f else 0))^2 =
        (q : ℝ)^2 + (if s.val < r then 2*(q : ℝ)+1 else 0) +
          (if s.val = r then 2*(q : ℝ)*f+f^2 else 0) := by
    by_cases h : s.val < r
    · have ne : s.val ≠ r := Nat.ne_of_lt h
      simp [h,ne]
      ring
    · by_cases e : s.val = r
      · simp [e]
        ring
      · simp [h,e]
  have less (a : ℝ) : (∑ s : Fin m, if s.val < r then a else 0) = (r : ℝ)*a := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Fin.card_filter_val_lt, min_eq_right hr.le]
  have equal (a : ℝ) : (∑ s : Fin m, if s.val = r then a else 0) = a := by
    let t : Fin m := ⟨r,hr⟩
    have iff' (s : Fin m) : s.val = r ↔ s = t :=
      ⟨fun e => Fin.ext (show s.val = t.val from e), fun e => congrArg Fin.val e⟩
    simp [iff']
  simp only [raw_row hr, sq, sum_add_distrib, less, equal, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold balancedCost
  rw [Nat.cast_sub hr.le]
  ring

noncomputable def extend {A : Type*} [Fintype A] {n : ℕ} (e : A ↪ Fin n)
    (a : A → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if e j = i then a j else 0

theorem extend_sum {A : Type*} [Fintype A] {n : ℕ} (e : A ↪ Fin n) (a : A → ℝ) :
    (∑ i, extend e a i) = ∑ j, a j := by
  unfold extend
  rw [sum_comm]
  simp

theorem extend_at {A : Type*} [Fintype A] {n : ℕ} (e : A ↪ Fin n) (a : A → ℝ) (j : A) :
    extend e a (e j) = a j := by
  classical
  simp [extend, e.injective.eq_iff]

theorem extend_off {A : Type*} [Fintype A] {n : ℕ} (e : A ↪ Fin n) (a : A → ℝ)
    (i : Fin n) (hi : ¬∃ j, e j = i) : extend e a i = 0 := by
  have h (j : A) : e j ≠ i := fun he => hi ⟨j,he⟩
  simp [extend,h]

theorem extend_squared {A : Type*} [Fintype A] {n : ℕ} (e : A ↪ Fin n)
    (a : A → ℝ) (i : Fin n) : (extend e a i)^2 = extend e (fun j => (a j)^2) i := by
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    simp [extend_at]
  · rw [extend_off e a i h, extend_off e _ i h, zero_pow (by decide : 2 ≠ 0)]

theorem roots_exist {n m q r : ℕ} {f : ℝ} (hr : r < m) (hf : 0 ≤ f) (hf1 : f < 1)
    (budget : balancedCost q r m f = (n : ℝ)) :
    ∃ root : Fin m → Fin n → ℝ,
      (∀ s i, 0 ≤ root s i) ∧ (∀ s i, root s i ≤ 1) ∧
      (∀ i s t, root s i ≠ 0 → root t i ≠ 0 → s = t) ∧
      (∀ s, NormalizedLift.rowSum root s =
        (q : ℝ)+(if s.val < r then 1 else 0)+(if s.val = r then f else 0)) ∧
      (∑ s, (NormalizedLift.rowSum root s)^2) = (n : ℝ) ∧
      (∑ s, ∑ i, (root s i)^2) = ((m*q+r : ℕ) : ℝ)+f^2 := by
  classical
  let e : Labels m q r f ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (label_capacity hr hf budget))
  let root (s : Fin m) := extend e (raw hr s)
  have box (s : Fin m) (i : Fin n) : 0 ≤ root s i ∧ root s i ≤ 1 := by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [show root s (e j) = raw hr s j from extend_at e _ j]
      have amp : 0 ≤ amplitude j ∧ amplitude j ≤ 1 := by
        rcases j with p | (j | k) <;> simp [amplitude,hf,hf1.le]
      by_cases he : owner hr j = s <;> simp [raw,he,amp.1,amp.2]
    · rw [show root s i = 0 from extend_off e _ i h]
      exact ⟨le_rfl,zero_le_one⟩
  refine ⟨root,fun s i => (box s i).1,fun s i => (box s i).2,?_,?_,?_,?_⟩
  · intro i s t hs ht
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      change extend e (raw hr s) (e j) ≠ 0 at hs
      change extend e (raw hr t) (e j) ≠ 0 at ht
      rw [extend_at] at hs ht
      have own (z) (hz : raw hr z j ≠ 0) : owner hr j = z := by
        by_contra hn
        simp [raw,hn] at hz
      exact (own s hs).symm.trans (own t ht)
    · exact (hs (extend_off e _ i h)).elim
  · intro s
    unfold NormalizedLift.rowSum root
    rw [extend_sum]
    exact raw_row hr s
  · unfold NormalizedLift.rowSum root
    simp_rw [extend_sum]
    exact (raw_budget hr).trans budget
  · unfold root
    simp_rw [extend_squared, extend_sum]
    exact raw_squares hr

theorem law_tv_attains {n m q r : ℕ} {f : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (hr : r < m) (hf : 0 ≤ f) (hf1 : f < 1)
    (budget : balancedCost q r m f = (n : ℝ)) :
    ∃ l : Law ℝ n m, l.tv = 1 - (((m*q+r : ℕ) : ℝ)+f^2)/(n : ℝ) := by
  have hn := hm.trans_le hmn
  obtain ⟨root,nonneg,upper,disj,_,rs,ss⟩ := roots_exist hr hf hf1 budget
  let l := NormalizedLift.law root hn nonneg rs
  have clip : l.clipped = ((m*q+r : ℕ) : ℝ)+f^2 :=
    (NormalizedLift.clipped_eq root hn nonneg upper disj rs).trans ss
  have np : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have relation : l.clipped = (n : ℝ)*∑ i, min (1/(n : ℝ)) (l.joint i i) := by
    unfold Law.clipped
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_min_of_nonneg _ _ np.le]
    simp [np.ne']
  refine ⟨l,?_⟩
  rw [l.tv_eq_overlap hn.ne', ← clip, relation]
  congr 1
  rw [mul_comm, mul_div_cancel_right₀ _ np.ne']

end Attainment

end ReplaySpec
