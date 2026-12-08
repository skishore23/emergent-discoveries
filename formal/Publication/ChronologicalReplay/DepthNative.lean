module

public import Publication.ChronologicalReplaySpec
public import Publication.ChronologicalReplay.AffineChart
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators
open Finset
namespace ChronologicalReplay.Depth

def emptyBits : Bits 0 ≃ Unit where
  toFun _ := Unit.unit
  invFun _ := .nil
  left_inv b := by cases b; rfl
  right_inv b := by cases b; rfl

def nextBits (n : ℕ) : Bits (n+1) ≃ Bool × Bits n where
  toFun b := match b with | .cons h t => (h,t)
  invFun b := .cons b.1 b.2
  left_inv b := by cases b; rfl
  right_inv b := by cases b; rfl

@[instance_reducible] def bitsFintype : (n : ℕ) → Fintype (Bits n)
  | 0 => Fintype.ofEquiv Unit emptyBits.symm
  | n+1 => let _ := bitsFintype n; Fintype.ofEquiv (Bool × Bits n) (nextBits n).symm

instance (n : ℕ) : Fintype (Bits n) := bitsFintype n

abbrev Suffix (n : ℕ) := Bits n × Order.Readout

theorem sum_suffix_nil (f : Suffix 0 → ℝ) :
    (∑ z, f z) = ∑ j, f (.nil,j) := by
  rw [Fintype.sum_prod_type]
  have h (b : Bits 0) : b = .nil := by cases b; rfl
  simp_rw [h]
  have : Fintype.card (Bits 0) = 1 := Fintype.card_congr emptyBits
  rw [sum_const, card_univ, this, one_nsmul]

theorem sum_suffix_cons {n : ℕ} (f : Suffix (n+1) → ℝ) :
    (∑ z, f z) = ∑ b : Bool, ∑ z : Suffix n, f (.cons b z.1,z.2) := by
  let e : Suffix (n+1) ≃ Bool × Suffix n :=
    ((nextBits n).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  calc
    ∑ z, f z = ∑ z : Bool × Suffix n, f (.cons z.1 z.2.1,z.2.2) :=
      Fintype.sum_equiv e _ _ fun z => by
        obtain ⟨bits,j⟩ := z
        cases bits
        rfl
    _ = _ := Fintype.sum_prod_type _

def falseWord : (n : ℕ) → Bits n
  | 0 => .nil
  | n+1 => .cons false (falseWord n)

theorem evolve_identity {n : ℕ} (ops : Schedule n) (p : Point) :
    evolve ops (falseWord n) p = p := by
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih => simpa [falseWord, evolve, applyMark] using ih p

noncomputable def chart : {n : ℕ} → Schedule n → Point → Suffix n → ℝ
  | _, .nil, p, z => read p z.2
  | _, .cons op ops, p, (.cons b bits,j) => chart ops (applyMark op b p) (bits,j) / 2

theorem chart_nil (p : Point) (z : Suffix 0) : chart .nil p z = read p z.2 := by
  cases z.1
  rfl

theorem chart_cons {n : ℕ} (op : Map) (ops : Schedule n) (p : Point) (b : Bool) (z : Suffix n) :
    chart (.cons op ops) p (.cons b z.1,z.2) = chart ops (applyMark op b p) z / 2 := by
  cases z
  rfl

theorem chart_formula {n : ℕ} (ops : Schedule n) (p : Point) (bits : Bits n) (j : Order.Readout) :
    chart ops p (bits,j) = read (evolve ops bits p) j / (2 : ℝ)^n := by
  induction ops generalizing p with
  | nil =>
    cases bits
    simp [chart,evolve]
  | cons op ops ih =>
    cases bits with
    | cons b bits =>
      rw [chart_cons op ops p b (bits,j), ih, div_div, pow_succ]
      rfl

theorem chart_native {n : ℕ} (ops : Schedule n) (a : ℝ) (i : Order.Input) (z : Suffix n) :
    chart ops (Order.initialPoint a i) z = 3 * nativeJoint ops a i z.1 z.2 := by
  rw [chart_formula]
  unfold nativeJoint
  have hn : (2 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

theorem chart_total {n : ℕ} (ops : Schedule n) (p : Point) : ∑ z, chart ops p z = 1 := by
  induction ops generalizing p with
  | nil =>
    rw [sum_suffix_nil]
    exact Order.read_total p
  | cons op ops ih =>
    rw [sum_suffix_cons, Fintype.sum_bool]
    simp only [chart_cons, ← sum_div, ih]
    norm_num

theorem mean_applyMark {I : Type*} [Fintype I] (op : Map) (b : Bool) (w : I → ℝ) (p : I → Point) :
    Order.meanPoint w (fun i => applyMark op b (p i)) =
      applyMark op b (Order.meanPoint w p) := by
  cases b <;> cases op <;> simp [applyMark, Order.meanPoint, Order.H, Order.A, mul_neg, sum_neg_distrib]

theorem chart_mix {n : ℕ} (ops : Schedule n) {I : Type*} [Fintype I]
    (w : I → ℝ) (p : I → Point) (hw : ∑ i, w i = 1) (z : Suffix n) :
    (∑ i, w i * chart ops (p i) z) = chart ops (Order.meanPoint w p) z := by
  induction ops generalizing p with
  | nil =>
    simp only [chart_nil]
    exact Order.mix_read w p hw z.2
  | cons op ops ih =>
    obtain ⟨bits,j⟩ := z
    cases bits with
    | cons b bits =>
      change (∑ i, w i * (chart ops (applyMark op b (p i)) (bits,j) / 2)) =
        chart ops (applyMark op b (Order.meanPoint w p)) (bits,j) / 2
      simp only [← mul_div_assoc, ← sum_div]
      rw [ih, mean_applyMark]

theorem chart_injective {n : ℕ} (ops : Schedule n) : Function.Injective (chart ops) := by
  intro p q eq
  apply Order.read_injective
  funext j
  have e := congrFun eq (falseWord n,j)
  rw [chart_formula, chart_formula, evolve_identity, evolve_identity] at e
  exact (div_left_inj₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mp e

theorem square_of_chart {n : ℕ} (ops : Schedule n) (p : Point)
    (h : ∀ z, 0 ≤ chart ops p z) : inSquare p := by
  apply Order.square_of_read
  intro j
  have e := h (falseWord n,j)
  rw [chart_formula, evolve_identity] at e
  by_contra! hn
  exact (not_lt_of_ge e) (div_neg_of_neg_of_pos hn (by positivity))

theorem chart_independent {n : ℕ} (ops : Schedule n) (a : ℝ) (ha : a ≠ 0) :
    LinearIndependent ℝ (fun i : Order.Input => chart ops (Order.initialPoint a i)) := by
  apply ChronologicalReplay.LinearRows.three_anchor_rows _ (falseWord n,0) (falseWord n,1) (falseWord n,2)
    a (1/(4*(2:ℝ)^n)) ha (by positivity)
  all_goals intro i; rw [chart_formula, evolve_identity]; fin_cases i <;>
    norm_num [Order.initialPoint, north, south, read]
  all_goals ring

noncomputable def Tail.row {n m : ℕ} (tail : Tail m n) (s : Fin m) (z : Suffix n) : ℝ :=
  tail.likelihood s z.1 z.2

theorem Tail.row_cons {n m : ℕ} (K : MarkKernel m) (tail : Tail m n)
    (s : Fin m) (b : Bool) (z : Suffix n) :
    (Tail.step K tail).row s (.cons b z.1,z.2) = ∑ t, K.joint s b t * tail.row t z := by
  cases z
  rfl

theorem Tail.row_total {n m : ℕ} (tail : Tail m n) (s : Fin m) : ∑ z, tail.row s z = 1 := by
  induction tail generalizing s with
  | last K =>
    rw [sum_suffix_nil]
    exact K.total s
  | step K tail ih =>
    rw [sum_suffix_cons]
    simp only [Tail.row_cons]
    simpa only [Order.total_mixture _ _ ih] using K.total s

theorem Tail.row_nonneg {n m : ℕ} (tail : Tail m n) (s : Fin m) (z : Suffix n) :
    0 ≤ tail.row s z := by
  induction tail generalizing s with
  | last K =>
    obtain ⟨b,j⟩ := z
    cases b
    exact K.nonneg s j
  | step K tail ih =>
    obtain ⟨b,j⟩ := z
    cases b with
    | cons head rest =>
      rw [Tail.row_cons K tail s head (rest,j)]
      exact sum_nonneg fun t _ => mul_nonneg (K.nonneg s head t) (ih t (rest,j))

end ChronologicalReplay.Depth
