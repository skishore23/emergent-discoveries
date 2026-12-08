module

public import Publication.ChronologicalReplay.DepthNative
public import Publication.ChronologicalReplay.Faces

@[expose] public section

open scoped BigOperators
open Finset
namespace ChronologicalReplay.Depth

def Anchored {n m : ℕ} (ops : Schedule n) (a : ℝ) (tail : Tail m n) : Prop :=
  ∃ w : Order.Input → Fin m → ℝ, (∀ i s, 0 ≤ w i s) ∧
    ∀ i z, (∑ s, w i s * tail.row s z) = chart ops (Order.initialPoint a i) z

theorem anchors_of_realization {n m : ℕ} (ops : Schedule n) (a : ℝ) (G : Generator m n)
    (realizes : ∀ i b j, G.joint i b j = nativeJoint ops a i b j) : Anchored ops a G.tail := by
  refine ⟨fun i s => 3 * (G.first.mass s * G.first.emit s i), ?_, ?_⟩
  · intro i s
    exact mul_nonneg (by norm_num) (mul_nonneg (G.first.mass_nonneg s) (G.first.emit_nonneg s i))
  · intro i z
    rw [chart_native, ← realizes]
    unfold Generator.joint Tail.row
    simp_rw [mul_sum, mul_assoc]

theorem at_least_three {n m : ℕ} (ops : Schedule n) (a : ℝ) (ha : a ≠ 0) (tail : Tail m n)
    (anch : Anchored ops a tail) : 3 ≤ m := by
  obtain ⟨w,_,f⟩ := anch
  have mix (i : Order.Input) : ∃ c : Fin m → ℝ, (∑ k, c k • tail.row k) = chart ops (Order.initialPoint a i) := by
    refine ⟨w i, ?_⟩
    funext z
    simpa using f i z
  simpa using ChronologicalReplay.LinearRows.card_le_of_row_mixing _ tail.row (chart_independent ops a ha) mix

theorem anchors_after_identity {n m : ℕ} (op : Map) (ops : Schedule n) (a : ℝ)
    (K : MarkKernel m) (tail : Tail m n) (anch : Anchored (.cons op ops) a (.step K tail)) :
    Anchored ops a tail := by
  obtain ⟨w,hn,h⟩ := anch
  refine ⟨fun i t => 2 * ∑ s, w i s * K.joint s false t, ?_, ?_⟩
  · exact fun i t => mul_nonneg (by norm_num) (sum_nonneg fun s _ => mul_nonneg (hn i s) (K.nonneg s false t))
  · intro i z
    have e := h i (.cons false z.1,z.2)
    simp only [Tail.row_cons, chart_cons, applyMark, Bool.false_eq_true, ite_false] at e
    simp_rw [mul_sum] at e
    rw [sum_comm] at e
    have sumInside (t : Fin m) :
        (∑ s, w i s * (K.joint s false t * tail.row t z)) =
          (∑ s, w i s * K.joint s false t) * tail.row t z := by
      simp only [sum_mul, mul_assoc]
    simp_rw [sumInside] at e
    simp_rw [mul_assoc, ← mul_sum]
    linarith

private theorem hull_from_chart {n : ℕ} (ops : Schedule n) (V : Fin 3 → Point)
    (p : Point) (w : Fin 3 → ℝ) (hn : ∀ k, 0 ≤ w k)
    (eq : ∀ z, ∑ k, w k * chart ops (V k) z = chart ops p z) : Order.InHull V p := by
  have total := ChronologicalReplay.LinearRows.normalized_coefficients w (fun k => chart ops (V k)) (chart ops p)
    (fun k => chart_total ops (V k)) (chart_total ops p) eq
  have points : Order.meanPoint w V = p := by
    apply chart_injective ops
    funext z
    exact (chart_mix ops w V total z).symm.trans (eq z)
  exact ⟨w,hn,total,congrArg Prod.fst points,congrArg Prod.snd points⟩

theorem chart_at_cut {n : ℕ} (ops : Schedule n) (a : ℝ) (ha : a ≠ 0) (tail : Tail 3 n)
    (h : Anchored ops a tail) :
    ∃ V : Fin 3 → Point, (∀ s, tail.row s = chart ops (V s)) ∧
      (∀ s, inSquare (V s)) ∧ (∀ i, Order.InHull V (Order.initialPoint a i)) := by
  obtain ⟨w,hn,mix⟩ := h
  obtain ⟨V,rep⟩ := Order.recover_chart (chart ops) (chart_total ops)
    (fun w' p htotal z => chart_mix ops w' p htotal z) (Order.initialPoint a) tail.row w
    (chart_independent ops a ha) tail.row_total mix
  refine ⟨V,rep,?_,?_⟩
  · intro s
    exact square_of_chart ops (V s) (fun z => by rw [← rep s]; exact tail.row_nonneg s z)
  · intro i
    refine hull_from_chart ops V _ (w i) (hn i) ?_
    intro z
    simp_rw [← rep]
    exact mix i z

theorem linked_next {n : ℕ} (op : Map) (ops : Schedule n) (K : MarkKernel 3) (tail : Tail 3 n)
    (P Q : Fin 3 → Point) (rep₀ : ∀ s, (Tail.step K tail).row s = chart (.cons op ops) (P s))
    (rep₁ : ∀ t, tail.row t = chart ops (Q t)) (s : Fin 3) (b : Bool) :
    Order.InHull Q (applyMark op b (P s)) := by
  let w : Fin 3 → ℝ := fun t => 2 * K.joint s b t
  refine hull_from_chart ops Q _ w (fun t => mul_nonneg (by norm_num) (K.nonneg s b t)) ?_
  intro z
  have eq := congrFun (rep₀ s) (.cons b z.1,z.2)
  simp only [Tail.row_cons, chart_cons] at eq
  simp_rw [rep₁] at eq
  change (∑ t, (2*K.joint s b t) * chart ops (Q t) z) = _
  simp_rw [mul_assoc, ← mul_sum]
  linarith

#print axioms at_least_three
#print axioms chart_at_cut
#print axioms linked_next
end ChronologicalReplay.Depth
