import OneCoordinateSpec
import Mathlib.Tactic

open Finset

namespace OneCoordinate

private def encode {n : ℕ} (p : Fin 2 × (Fin (n+1) → Fin 2)) : Word (n+1) :=
  fun i => ⟨(p.2 i).val + (if i = 0 then 2 * p.1.val else 0), by
    have := (p.1).isLt
    have := (p.2 i).isLt
    split <;> omega⟩

private theorem encode_injective (n : ℕ) : Function.Injective (encode (n := n)) := by
  intro p q h
  have he (i : Fin (n+1)) := congrArg Fin.val (congrFun h i)
  have h0 := he 0
  simp [encode] at h0
  have hp : p.1 = q.1 := by
    apply Fin.ext
    have := (p.2 0).isLt
    have := (q.2 0).isLt
    omega
  refine Prod.ext hp (funext fun i => Fin.ext ?_)
  have hh := he i
  simpa [encode,hp] using hh

private theorem local_confusable (b x y : Fin 2) :
    (⟨x.val + 2*b.val, by omega⟩ : Fin 5) - ⟨y.val + 2*b.val, by omega⟩ ≠ 2 ∧
    (⟨x.val + 2*b.val, by omega⟩ : Fin 5) - ⟨y.val + 2*b.val, by omega⟩ ≠ 3 := by
  revert b x y
  decide

private theorem same_piece_confusable {n : ℕ} (p q : Fin 2 × (Fin (n+1) → Fin 2))
    (hpq : p.1 = q.1) : ¬ Distinguishable (encode p) (encode q) := by
  intro h
  obtain ⟨i,hi⟩ := h
  by_cases h0 : i = 0
  · subst i
    have hh := local_confusable p.1 (p.2 0) (q.2 0)
    simp only [encode, ← hpq] at hi
    exact hi.elim hh.1 hh.2
  · have hh := local_confusable 0 (p.2 i) (q.2 i)
    simp only [encode, ite_eq_right h0, add_zero] at hi
    exact hi.elim hh.1 hh.2

theorem exists_maximal_chart (n : ℕ) (hn : 1 ≤ n) :
    ∃ (D : Finset (Word n)) (f : ↥D → ℝ), StrictChart D f ∧ D.card = 2 ^ (n+1) := by
  cases n with
  | zero => omega
  | succ n =>
    let D := univ.image (encode (n := n))
    let e : (Fin 2 × (Fin (n+1) → Fin 2)) ≃ ↥D := Equiv.ofBijective
      (fun p => ⟨encode p, mem_image_of_mem _ (mem_univ _)⟩)
      ⟨fun _ _ h => encode_injective n (congrArg Subtype.val h),
        fun z => by obtain ⟨p, _, hp⟩ := mem_image.mp z.2; exact ⟨p, Subtype.ext hp⟩⟩
    refine ⟨D, fun x => ((e.symm x).1.val : ℝ)/2, ⟨?_, ?_⟩, ?_⟩
    · intro x
      let b := (e.symm x).1
      change 0 ≤ (b.val : ℝ)/2 ∧ (b.val : ℝ)/2 < 1
      have hb : (b.val : ℝ) < 2 := by exact_mod_cast b.isLt
      constructor
      · positivity
      · linarith
    · intro x y hxy
      let p := e.symm x
      let q := e.symm y
      have hx : encode p = x.val := congrArg Subtype.val (e.apply_symm_apply x)
      have hy : encode q = y.val := congrArg Subtype.val (e.apply_symm_apply y)
      have hn : p.1 ≠ q.1 := fun h => same_piece_confusable p q h (by rwa [hx,hy])
      change (2 : ℝ)/5 < |(p.1.val : ℝ)/2-(q.1.val : ℝ)/2| ∧
        |(p.1.val : ℝ)/2-(q.1.val : ℝ)/2| < (3 : ℝ)/5
      generalize p.1 = b at hn ⊢
      generalize q.1 = c at hn ⊢
      fin_cases b <;> fin_cases c <;> first | exact (hn rfl).elim | norm_num
    · rw [← Fintype.card_coe, ← Fintype.card_congr e]
      simp [pow_succ']

end OneCoordinate
