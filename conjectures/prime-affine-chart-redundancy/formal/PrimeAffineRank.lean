import PrimeAffineGreedy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped BigOperators

namespace PrimeAffine

section Edges

variable {G K I : Type*} [DecidableEq G] [AddCommGroup G]
variable [DecidableEq K] [AddCommGroup K] [Fintype K]

def directedEdges (F : Finset G) (v : G) : Finset G :=
  F.filter (fun x => x + v ∈ F)

omit [Fintype K] in
private theorem crossEdges (F : Finset G) (v : G) (c : G →+ K) (hv : c v ≠ 0)
    (a : K) : (directedEdges F v).card ≤ 2 * (F.filter fun x => c x ≠ a).card := by
  let E := directedEdges F v
  let D := F.filter (fun x => c x ≠ a)
  have hsplit := Finset.card_filter_add_card_filter_not (s := E) (p := fun x => c x = a)
  have h₁ : (E.filter fun x => c x = a).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun x => x + v)
    · intro x hx
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, by simpa [he] using hv⟩
    · intro x _ y _ hxy
      exact add_right_cancel hxy
  have h₂ : (E.filter fun x => ¬ c x = a).card ≤ D.card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
      (Finset.mem_filter.mp hx).2⟩
  change E.card ≤ 2 * D.card
  omega

private theorem edge_fibers (F : Finset G) (v : G) (c : G →+ K) (hv : c v = 0) :
    (directedEdges F v).card =
      ∑ a : K, (directedEdges (F.filter fun x => c x = a) v).card := by
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := c)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  ext x
  simp [directedEdges, hv, and_assoc, and_comm, and_left_comm]

/-- Slice along one of the independent directions. Every edge in that direction
has an endpoint outside a largest slice, and each such point is charged at most
twice. Edges in the remaining directions stay in their slices. -/
private theorem edgePotential (b : I → G) (c : I → G →+ K)
    (hd : ∀ i, c i (b i) ≠ 0) (ho : ∀ i j, i ≠ j → c i (b j) = 0)
    (S : Finset I) (F : Finset G) :
    (∑ i ∈ S, ((directedEdges F (b i)).card : ℝ) * Real.log 2) ≤
      2 * F.card * Real.log F.card := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.sum_empty]
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  | @insert i S hi ih =>
    let slice (a : K) := F.filter fun x => c i x = a
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_max_image Finset.univ
      (fun a : K => (slice a).card) (show (Finset.univ : Finset K).Nonempty from ⟨0, by simp⟩)
    have hcard : F.card = ∑ a : K, (slice a).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hrest : F.card = (slice a₀).card + (F.filter fun x => c i x ≠ a₀).card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hpair (a : K) (hne : a ≠ a₀) : 2 * (slice a).card ≤ F.card := by
      have hh := Finset.sum_le_sum_of_subset (f := fun a : K => (slice a).card)
        (show ({a, a₀} : Finset K) ⊆ Finset.univ from Finset.subset_univ _)
      rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, ← hcard] at hh
      have := ha₀ a (Finset.mem_univ _)
      omega
    let C := Real.log (2 : ℝ)
    have hC : 0 ≤ C := Real.log_nonneg (by norm_num)
    have hterm (a : K) :
        ((slice a).card : ℝ) * (Real.log (slice a).card + if a = a₀ then 0 else C)
          ≤ (slice a).card * Real.log F.card := by
      by_cases hzero : (slice a).card = 0
      · simp [hzero]
      have hpos : (0 : ℝ) < (slice a).card := by exact_mod_cast Nat.pos_of_ne_zero hzero
      apply mul_le_mul_of_nonneg_left _ hpos.le
      by_cases ha : a = a₀
      · subst a
        simp only [ite_true, add_zero]
        exact Real.log_le_log hpos (by exact_mod_cast Finset.card_filter_le _ _)
      · rw [ite_eq_right ha, show C = Real.log 2 from rfl, ← Real.log_mul hpos.ne' (by norm_num)]
        exact Real.log_le_log (by positivity) (by exact_mod_cast (show (slice a).card * 2 ≤ F.card by rw [mul_comm]; exact hpair a ha))
    have hpot := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset K)) => hterm a)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, ← hcard] at hpot
    have hout : ∑ a : K, ((slice a).card : ℝ) * (if a = a₀ then 0 else C) =
        ((F.filter fun x => c i x ≠ a₀).card : ℝ) * C := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a₀)]
      simp only [ite_true, mul_zero, add_zero]
      rw [show (∑ a ∈ Finset.univ.erase a₀, ((slice a).card : ℝ) *
            (if a = a₀ then 0 else C)) =
          ∑ a ∈ Finset.univ.erase a₀, ((slice a).card : ℝ) * C from
            Finset.sum_congr rfl (fun a ha => by rw [ite_eq_right (Finset.ne_of_mem_erase ha)]),
        ← Finset.sum_mul, ← Nat.cast_sum]
      have hsum := Finset.sum_erase_add (Finset.univ : Finset K) (fun a => (slice a).card)
        (Finset.mem_univ a₀)
      have hs := hsum.trans (hcard.symm.trans hrest)
      have he : (∑ a ∈ Finset.univ.erase a₀, (slice a).card) =
          (F.filter fun x => c i x ≠ a₀).card := by omega
      rw [he]
    rw [hout] at hpot
    have hsum :
        (∑ j ∈ S, ((directedEdges F (b j)).card : ℝ) * C) =
          ∑ a : K, ∑ j ∈ S, ((directedEdges (slice a) (b j)).card : ℝ) * C := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [edge_fibers F (b j) (c i) (ho i j (fun e => hi (e.symm ▸ hj))),
        Nat.cast_sum, Finset.sum_mul]
    have hbound := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset K)) => ih (slice a))
    simp only [mul_assoc, ← Finset.mul_sum] at hbound
    have hcross : ((directedEdges F (b i)).card : ℝ) ≤
        2 * (F.filter fun x => c i x ≠ a₀).card := by
      exact_mod_cast crossEdges F (b i) (c i) (hd i) a₀
    have hcross' := mul_le_mul_of_nonneg_right hcross hC
    rw [Finset.sum_insert hi, hsum]
    change _ + _ ≤ _
    linarith only [hpot, hbound, hcross']

end Edges

theorem card_directedEdges {G : Type*} [DecidableEq G] [AddCommGroup G]
    (F : Finset G) (v : G) :
    (directedEdges F v).card = (F ∩ translate F v).card := by
  rw [← card_translate (directedEdges F v) v]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_inter.mpr ⟨hy', Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  · intro hx
    obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hx⟩, rfl⟩

private theorem primeLogBound {p : ℕ} (hp : 4 ≤ p) :
    2 * Real.log p ≤ p * Real.log 2 := by
  have aux (n : ℕ) : 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      by_cases h : 4 ≤ n
      · calc
          (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (ih h)
          _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
      · have : n = 3 := by omega
        subst n
        decide
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hh : (p : ℝ) ^ 2 ≤ 2 ^ p := by exact_mod_cast aux p hp
  have := Real.log_le_log (pow_pos hp' 2) hh
  simpa only [Real.log_pow, Nat.cast_ofNat] using this

theorem independent_half_overlap {p r : ℕ} [Fact (Nat.Prime p)] (hp : 4 ≤ p)
    {G I : Type*} [DecidableEq G] [AddCommGroup G] [Module (ZMod p) G] [Fintype I]
    (b : I → G) (hb : LinearIndependent (ZMod p) b)
    (F : Finset G) (hF : F.Nonempty) (hsize : F.card ≤ p ^ r)
    (h : ∀ i, F.card ≤ 2 * (F ∩ translate F (b i)).card) :
    Fintype.card I ≤ 2 * p * r := by
  classical
  let B := Module.Basis.sumExtend hb
  have hB (i : I) : B (Sum.inl i) = b i := by
    simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
    rfl
  let c (i : I) := (B.coord (Sum.inl i)).toAddMonoidHom
  have hc (i j : I) : c i (b j) = if i = j then 1 else 0 := by
    rw [← hB j]
    simp [c, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hedges := edgePotential b c (fun i => by simp [hc])
    (fun i j hij => by simp [hc, hij]) Finset.univ F
  have hz : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlower : (Fintype.card I : ℝ) * ((F.card : ℝ) * Real.log 2) ≤
      2 * ∑ i : I, ((directedEdges F (b i)).card : ℝ) * Real.log 2 := by
    have hsum : (∑ _ : I, (F.card : ℝ) * Real.log 2) =
        (Fintype.card I : ℝ) * ((F.card : ℝ) * Real.log 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum, ← hsum]
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    rw [← card_directedEdges] at hi
    have hh : (F.card : ℝ) ≤ 2 * (directedEdges F (b i)).card := by exact_mod_cast hi
    nlinarith only [mul_le_mul_of_nonneg_right hh hlog.le]
  have hupper := Real.log_le_log hz (show (F.card : ℝ) ≤ (p : ℝ) ^ r by exact_mod_cast hsize)
  rw [Real.log_pow] at hupper
  have hcancel : (Fintype.card I : ℝ) * Real.log 2 ≤ 4 * Real.log F.card := by
    apply (mul_le_mul_iff_right₀ hz).mp
    nlinarith only [hlower, hedges]
  have hpLog := mul_le_mul_of_nonneg_left (primeLogBound hp) (show (0 : ℝ) ≤ r by positivity)
  have hfinal : (Fintype.card I : ℝ) ≤ 2 * p * r := by
    apply (mul_le_mul_iff_right₀ hlog).mp
    nlinarith only [hcancel, hupper, hpLog]
  exact_mod_cast hfinal

end PrimeAffine
