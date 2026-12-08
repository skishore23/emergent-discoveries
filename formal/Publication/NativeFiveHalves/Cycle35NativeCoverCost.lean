import Publication.NativeFiveHalves.Cycle35NativeClique

open scoped BigOperators
open Emergent.BoundedFanIn.SumDeletionProof (inArc arc_conf arc_count)

namespace Emergent.BoundedFanIn.NativeSumDeletion

noncomputable def CoverMass (X : FiniteGraph) (t : ℝ) : Prop := by
  classical
  letI : Fintype X.Vertex := X.finite
  exact ∃ w : Finset X.Vertex → ℝ,
    (∀ S, 0 ≤ w S) ∧ (∀ S, ¬ IsClique X S → w S = 0) ∧
    (∀ u : X.Vertex, 1 ≤ ∑ S, if u ∈ S then w S else 0) ∧ t = ∑ S, w S

theorem coverCost_eq_inf (X : FiniteGraph) :
    fractionalCliqueCoverCost X = sInf {t | CoverMass X t} := rfl

theorem coverMass_nonneg {X : FiniteGraph} {t : ℝ} (h : CoverMass X t) : 0 ≤ t := by
  classical
  let := X.finite
  obtain ⟨w,hn,_,_,rfl⟩ := h
  exact Finset.sum_nonneg fun S _ => hn S

open Classical in
theorem coverMass_of_indexed (X : FiniteGraph) {I : Type} [Fintype I]
    (C : I → Finset X.Vertex) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hC : ∀ i, IsClique X (C i))
    (hc : ∀ u, 1 ≤ ∑ i, if u ∈ C i then a i else 0) :
    CoverMass X (∑ i, a i) := by
  classical
  let := X.finite
  let w (S : Finset X.Vertex) := ∑ i, if C i = S then a i else 0
  refine ⟨w,?_,?_,?_,?_⟩
  · intro S
    exact Finset.sum_nonneg fun i _ => by split <;> simp [ha]
  · intro S h
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun he : C i = S => h (he ▸ hC i))
  · intro u
    have hh : (∑ S : Finset X.Vertex, if u ∈ S then w S else 0) =
        ∑ i, if u ∈ C i then a i else 0 := by
      calc
        _ = ∑ S : Finset X.Vertex, ∑ i, if C i = S then (if u ∈ S then a i else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro S _
          by_cases hu : u ∈ S <;> simp [w,hu]
        _ = _ := by rw [Finset.sum_comm]; simp
    exact hh.symm ▸ hc u
  · change (∑ i, a i) = ∑ S : Finset X.Vertex, ∑ i, if C i = S then a i else 0
    rw [Finset.sum_comm]
    simp

theorem coverCost_le_of_mass {X : FiniteGraph} {t : ℝ} (h : CoverMass X t) :
    fractionalCliqueCoverCost X ≤ t := by
  rw [coverCost_eq_inf]
  exact csInf_le ⟨0,fun _ h => coverMass_nonneg h⟩ h

theorem coverMass_lower {X : FiniteGraph} {t : ℝ} {K : ℕ}
    (hK : ∀ S, IsClique X S → S.card ≤ K) (ht : CoverMass X t) :
    (letI := X.finite; (Fintype.card X.Vertex : ℝ)) ≤ (K : ℝ)*t := by
  classical
  let := X.finite
  obtain ⟨w,hn,hzero,hcover,hw⟩ := ht
  have he (S : Finset X.Vertex) :
      (∑ u : X.Vertex, if u ∈ S then w S else 0) = S.card * w S := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ _u : X.Vertex, (1 : ℝ) := by simp
    _ ≤ ∑ u : X.Vertex, ∑ S : Finset X.Vertex, if u ∈ S then w S else 0 :=
      Finset.sum_le_sum fun u _ => hcover u
    _ = ∑ S : Finset X.Vertex, (S.card : ℝ)*w S := by rw [Finset.sum_comm]; simp only [he]
    _ ≤ ∑ S : Finset X.Vertex, (K : ℝ)*w S := by
      apply Finset.sum_le_sum
      intro S _
      by_cases hc : IsClique X S
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK S hc) (hn S)
      · rw [hzero S hc, mul_zero, mul_zero]
    _ = _ := by rw [← Finset.mul_sum,hw]

private theorem word_arc_count {p q n : ℕ} (hp : q ≤ p) (x : Fin n → Fin p) :
    ∑ t : Fin n → Fin p, (if ∀ i, inArc q (t i) (x i) then (1 : ℝ) else 0) = (q : ℝ)^n := by
  classical
  let f (i : Fin n) (t : Fin p) : ℝ := if inArc q t (x i) then 1 else 0
  have hs (i : Fin n) : ∑ t, f i t = q := by
    have hh := arc_count hp (x i)
    simpa [f, Nat.cast_sum] using congrArg (fun k : ℕ => (k : ℝ)) hh
  have he (t : Fin n → Fin p) :
      (if ∀ i, inArc q (t i) (x i) then (1 : ℝ) else 0) = ∏ i, f i (t i) := by
    by_cases h : ∀ i, inArc q (t i) (x i)
    · simp [f,h]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hi])).symm
  simp only [he]
  calc
    _ = ∏ i, ∑ t, f i t := by
      simpa using Finset.sum_prod_piFinset (Finset.univ : Finset (Fin p)) f
    _ = _ := by simp [hs]

theorem native_box_cover_mass {p q n : ℕ} (hq : 0 < q) (hp : q ≤ p)
    (X : FiniteGraph) (f : X.Vertex → Fin n → Fin p)
    (hf : ∀ x y, (∀ i, (fraction p q hq).conf (f x i) (f y i)) → X.conf x y) :
    CoverMass X (((p : ℝ)/q)^n) := by
  classical
  let := X.finite
  let C (t : Fin n → Fin p) := Finset.univ.filter
    (fun x : X.Vertex => ∀ i, inArc q (t i) (f x i))
  let a : ℝ := ((q : ℝ)^n)⁻¹
  have hsum : (∑ _t : Fin n → Fin p, a) = ((p : ℝ)/q)^n := by
    simp [a,div_eq_mul_inv,mul_pow,inv_pow]
  rw [← hsum]
  apply coverMass_of_indexed X C (fun _ => a)
  · intro t
    dsimp [a]
    positivity
  · intro t x hx y hy
    exact hf x y fun i => arc_conf hq ((Finset.mem_filter.mp hx).2 i)
      ((Finset.mem_filter.mp hy).2 i)
  · intro u
    have he (t : Fin n → Fin p) : (if u ∈ C t then a else 0) =
        (if ∀ i, inArc q (t i) (f u i) then 1 else 0) * a := by
      simp [C,ite_mul]
    simp only [he,← Finset.sum_mul,word_arc_count hp]
    dsimp [a]
    rw [mul_inv_cancel₀ (by positivity)]

theorem nativeFractionPowerCost_proved : NativeFractionPowerCost := by
  intro p q n hq hp _
  let X := strong (fun _ : Fin n => fraction p q hq)
  have hu : CoverMass X (((p : ℝ)/q)^n) :=
    native_box_cover_mass hq (by omega) X (fun x => x) (fun _ _ h => h)
  change fractionalCliqueCoverCost X = _
  apply le_antisymm (coverCost_le_of_mass hu)
  rw [coverCost_eq_inf]
  apply le_csInf ⟨_,hu⟩
  intro t ht
  have hl := coverMass_lower (X := X) (K := q^n) (fun S hS => native_power_clique_card_le hq hp S hS) ht
  have hcard : (@Fintype.card X.Vertex X.finite : ℝ) = (p : ℝ)^n := by
    simp [X,strong,fraction]
  rw [hcard,Nat.cast_pow] at hl
  rw [div_pow]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hl)

#print axioms nativeFractionPowerCost_proved

end Emergent.BoundedFanIn.NativeSumDeletion
