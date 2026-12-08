import Publication.NativeFiveHalves.Cycle35FixedDigitSection

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion

theorem coverMass_pullback {X Y : FiniteGraph} (f : X.Vertex → Y.Vertex)
    (hf : Cohom X Y f) {t : ℝ} (ht : CoverMass Y t) : CoverMass X t := by
  classical
  let := X.finite
  let := Y.finite
  obtain ⟨w,hn,hz,hcover,rfl⟩ := ht
  let C (S : Finset Y.Vertex) := Finset.univ.filter (fun x => f x ∈ S)
  have hC (S : Finset Y.Vertex) (hS : IsClique Y S) : IsClique X (C S) := by
    intro x hx y hy
    by_contra hxy
    exact hf x y hxy (hS _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2)
  apply coverMass_of_indexed X (fun S => if IsClique Y S then C S else ∅) w hn
  · intro S
    split
    · exact hC S ‹IsClique Y S›
    · simp [IsClique]
  · intro u
    apply (hcover (f u)).trans_eq
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : IsClique Y S
    · simp [hS,C]
    · simp [hS,hz S hS]

theorem untouched_native_full_cost {p q n : ℕ} (hq : 0 < q) (hp : 2*q ≤ p)
    (hn : 0 < n) (E : Finset (Fin p)) (hE : HasUntouchedGcdClass q E) :
    fractionalCliqueCoverCost (deleteNativeSums p q n hq E) = ((p : ℝ)/q)^n := by
  classical
  let X := deleteNativeSums p q n hq E
  let g := Nat.gcd p q
  let P := p/g
  let Q := q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right p hq
  have hgp : g*P = p := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left p q))
  have hgq : g*Q = q := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right p q))
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_right p hq) hg
  have hP : 2*Q ≤ P := by
    have hh : g*(2*Q) ≤ g*P := by
      rw [show g*(2*Q) = 2*(g*Q) by ac_rfl,hgq,hgp]
      exact hp
    exact Nat.le_of_mul_le_mul_left hh hg
  have hr : (P : ℝ)/Q = (p : ℝ)/q := by
    have he₁ : (g : ℝ)*P = p := by exact_mod_cast hgp
    have he₂ : (g : ℝ)*Q = q := by exact_mod_cast hgq
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← he₁,← he₂]
    ring
  have hu : CoverMass X (((p : ℝ)/q)^n) :=
    native_box_cover_mass hq (by omega) X (fun x => x.val) (fun _ _ h => h)
  change fractionalCliqueCoverCost X = _
  apply le_antisymm (coverCost_le_of_mass hu)
  rw [coverCost_eq_inf]
  apply le_csInf ⟨_,hu⟩
  intro t ht
  let Y := strong (fun _ : Fin n => fraction P Q hQ)
  obtain ⟨f,_,hfaith⟩ := untouched_faithful_section hq hn E hE
  have hf : Cohom Y X f := fun x y h h' => h ((hfaith x y).mp h')
  have hh := coverCost_le_of_mass (coverMass_pullback (X := Y) (Y := X) f hf ht)
  change fractionalCliqueCoverCost (strong (fun _ : Fin n => fraction P Q hQ)) ≤ t at hh
  rw [nativeFractionPowerCost_proved P Q n hQ hP hn,hr] at hh
  exact hh

#print axioms untouched_native_full_cost

end Emergent.BoundedFanIn.NativeSumDeletion
