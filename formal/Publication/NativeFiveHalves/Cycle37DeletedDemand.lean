import Publication.NativeFiveHalves.Cycle37BalancedProjection

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial

theorem deleted_balanced_demand {p q : ℕ} (hp : 0 < p) (E : Finset (Fin p))
    (hE : ¬ HasUntouchedGcdClass q E) :
    ∃ w : Fin p → ℚ, BalancedDemand q w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x ∉ E, w x = 0) ∧ ∑ x, w x = Nat.gcd p q := by
  classical
  let g := Nat.gcd p q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hh : ∀ c : Fin g, ∃ x ∈ E, x.val % g = c.val := by
    intro c
    by_contra! hn
    exact hE ⟨c,hn⟩
  choose r hrE hr using hh
  have hinj : Function.Injective r := by
    intro a b h
    apply Fin.ext
    rw [← hr a, ← hr b,h]
  let w (x : Fin p) : ℚ := if x ∈ Finset.univ.image r then 1 else 0
  have hs : ∑ x, w x = g := by
    unfold w
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun x : Fin p => x ∈ Finset.univ.image r) =
        Finset.univ.image r := by ext x; simp
    rw [he]
    simp [Finset.card_image_of_injective _ hinj]
  refine ⟨w,?_,?_,?_,hs⟩
  · intro x
    let c : Fin g := ⟨x.val%g,Nat.mod_lt _ hg⟩
    let y : GcdClass q x := ⟨r c,hr c⟩
    have hy : w y.val = 1 := ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    have hclass : ∑ z : GcdClass q x, w z.val = 1 := by
      rw [Finset.sum_eq_single y]
      · exact hy
      · intro z _ hn
        apply ite_eq_right
        rintro hz
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hz
        have hc : a = c := Fin.ext ((hr a).symm.trans (by rw [ha]; exact z.property))
        exact hn (Subtype.ext (by simpa only [y,hc] using ha.symm))
      · exact fun h => False.elim (h (Finset.mem_univ y))
    rw [hclass,hs,mul_one]
    have hp' : g*(p/g) = p :=
      (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left p q))
    have hh' : (g : ℚ)*((p/g : ℕ) : ℚ) = p := by exact_mod_cast hp'
    have hP : (0 : ℚ) < ((p/g : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_pos (Nat.gcd_le_left q hp) hg
    change (((p/g : ℕ) : ℚ)⁻¹) = (p : ℚ)⁻¹ * (g : ℚ)
    calc
      _ = 1 / ((p/g : ℕ) : ℚ) := (one_div _).symm
      _ = (g : ℚ)/p := (div_eq_div_iff hP.ne' (by positivity)).2 (by simpa using hh'.symm)
      _ = _ := div_eq_inv_mul _ _
  · intro x
    unfold w
    split <;> norm_num
  · intro x hx
    apply ite_eq_right
    intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact hx (hrE a)

theorem deleted_native_box_perturbation {p q n : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) (E : Finset (Fin p))
    (hE : ¬ HasUntouchedGcdClass q E) :
    ∃ (w v : Fin p → ℚ), (∀ x, 0 ≤ w x) ∧ (∀ x ∉ E, w x = 0) ∧
      (∑ x, w x = Nat.gcd p q) ∧
      ∀ x : Fin p, (∑ t : Fin p, intervalBoxMatrix p q n t x * (v t : ℝ)) = (w x : ℝ) := by
  obtain ⟨w,hb,hnn,hz,hs⟩ := deleted_balanced_demand hp E hE
  obtain ⟨v,hv⟩ := balanced_native_box_solution hp hq hn w hb
  exact ⟨w,v,hnn,hz,hs,hv⟩

#print axioms deleted_native_box_perturbation

end Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial
