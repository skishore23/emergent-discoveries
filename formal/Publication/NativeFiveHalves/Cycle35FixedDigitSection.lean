import Publication.NativeFiveHalves.Cycle35NativeCoverCost

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion

def fixedDigitLift {g P p : ℕ} (hp : g*P = p) (r : Fin g) (x : Fin P) : Fin p :=
  ⟨g*x.val+r.val,by
    have h₀ : g*(x.val+1) ≤ g*P := Nat.mul_le_mul_left _ x.isLt
    rw [Nat.mul_add, mul_one, hp] at h₀
    have := r.isLt
    omega⟩

theorem fixedDigitLift_conf_iff {g P Q p q : ℕ} (hp : g*P = p) (hq : g*Q = q)
    (hQ : 0 < Q) (hqpos : 0 < q) (r : Fin g) (x y : Fin P) :
    (fraction p q hqpos).conf (fixedDigitLift hp r x) (fixedDigitLift hp r y) ↔
      (fraction P Q hQ).conf x y := by
  have hd : max (g*x.val+r.val) (g*y.val+r.val) -
      min (g*x.val+r.val) (g*y.val+r.val) =
      g*(max x.val y.val-min x.val y.val) := by
    rcases le_total x.val y.val with h | h
    · have hl := Nat.add_le_add_right (Nat.mul_le_mul_left g h) r.val
      rw [max_eq_right hl,min_eq_left hl,max_eq_right h,min_eq_left h,
        Nat.add_sub_add_right,Nat.mul_sub_left_distrib]
    · have hl := Nat.add_le_add_right (Nat.mul_le_mul_left g h) r.val
      rw [max_eq_left hl,min_eq_right hl,max_eq_left h,min_eq_right h,
        Nat.add_sub_add_right,Nat.mul_sub_left_distrib]
  change (max (g*x.val+r.val) (g*y.val+r.val) - min (g*x.val+r.val) (g*y.val+r.val) < q ∨
    p - (max (g*x.val+r.val) (g*y.val+r.val) - min (g*x.val+r.val) (g*y.val+r.val)) < q) ↔ _
  rw [hd,← hp,← hq,← Nat.mul_sub_left_distrib]
  change (_ ∨ _) ↔ (max x.val y.val-min x.val y.val < Q ∨
    P-(max x.val y.val-min x.val y.val) < Q)
  have hg : 0 < g := Nat.zero_lt_of_lt r.isLt
  simp only [Nat.mul_lt_mul_left hg]

theorem untouched_faithful_section {p q n : ℕ} (hq : 0 < q)
    (hn : 0 < n) (E : Finset (Fin p)) (hE : HasUntouchedGcdClass q E) :
    ∃ f : (Fin n → Fin (p / Nat.gcd p q)) → (deleteNativeSums p q n hq E).Vertex,
      Function.Injective f ∧
      ∀ x y, (deleteNativeSums p q n hq E).conf (f x) (f y) ↔
        ∀ i, (fraction (p / Nat.gcd p q) (q / Nat.gcd p q)
          (Nat.div_pos (Nat.gcd_le_right p hq) (Nat.gcd_pos_of_pos_right p hq))).conf (x i) (y i) := by
  classical
  let g := Nat.gcd p q
  let P := p/g
  let Q := q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right p hq
  have hgp : g*P = p := by
    exact Nat.mul_comm _ _ |>.trans (Nat.div_mul_cancel (Nat.gcd_dvd_left p q))
  have hgq : g*Q = q := by
    exact Nat.mul_comm _ _ |>.trans (Nat.div_mul_cancel (Nat.gcd_dvd_right p q))
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_right p hq) hg
  obtain ⟨c,hc⟩ := hE
  let j : Fin n := ⟨0,hn⟩
  let r (i : Fin n) : Fin g := if i = j then c else ⟨0,hg⟩
  have hsum : ∑ i, (r i).val = c.val := by
    simp only [r,apply_ite]
    simp
  let lift (x : Fin n → Fin P) (i : Fin n) := fixedDigitLift hgp (r i) (x i)
  have hmod (x : Fin n → Fin P) : (∑ i, (lift x i).val) % p % g = c.val := by
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left p q)]
    have hs : ∑ i, (lift x i).val = g*(∑ i, (x i).val)+c.val := by
      simp only [lift,fixedDigitLift,Finset.sum_add_distrib,← Finset.mul_sum,hsum]
    rw [hs]
    change (g*(∑ i, (x i).val)+c.val) % g = c.val
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show c.val < g from c.isLt)]
  let f (x : Fin n → Fin P) : (deleteNativeSums p q n hq E).Vertex :=
    ⟨lift x,by
      intro s hs he
      exact hc s hs ((congrArg (· % g) he).symm.trans (hmod x))⟩
  refine ⟨f,?_,?_⟩
  · intro x y h
    have hh := congrArg Subtype.val h
    funext i
    apply Fin.ext
    have he := congrArg (fun u : Fin n → Fin p => (u i).val) hh
    change g*(x i).val+(r i).val = g*(y i).val+(r i).val at he
    exact Nat.eq_of_mul_eq_mul_left hg (Nat.add_right_cancel he)
  · intro x y
    change (∀ i, (fraction p q hq).conf (lift x i) (lift y i)) ↔ _
    exact forall_congr' (fun i => fixedDigitLift_conf_iff hgp hgq hQ hq (r i) (x i) (y i))

#print axioms untouched_faithful_section

end Emergent.BoundedFanIn.NativeSumDeletion
