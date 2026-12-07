module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ProbePair

/-- The normalized two-coordinate principal block can give two nonzero responses
with arbitrarily large force energy. Its diagonal remains exactly one. -/
theorem pair_choice (a b limit : ℝ) (input : a ≠ 0 ∨ b ≠ 0) (hlimit : 0 ≤ limit) :
    ∃ c : ℝ, 0 < 1-c^2 ∧ a-c*b ≠ 0 ∧ b-c*a ≠ 0 ∧
      limit < (a^2-2*c*a*b+b^2)/(1-c^2) := by
  let mass := a^2+b^2
  have mass_pos : 0 < mass := by
    dsimp [mass]
    rcases input with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero h)
  let eps := mass / (4*(mass+limit+1))
  have denom_pos : 0 < 4*(mass+limit+1) := by positivity
  have eps_pos : 0 < eps := div_pos mass_pos denom_pos
  have eps_small : eps < 1/4 := by
    apply (div_lt_iff₀ denom_pos).2
    linarith [hlimit]
  let t := 1-eps
  have t_pos : 0 < t := by dsimp [t]; linarith
  have t_lt : t < 1 := by dsimp [t]; linarith
  let c := if a*b ≤ 0 then t else -t
  have cnz : c ≠ 0 := by
    unfold c
    split_ifs <;> linarith
  have bnd : c*(a*b) ≤ 0 := by
    unfold c
    split_ifs with h
    · exact mul_nonpos_of_nonneg_of_nonpos t_pos.le h
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t_pos.le) (le_of_not_ge h)
  have square_eq : c^2 = t^2 := by
    unfold c
    split_ifs <;> ring
  have sp : 0 < 1-c^2 := by
    rw [square_eq]
    nlinarith only [t_pos, t_lt, mul_pos (sub_pos.mpr t_lt) (by linarith : 0 < 1+t)]
  have left : a-c*b ≠ 0 := by
    intro h
    by_cases ha : a = 0
    · have hb : b ≠ 0 := input.resolve_left (not_not_intro ha)
      rw [ha, zero_sub, neg_eq_zero] at h
      exact (mul_ne_zero cnz hb) h
    · have same : a*(a-c*b) = a^2-c*(a*b) := by ring
      rw [h, mul_zero] at same
      nlinarith only [same, sq_pos_of_ne_zero ha, bnd]
  have right : b-c*a ≠ 0 := by
    intro h
    by_cases hb : b = 0
    · have ha : a ≠ 0 := input.resolve_right (not_not_intro hb)
      rw [hb, zero_sub, neg_eq_zero] at h
      exact (mul_ne_zero cnz ha) h
    · have same : b*(b-c*a) = b^2-c*(a*b) := by ring
      rw [h, mul_zero] at same
      nlinarith only [same, sq_pos_of_ne_zero hb, bnd]
  refine ⟨c, sp, left, right, (lt_div_iff₀ sp).2 ?_⟩
  have gap : 1-c^2 ≤ 2*eps := by
    rw [square_eq]
    dsimp [t]
    nlinarith only [sq_nonneg eps]
  have near : limit*(2*eps) < mass := by
    have identity : eps*(4*(mass+limit+1)) = mass := div_mul_cancel₀ _ denom_pos.ne'
    have positive := mul_pos eps_pos (show 0 < 4*mass+2*limit+4 by positivity)
    nlinarith only [identity,positive]
  have budget : limit*(1-c^2) ≤ limit*(2*eps) := mul_le_mul_of_nonneg_left gap hlimit
  dsimp [mass] at near
  nlinarith only [near,budget,bnd]

open scoped BigOperators

/-- A weighted diagonal Schur complement minus a sufficiently small rank-one
penalty is strictly positive for every nonzero vector. -/
theorem schur_rank_one {I : Type*} [Fintype I] (d f v : I → ℝ) (B : ℝ)
    (dpos : ∀ i, 0 < d i) (bp : 0 < B) (headroom : (∑ i, (f i)^2 / d i) < B)
    (vne : ∃ i, v i ≠ 0) :
    0 < (∑ i, d i*(v i)^2) - (∑ i, f i*v i)^2/B := by
  classical
  have spread := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => f i*v i) (f := fun i => (f i)^2/d i)
    (g := fun i => d i*(v i)^2)
    (fun i _ => div_nonneg (sq_nonneg _) (dpos i).le)
    (fun i _ => mul_nonneg (dpos i).le (sq_nonneg _))
    (fun i _ => le_of_eq (by field_simp [(dpos i).ne']))
  have mpos : 0 < ∑ i, d i*(v i)^2 := by
    obtain ⟨i, hi⟩ := vne
    exact (mul_pos (dpos i) (sq_pos_of_ne_zero hi)).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (dpos j).le (sq_nonneg _))
        (Finset.mem_univ i))
  have strict := spread.trans_lt (mul_lt_mul_of_pos_right headroom mpos)
  exact sub_pos.mpr ((div_lt_iff₀ bp).mpr (by simpa [mul_comm] using strict))

/-- A two-coordinate block with arbitrary positive prescribed diagonal can
absorb arbitrarily much force energy while producing a two-support reply. -/
theorem weighted_pair_choice (d e f g limit : ℝ) (hd : 0 < d) (he : 0 < e)
    (force : f ≠ 0 ∨ g ≠ 0) (cap : 0 ≤ limit) :
    ∃ h x y : ℝ, h^2 < d*e ∧ x ≠ 0 ∧ y ≠ 0 ∧
      d*x+h*y = f ∧ h*x+e*y = g ∧ limit < f*x+g*y := by
  let D := Real.sqrt d
  let E := Real.sqrt e
  have Dpos : 0 < D := Real.sqrt_pos.2 hd
  have Epos : 0 < E := Real.sqrt_pos.2 he
  have Dsq : D^2 = d := Real.sq_sqrt hd.le
  have Esq : E^2 = e := Real.sq_sqrt he.le
  let a := f/D
  let b := g/E
  have white : a ≠ 0 ∨ b ≠ 0 := by
    rcases force with force | force
    · exact Or.inl (div_ne_zero force Dpos.ne')
    · exact Or.inr (div_ne_zero force Epos.ne')
  obtain ⟨c, hc, hx, hy, budget⟩ := pair_choice a b limit white cap
  let X := (a-c*b)/(1-c^2)
  let Y := (b-c*a)/(1-c^2)
  have eqX : X+c*Y = a := by
    dsimp [X,Y]
    field_simp [hc.ne']
    ring
  have eqY : c*X+Y = b := by
    dsimp [X,Y]
    field_simp [hc.ne']
    ring
  have energy : a*X+b*Y = (a^2-2*c*a*b+b^2)/(1-c^2) := by
    dsimp [X,Y]
    field_simp [hc.ne']
    ring
  have backa : D*a = f := by rw [mul_comm]; exact div_mul_cancel₀ _ Dpos.ne'
  have backb : E*b = g := by rw [mul_comm]; exact div_mul_cancel₀ _ Epos.ne'
  refine ⟨c*D*E, X/D, Y/E, ?_, div_ne_zero (div_ne_zero hx hc.ne') Dpos.ne',
    div_ne_zero (div_ne_zero hy hc.ne') Epos.ne', ?_, ?_, ?_⟩
  · calc
      (c*D*E)^2 = c^2*(D^2*E^2) := by ring
      _ < 1*(D^2*E^2) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = d*e := by rw [one_mul,Dsq,Esq]
  · calc
      d*(X/D)+(c*D*E)*(Y/E) = D*(X+c*Y) := by
        rw [← Dsq]
        field_simp [Dpos.ne', Epos.ne']
      _ = f := by rw [eqX,backa]
  · calc
      (c*D*E)*(X/D)+e*(Y/E) = E*(c*X+Y) := by
        rw [← Esq]
        field_simp [Dpos.ne', Epos.ne']
      _ = g := by rw [eqY,backb]
  · calc
      limit < a*X+b*Y := energy ▸ budget
      _ = f*(X/D)+g*(Y/E) := by
        dsimp [a,b]
        ring

/-- For any force with a nonzero active pair, a passive resistance can meet
that force with a response supported exactly on the pair. The other
coordinates use the prescribed diagonal and a rank-one cross block. -/
theorem first_reply {I : Type*} [Fintype I] (d e f g : ℝ) (D F : I → ℝ)
    (hd : 0 < d) (he : 0 < e) (hD : ∀ i, 0 < D i) (force : f ≠ 0 ∨ g ≠ 0) :
    ∃ h x y B : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ 0 < B ∧
      d*x+h*y = f ∧ h*x+e*y = g ∧
      (∀ i, (F i*f/B)*x+(F i*g/B)*y = F i) ∧
      ∀ (u v : ℝ) (w : I → ℝ), (u ≠ 0 ∨ v ≠ 0 ∨ ∃ i, w i ≠ 0) →
        0 < d*u^2+2*h*u*v+e*v^2 + 2*(f*u+g*v)*(∑ i, F i*w i)/B +
          ∑ i, D i*(w i)^2 := by
  let cap := ∑ i, (F i)^2 / D i
  have hc : 0 ≤ cap := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hD i).le
  obtain ⟨h,x,y,det,xne,yne,hx,hy,budget⟩ := weighted_pair_choice d e f g cap hd he force hc
  let B := f*x+g*y
  have bp : 0 < B := hc.trans_lt budget
  refine ⟨h,x,y,B,xne,yne,bp,hx,hy,?_,?_⟩
  · intro i
    calc
      _ = F i * (f*x+g*y) / B := by ring
      _ = _ := by
        change F i * B / B = F i
        exact mul_div_cancel_right₀ _ bp.ne'
  · intro u v w nonzero
    let Q := fun x y : ℝ => d*x^2+2*h*x*y+e*y^2
    have eqQ : ∀ x y : ℝ, Q x y = d*(x+h*y/d)^2+(e-h^2/d)*y^2 := by
      intro x y
      dsimp [Q]
      field_simp [hd.ne']
      ring
    have epos : 0 < e-h^2/d := sub_pos.mpr ((div_lt_iff₀ hd).mpr (by simpa [mul_comm] using det))
    have Qnonneg : ∀ x y : ℝ, 0 ≤ Q x y := by
      intro x y
      rw [eqQ]
      positivity
    have Qpos : u ≠ 0 ∨ v ≠ 0 → 0 < Q u v := by
      intro uv
      rw [eqQ]
      by_cases hv : v = 0
      · have hu := uv.resolve_right (fun h => h hv)
        simp only [hv, mul_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact mul_pos hd (sq_pos_of_ne_zero hu)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (sq_nonneg _))
          (mul_pos epos (sq_pos_of_ne_zero hv))
    by_cases nz : ∃ i, w i ≠ 0
    · let L := ∑ i, F i*w i
      have rem := schur_rank_one D F w B hD bp budget nz
      have balance : Q (u+L*x/B) (v+L*y/B) + ((∑ i, D i*(w i)^2)-L^2/B) =
          Q u v + 2*(f*u+g*v)*L/B + ∑ i, D i*(w i)^2 := by
        dsimp only [Q]
        field_simp [bp.ne']
        dsimp only [B]
        linear_combination
          (2*B*L*u+L^2*x)*hx + (2*B*L*v+L^2*y)*hy
      have positive := add_pos_of_nonneg_of_pos (Qnonneg (u+L*x/B) (v+L*y/B)) rem
      rwa [balance] at positive
    · have wz (i : I) : w i = 0 := by by_contra h; exact nz ⟨i,h⟩
      have uv : u ≠ 0 ∨ v ≠ 0 := by tauto
      simpa only [wz, mul_zero, Finset.sum_const_zero, zero_div, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using Qpos uv


end ProbePair
