import JointCycleGood
import Mathlib.Algebra.BigOperators.Fin

open Finset

namespace JointCycle

variable {K : Type*} [Field K] {t : ℕ} [Fact t.Prime]

theorem walk_scaled (a b s : ℕ → K) (x : K) (n : ℕ)
    (hs : ∀ i < n, s (i + 1) * a i = s i) :
    s n * walk a b x n = s 0 * x + ∑ i ∈ range n, s (i + 1) * b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_succ, mul_add, ← mul_assoc, hs _ (Nat.lt_succ_self _),
      ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)), sum_range_succ, add_assoc]

omit [Field K] in
@[simp] theorem periodic_zero {l : ℕ} (a : Fin (l + 1) → K) : periodic a 0 = a 0 := by
  exact periodic_val a 0

omit [Field K] in
theorem periodic_end {l : ℕ} (a : Fin (l + 1) → K) : periodic a (l + 1) = a 0 := by
  unfold periodic
  congr 1
  apply Fin.ext
  simp

omit [Field K] in
theorem periodic_next {l : ℕ} (a : Fin (l + 1) → K) (i : Fin (l + 1)) :
    periodic a (i.val + 1) = a (next i) := rfl

def ratio {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) (i : Fin l) : K :=
  (z i).1.val / (z i).2.val

def IdentityReturn {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K) : Prop :=
  ∀ x : K, walk (periodic (goodSlope (t := t) z)) (periodic (goodShift (t := t) z)) x
    (l + 1) = x

def weight {l : ℕ} (p : Fin l → K) (v : Fin l → Alphabet K) (i : Fin l) : K :=
  (p (next i) / (v i).val) ^ (t - 1)

def additiveSum {l : ℕ} (p : Fin l → K) (v : Fin l → Alphabet K) : K :=
  ∑ i, (p i - p (next i)) * weight (t := t) p v i

theorem weighted_step {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) (p : Fin l → K)
    (i : Fin l) (hp : p i = ratio z i * p (next i)) :
    p (next i) ^ t * goodShift (t := t) z i =
      (p i - p (next i)) * weight (t := t) p (fun i => (z i).2) i := by
  let u := (z i).1.val
  let v := (z i).2.val
  let y := p (next i)
  have hv : v ≠ 0 := (z i).2.property
  have ht : t - 1 + 1 = t := Nat.sub_add_cancel (Fact.out : t.Prime).one_lt.le
  change y ^ t * ((u - v) / v ^ t) = (p i - y) * (y / v) ^ (t - 1)
  change p i = u / v * y at hp
  conv_lhs => rw [← ht, pow_succ y, pow_succ v]
  rw [hp, div_pow]
  field_simp [hv, pow_ne_zero (t - 1) hv]

/-- In normalized potential coordinates the affine return is a translation. -/
theorem walk_eq_additiveSum {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K)
    (p : Fin (l + 1) → K) (h0 : p 0 = 1)
    (hp : ∀ i, p i = ratio z i * p (next i)) (x : K) :
    walk (periodic (goodSlope (t := t) z)) (periodic (goodShift (t := t) z)) x (l + 1) =
      x + additiveSum (t := t) p (fun i => (z i).2) := by
  let a := periodic (goodSlope (t := t) z)
  let b := periodic (goodShift (t := t) z)
  let s (j : ℕ) := periodic p j ^ t
  have hscale (i : ℕ) (hi : i < l + 1) : s (i + 1) * a i = s i := by
    let j : Fin (l + 1) := ⟨i, hi⟩
    change periodic p (j.val + 1) ^ t * periodic (goodSlope (t := t) z) j.val =
      periodic p j.val ^ t
    rw [periodic_next, periodic_val, periodic_val, hp j]
    change _ * ratio z j ^ t = _
    rw [mul_pow, mul_comm]
  have h := walk_scaled a b s x (l + 1) hscale
  have he : (∑ j ∈ range (l + 1), s (j + 1) * b j) =
      additiveSum (t := t) p (fun i => (z i).2) := by
    unfold additiveSum
    rw [← Fin.sum_univ_eq_sum_range (fun j => s (j + 1) * b j)]
    apply sum_congr rfl
    intro i _
    simp only [s, b, periodic_next, periodic_val]
    exact weighted_step z p i (hp i)
  rw [he] at h
  change periodic p (l + 1) ^ t * _ = periodic p 0 ^ t * x + _ at h
  rwa [periodic_end, periodic_zero, h0, one_pow, one_mul, one_mul] at h

/-- The normalized potential is unique whenever it exists. -/
theorem normalized_potential_unique {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K)
    {p q : Fin (l + 1) → K} (hp0 : p 0 = 1) (hq0 : q 0 = 1)
    (hp : ∀ i, p i = ratio z i * p (next i))
    (hq : ∀ i, q i = ratio z i * q (next i)) : p = q := by
  let a (i : Fin (l + 1)) := (ratio z i)⁻¹
  let b (_ : Fin (l + 1)) : K := 0
  have hs (v : Fin (l + 1) → K) (hv : ∀ i, v i = ratio z i * v (next i)) :
      ∀ i, v (next i) = a i * v i + b i := by
    intro i
    have hn : ratio z i ≠ 0 := div_ne_zero (z i).1.property (z i).2.property
    simp [a, b, hv i, ← mul_assoc, inv_mul_cancel₀ hn]
  rw [trajectory_unique a b p (hs p hp), trajectory_unique a b q (hs q hq), hp0, hq0]


theorem zero_shift_walk (a : ℕ → K) (x : K) (n : ℕ) :
    walk a (fun _ => 0) x n = (∏ j ∈ range n, a j) * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [walk_succ, ih, prod_range_succ, add_zero, ← mul_assoc, mul_comm (a n)]

theorem identity_has_potential [CharP K t] {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K)
    (hz : IdentityReturn (t := t) z) :
    ∃ p : Fin (l + 1) → K, p 0 = 1 ∧ (∀ i, p i ≠ 0) ∧
      ∀ i, p i = ratio z i * p (next i) := by
  let a := periodic (goodSlope (t := t) z)
  let b := periodic (goodShift (t := t) z)
  let r := periodic (ratio z)
  have hzero : (prefixCoeffs a b (l + 1)).2 = 0 := by
    simpa [IdentityReturn, walk, a, b] using hz 0
  have hone : (prefixCoeffs a b (l + 1)).1 = 1 := by
    simpa [IdentityReturn, walk, a, b, hzero] using hz 1
  have hpow : (∏ j ∈ range (l + 1), r j) ^ t = 1 := by
    rw [prefix_slope] at hone
    rw [← prod_pow]
    exact hone
  have hprod : (∏ j ∈ range (l + 1), r j) = 1 :=
    (frobenius K t).injective (by simpa only [frobenius_def, one_pow] using hpow)
  let c (i : Fin (l + 1)) := (ratio z i)⁻¹
  let d (_ : Fin (l + 1)) : K := 0
  have hci : (∏ j ∈ range (l + 1), periodic c j) = 1 := by
    have h := prod_mul_distrib (s := range (l + 1)) (f := periodic c) (g := r)
    rw [hprod, mul_one] at h
    rw [← h]
    apply prod_eq_one
    intro j _
    exact inv_mul_cancel₀ (div_ne_zero (z _).1.property (z _).2.property)
  have hfix : walk (periodic c) (periodic d) 1 (l + 1) = 1 := by
    change walk (periodic c) (fun _ => 0) 1 (l + 1) = 1
    rw [zero_shift_walk, hci, mul_one]
  let p := (trajectoryEquiv c d).symm ⟨1, hfix⟩
  refine ⟨p.1, walk_zero _ _ _, ?_, ?_⟩
  · intro i
    change walk (periodic c) (fun _ => 0) 1 i.val ≠ 0
    rw [zero_shift_walk, mul_one]
    exact prod_ne_zero_iff.mpr fun j _ =>
      inv_ne_zero (div_ne_zero (z _).1.property (z _).2.property)
  · intro i
    have h := p.2 i
    change p.1 (next i) = (ratio z i)⁻¹ * p.1 i + 0 at h
    have hn : ratio z i ≠ 0 := div_ne_zero (z i).1.property (z i).2.property
    rw [h, add_zero, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The explicit identity-return parameters retain all choices of original right-edge symbols. -/
def IdentityParameters (K : Type*) [Field K] (t l : ℕ) :=
  {pv : (Fin (l + 1) → Alphabet K) × (Fin (l + 1) → Alphabet K) //
    (pv.1 0).val = 1 ∧ additiveSum (t := t) (fun i => (pv.1 i).val) pv.2 = 0}

def parameterOutput {l : ℕ} (p v : Fin (l + 1) → Alphabet K) :
    Fin (l + 1) → Alphabet K × Alphabet K :=
  fun i => (⟨(p i).val / (p (next i)).val * (v i).val,
    mul_ne_zero (div_ne_zero (p i).property (p (next i)).property) (v i).property⟩, v i)

theorem parameterOutput_ratio {l : ℕ} (p v : Fin (l + 1) → Alphabet K) (i : Fin (l + 1)) :
    ratio (parameterOutput p v) i = (p i).val / (p (next i)).val :=
  mul_div_cancel_right₀ _ (v i).property

/-- Identity-return outputs and normalized parameters are in exact bijection. -/
noncomputable def identityParametersEquiv [CharP K t] {l : ℕ} :
    IdentityParameters K t l ≃
      {z : Fin (l + 1) → Alphabet K × Alphabet K // IdentityReturn (t := t) z} := by
  let encode (p : IdentityParameters K t l) :
      {z : Fin (l + 1) → Alphabet K × Alphabet K // IdentityReturn (t := t) z} := by
    let z := parameterOutput p.1.1 p.1.2
    refine ⟨z, fun x => ?_⟩
    have hr (i : Fin (l + 1)) :
        (p.1.1 i).val = ratio z i * (p.1.1 (next i)).val := by
      rw [parameterOutput_ratio, div_mul_cancel₀ _ (p.1.1 (next i)).property]
    rw [walk_eq_additiveSum z _ p.2.1 hr]
    change x + additiveSum (t := t) (fun i => (p.1.1 i).val) p.1.2 = x
    rw [p.2.2, add_zero]
  apply Equiv.ofBijective encode
  · constructor
    · intro p q he
      have hz := congrArg Subtype.val he
      have hv : p.1.2 = q.1.2 := funext fun i => congrArg Prod.snd (congrFun hz i)
      have hr (w : IdentityParameters K t l) (i : Fin (l + 1)) :
          (w.1.1 i).val = ratio (parameterOutput w.1.1 w.1.2) i * (w.1.1 (next i)).val := by
        rw [parameterOutput_ratio, div_mul_cancel₀ _ (w.1.1 (next i)).property]
      have hq (i : Fin (l + 1)) :
          (q.1.1 i).val = ratio (parameterOutput p.1.1 p.1.2) i * (q.1.1 (next i)).val := by
        change parameterOutput p.1.1 p.1.2 = parameterOutput q.1.1 q.1.2 at hz
        rw [hz]
        exact hr q i
      have hpq := normalized_potential_unique (parameterOutput p.1.1 p.1.2) p.2.1 q.2.1 (hr p) hq
      exact Subtype.ext (Prod.ext (funext fun i => Subtype.ext (congrFun hpq i)) hv)
    · intro z
      obtain ⟨p, h0, hn, hp⟩ := identity_has_potential z.1 z.2
      let p' : Fin (l + 1) → Alphabet K := fun i => ⟨p i, hn i⟩
      let v := fun i => (z.1 i).2
      have he := walk_eq_additiveSum (t := t) z.1 p h0 hp 0
      rw [z.2 0, zero_add] at he
      refine ⟨⟨(p', v), h0, he.symm⟩, Subtype.ext (funext fun i => Prod.ext ?_ rfl)⟩
      apply Subtype.ext
      change p i / p (next i) * (v i).val = (z.1 i).1.val
      rw [hp i, mul_div_cancel_right₀ _ (hn _)]
      exact div_mul_cancel₀ _ (v i).property

end JointCycle
