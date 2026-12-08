import Publication.NativeFiveHalves.Cycle35UntouchedRetention

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial

variable {R : Type*} [CommRing R]

def series (u : R) (N : ℕ) : R := ∑ j ∈ Finset.range N, u^j

def prefixSeries (u : R) (N : ℕ) : R := ∑ j ∈ Finset.range N, series u j

theorem series_telescope (u : R) (N : ℕ) :
    (1-u) * series u N = 1-u^N := by
  simpa [series, mul_comm] using geom_sum_mul_neg u N

theorem prefixSeries_telescope (u : R) (N : ℕ) :
    (1-u) * prefixSeries u N = (N : R) - series u N := by
  rw [prefixSeries,Finset.mul_sum]
  simp only [series_telescope,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rfl

private theorem pow_absorb {u a : R} (h : u*a = a) (n : ℕ) : u^n*a = a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,ih,h]

theorem series_absorb {u a : R} (h : u*a = a) (N : ℕ) :
    series u N*a = (N : R)*a := by
  simp only [series, Finset.sum_mul,pow_absorb h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

def average (u : R) (N : ℕ) (invN : R) : R := invN * series u N

theorem shift_average {u : R} {N : ℕ} (invN : R) (h : u^N = 1) :
    u * average u N invN = average u N invN := by
  have he : (1-u) * average u N invN = 0 := by
    unfold average
    rw [mul_left_comm,series_telescope,h,sub_self,mul_zero]
  rw [sub_mul,one_mul,sub_eq_zero] at he
  exact he.symm

theorem average_absorb {u a invN : R} {N : ℕ} (hN : invN*(N : R) = 1) (h : u*a = a) :
    average u N invN * a = a := by
  rw [average,mul_assoc,series_absorb h,← mul_assoc,hN,one_mul]

theorem average_idempotent {u invN : R} {N : ℕ}
    (hN : invN*(N : R) = 1) (hu : u^N = 1) :
    average u N invN * average u N invN = average u N invN :=
  average_absorb hN (shift_average invN hu)

def correction (t : R) (p q P : ℕ) (ip iq iP : R) : R :=
  (1-t) * (iP * prefixSeries (t^q) P) * (1-average (t^q) P iP) +
    iq * average t p ip

def balancedProjection (t : R) (p q P : ℕ) (ip iP : R) : R :=
  1 - average (t^q) P iP + average t p ip

theorem series_mul_correction (t : R) (p q P : ℕ) (ip iq iP : R)
    (hq : iq*(q : R)=1) (hP : iP*(P : R)=1)
    (ht : t^p=1) (hu : (t^q)^P=1) :
    series t q * correction t p q P ip iq iP = balancedProjection t p q P ip iP := by
  have hd : (1-t^q) * (iP * prefixSeries (t^q) P) = 1 - average (t^q) P iP := by
    rw [mul_left_comm,prefixSeries_telescope,mul_sub,hP,average]
  have hc : series t q * (iq * average t p ip) = average t p ip := by
    rw [mul_left_comm,series_absorb (shift_average ip ht),← mul_assoc,hq,one_mul]
  have he := average_idempotent hP hu
  unfold correction balancedProjection
  rw [mul_add,hc,← mul_assoc,← mul_assoc,mul_comm (series t q) (1-t),series_telescope,hd]
  linear_combination he

theorem projection_idempotent (t : R) (p q P : ℕ) (ip iP : R)
    (hp : ip*(p : R)=1) (hP : iP*(P : R)=1)
    (ht : t^p=1) (hu : (t^q)^P=1) :
    balancedProjection t p q P ip iP * balancedProjection t p q P ip iP =
      balancedProjection t p q P ip iP := by
  have hE := average_idempotent hP hu
  have hC := average_idempotent hp ht
  have hEC := average_absorb hP (pow_absorb (shift_average ip ht) q)
  unfold balancedProjection
  linear_combination hE + hC - 2*hEC

theorem power_mul_correction (t : R) (p q P n : ℕ) (ip iq iP : R)
    (hp : ip*(p : R)=1) (hq : iq*(q : R)=1) (hP : iP*(P : R)=1)
    (ht : t^p=1) (hu : (t^q)^P=1) (hn : 0 < n) :
    (series t q)^n * (correction t p q P ip iq iP)^n = balancedProjection t p q P ip iP := by
  rw [← mul_pow,series_mul_correction t p q P ip iq iP hq hP ht hu]
  let e := balancedProjection t p q P ip iP
  have he : e*e=e := projection_idempotent t p q P ip iP hp hP ht hu
  change e^n = e
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  clear hn
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,he]

#print axioms power_mul_correction

end Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial
