import JointCycleGoodAggregate
import Mathlib.Algebra.Order.Ring.Abs

namespace JointCycle

/-- A finite error calculation for the identity-output count, at the scale
needed after multiplying by the squared field-size cap. -/
theorem identity_arithmetic {t n I : ℕ} (ht : 2 ≤ t) (hn : 3 ≤ n)
    (hup : I ≤ (((t ^ 3 - 1) / (t - 1)) ^ n * (t ^ 3) ^ (n - 2) +
      ((t ^ 3 - 1) / (t - 1)) * (t ^ 3 - 1) ^ (n - 1)) * (t - 1) ^ n)
    (hlo : ((t ^ 3 - 1) / (t - 1)) ^ n * (t ^ 3) ^ (n - 2) * (t - 1) ^ n ≤ I +
      (((t ^ 3 - 1) / (t - 1)) ^ n * ((n - 1) * (t ^ 3) ^ (n - 3)) +
        (n ^ 2 * ((t ^ 3 - 1) / (t - 1)) ^ (n - 1)) * (t ^ 3) ^ (n - 2)) *
        (t - 1) ^ n) :
    let Q := t ^ 3
    let N := Q - 1
    let L := N ^ n * Q ^ (n - 2)
    t * I * Q ^ 2 ≤ t * L * Q ^ 2 + Q ^ (2*n) ∧
      t * L * Q ^ 2 ≤ t * I * Q ^ 2 + (n + n ^ 2) * Q ^ (2*n) := by
  let Q := t ^ 3
  let N := Q - 1
  let d := t - 1
  let B := N / d
  let L := N ^ n * Q ^ (n - 2)
  have hd : d ∣ N := by
    dsimp [d,N,Q]
    simpa using Nat.pow_sub_one_dvd_pow_sub_one t (show 1 ∣ 3 by decide)
  have hBd : B * d = N := Nat.div_mul_cancel hd
  have hNQ : N ≤ Q := Nat.sub_le ..
  have hdt : d ≤ t := Nat.sub_le ..
  have htQ : t ≤ Q := by simpa [Q] using Nat.pow_le_pow_right (show 1 ≤ t by omega) (show 1 ≤ 3 by decide)
  have htdQ : t * d ≤ Q := by dsimp [d,Q]; exact
    (Nat.mul_le_mul_left t (Nat.sub_le t 1)).trans (by nlinarith)
  have hpow (k : ℕ) : B ^ k * d ^ k = N ^ k := by rw [← mul_pow, hBd]
  have hM : Q ^ n * Q ^ n = Q ^ (2*n) := by rw [← pow_add, two_mul]
  change I ≤ (B ^ n * Q ^ (n - 2) + B * N ^ (n - 1)) * d ^ n at hup
  change B ^ n * Q ^ (n - 2) * d ^ n ≤ I +
    (B ^ n * ((n - 1) * Q ^ (n - 3)) + n ^ 2 * B ^ (n - 1) * Q ^ (n - 2)) * d ^ n at hlo
  have hL : B ^ n * Q ^ (n - 2) * d ^ n = L := by
    rw [mul_comm (B^n), mul_assoc, hpow, mul_comm]
  have hdSplit : d ^ n = d ^ (n - 1) * d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hU : B * N ^ (n - 1) * d ^ n = N ^ n * d ^ (n - 1) := by
    rw [hdSplit]
    calc
      _ = (B * d) * N ^ (n - 1) * d ^ (n - 1) := by ring
      _ = _ := by rw [hBd, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hE1 : B ^ n * ((n - 1) * Q ^ (n - 3)) * d ^ n =
      (n - 1) * (N ^ n * Q ^ (n - 3)) := by
    calc
      _ = (n-1) * ((B^n*d^n)*Q^(n-3)) := by ring
      _ = _ := by rw [hpow]
  have hE2 : n ^ 2 * B ^ (n - 1) * Q ^ (n - 2) * d ^ n =
      n ^ 2 * (N ^ (n - 1) * Q ^ (n - 2) * d) := by
    rw [hdSplit]
    calc
      _ = n^2*((B^(n-1)*d^(n-1))*Q^(n-2)*d) := by ring
      _ = _ := by rw [hpow]
  rw [add_mul, hL, hU] at hup
  rw [hL, add_mul, hE1, hE2] at hlo
  have hUpError : t * (N ^ n * d ^ (n - 1)) * Q ^ 2 ≤ Q ^ (2*n) := by
    have he : t * d ^ (n - 1) ≤ Q ^ (n - 2) := by
      calc
        _ ≤ t * t ^ (n - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdt _)
        _ = t ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        _ ≤ t ^ (3 * (n - 2)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = _ := by rw [pow_mul]
    calc
      _ = N ^ n * ((t * d ^ (n - 1)) * Q ^ 2) := by ring
      _ ≤ Q ^ n * (Q ^ (n - 2) * Q ^ 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hNQ _) (Nat.mul_le_mul_right _ he)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega), hM]
  have hLow1 : t * ((n - 1) * (N ^ n * Q ^ (n - 3))) * Q ^ 2 ≤ n * Q ^ (2*n) := by
    calc
      _ = (n-1) * (N^n * (t * (Q^(n-3)*Q^2))) := by ring
      _ ≤ n * (Q^n * (Q * (Q^(n-3)*Q^2))) :=
        Nat.mul_le_mul (Nat.sub_le ..) (Nat.mul_le_mul (Nat.pow_le_pow_left hNQ _)
          (Nat.mul_le_mul_right _ htQ))
      _ = _ := by
        rw [← pow_add, ← pow_succ', show n - 3 + 2 + 1 = n by omega, hM]
  have hLow2 : t * (n ^ 2 * (N ^ (n - 1) * Q ^ (n - 2) * d)) * Q ^ 2 ≤
      n ^ 2 * Q ^ (2*n) := by
    calc
      _ = n^2 * (((t*d)*N^(n-1)) * (Q^(n-2)*Q^2)) := by ring
      _ ≤ n^2 * ((Q*Q^(n-1)) * (Q^(n-2)*Q^2)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul htdQ (Nat.pow_le_pow_left hNQ _)))
      _ = _ := by rw [← pow_succ', ← pow_add, Nat.sub_add_cancel (by omega),
        Nat.sub_add_cancel (by omega), hM]
  constructor
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t hup)).trans (by
      rw [mul_add, add_mul]; exact Nat.add_le_add_left hUpError _)
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t hlo)).trans (by
      rw [mul_add, add_mul, mul_add, add_mul, add_mul]
      exact Nat.add_le_add_left (Nat.add_le_add hLow1 hLow2) _)


/-- The all-good excess differs from the original input mass by a bounded
multiple of the field-size mass divided by t. -/
theorem good_numeric_bounds {t n I X D : ℕ} (ht : 2 ≤ t) (hn : 3 ≤ n)
    (hidentity : let Q := t ^ 3; let N := Q - 1; let L := N^n * Q^(n-2)
      t * I * Q^2 ≤ t * L * Q^2 + Q^(2*n) ∧
      t * L * Q^2 ≤ t * I * Q^2 + (n+n^2)*Q^(2*n))
    (hexcess : let Q := t^3; let B := (Q-1)/(t-1); let d := Q-n*(1+B)
      I*(d*(d-1)) ≤ X ∧ X ≤ I*Q^2)
    (hdiag : D + ((t^3-1) - (t^3-1)/(t-1))^n * (t^3-1)^n = (t^3-1)^(2*n)) :
    let N := t^3-1
    let M := N^(2*n)
    let H := (N - N/(t-1))^n * N^n
    let C := (20*n + n^2 + 10)*2^(2*n)
    t * (H+X) ≤ 2*t*M + C*M ∧
    2*t*M ≤ t*(H+X) + C*M ∧
    t * (I*t^3 + 2*D) ≤ C*M ∧ I*(t^3)^2 ≤ 2*(t^3)^(2*n) ∧ t*D ≤ 2*n*M := by
  let Q := t^3
  let N := Q-1
  let B := N/(t-1)
  let R := Q^(2*n)
  let M := N^(2*n)
  let H := (N-B)^n*N^n
  let e := n*(1+B)
  let d := Q-e
  let L := N^n*Q^(n-2)
  let C := (20*n+n^2+10)*2^(2*n)
  have htQ : t ≤ Q := by simpa [Q] using Nat.pow_le_pow_right (show 1 ≤ t by omega) (show 1 ≤ 3 by decide)
  have hQ : 1 ≤ Q := by omega
  have hN : N + 1 = Q := by dsimp [N]; omega
  have hNQ : N ≤ Q := Nat.sub_le ..
  have hQ2N : Q ≤ 2*N := by omega
  have htd : t ≤ 2*(t-1) := by omega
  have hdiv : (t-1) ∣ N := by
    dsimp [N,Q]
    simpa using Nat.pow_sub_one_dvd_pow_sub_one t (show 1 ∣ 3 by decide)
  have hBN : B*(t-1) = N := Nat.div_mul_cancel hdiv
  have hBt : t*B ≤ 2*N := by
    calc
      _ ≤ (2*(t-1))*B := Nat.mul_le_mul_right _ htd
      _ = 2*N := by rw [mul_assoc, mul_comm (t-1) B, hBN]
  have hB : B ≤ N := Nat.div_le_self ..
  have hRM : R ≤ 2^(2*n)*M := by
    simpa [mul_pow, R, M] using Nat.pow_le_pow_left hQ2N (2*n)
  have hLM : L*Q^2 = N^n*Q^n := by
    dsimp [L]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hM : M = N^n*N^n := by dsimp [M]; rw [two_mul,pow_add]
  have hR : R = Q^n*Q^n := by dsimp [R]; rw [two_mul,pow_add]
  change t*I*Q^2 ≤ t*L*Q^2+R ∧ t*L*Q^2 ≤ t*I*Q^2+(n+n^2)*R at hidentity
  change I*(d*(d-1)) ≤ X ∧ X ≤ I*Q^2 at hexcess
  change D+H=M at hdiag
  have htD : t*D ≤ 2*n*M := by
    have hnB : (N-B)+B=N := Nat.sub_add_cancel hB
    have he' : ((N : ℝ)^n - ((N-B : ℕ) : ℝ)^n) ≤
        (B : ℝ)*n*(N : ℝ)^(n-1) := by
      have h := abs_pow_sub_pow_le (a := (N : ℝ)) (b := ((N-B : ℕ) : ℝ)) (n := n)
      have hle : ((N-B : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N B
      have hb : (N : ℝ) - ((N-B : ℕ) : ℝ) = B := by
        rw [Nat.cast_sub hB]
        ring
      simpa [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hle n)), max_eq_left hle, hb] using h
    have hsmall : (t : ℝ) * D ≤ (2*n*M : ℕ) := by
      have hm : (D : ℝ) = ((N : ℝ)^n - ((N-B : ℕ) : ℝ)^n)*(N : ℝ)^n := by
        have hh : (D : ℝ) + (H : ℝ) = M := by exact_mod_cast hdiag
        rw [hM] at hh
        dsimp [H] at hh
        push_cast at hh
        linarith
      have hb : (t : ℝ) * B ≤ 2 * N := by exact_mod_cast hBt
      push_cast
      rw [hm, hM]
      push_cast
      calc
        _ ≤ (t : ℝ) * (((B : ℝ)*n*(N : ℝ)^(n-1)) * (N : ℝ)^n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (by positivity)) (by positivity)
        _ = ((t : ℝ)*B) * (n * ((N : ℝ)^(n-1) * (N : ℝ)^n)) := by ring
        _ ≤ (2*N : ℝ) * (n * ((N : ℝ)^(n-1) * (N : ℝ)^n)) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        _ = (2*n : ℝ) * (((N : ℝ)^(n-1)*N) * (N : ℝ)^n) := by ring
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    exact_mod_cast hsmall
  have hlead : t*L*Q^2 ≤ t*M+n*R := by
    have hle : (N : ℝ) ≤ Q := by exact_mod_cast hNQ
    have hdif : (Q : ℝ) - N = 1 := by exact_mod_cast (show Q-N=1 by omega)
    have hpow : (Q : ℝ)^n - (N : ℝ)^n ≤ (n : ℝ)*(Q : ℝ)^(n-1) := by
      have h := abs_pow_sub_pow_le (a := (Q : ℝ)) (b := (N : ℝ)) (n := n)
      simpa [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hle n)), max_eq_left hle, hdif] using h
    have hh : (t : ℝ)*(L : ℝ)*(Q : ℝ)^2 ≤ (t : ℝ)*M+n*R := by
      have hl' : (L : ℝ)*(Q : ℝ)^2 = (N : ℝ)^n*(Q : ℝ)^n := by exact_mod_cast hLM
      have hm' : (M : ℝ) = (N : ℝ)^n*(N : ℝ)^n := by exact_mod_cast hM
      have hr' : (R : ℝ) = (Q : ℝ)^n*(Q : ℝ)^n := by exact_mod_cast hR
      rw [mul_assoc, hl', hm', hr']
      have ht' : (t : ℝ) ≤ Q := by exact_mod_cast htQ
      have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (t : ℝ)*(N : ℝ)^n by positivity)
      have h' : (t : ℝ)*(N : ℝ)^n*((n : ℝ)*(Q : ℝ)^(n-1)) ≤ n*((Q : ℝ)^n*(Q : ℝ)^n) := by
        calc
          _ ≤ (Q : ℝ)*(Q : ℝ)^n*((n : ℝ)*(Q : ℝ)^(n-1)) := by
            gcongr
          _ = (n : ℝ)*(((Q : ℝ)^(n-1)*Q)*(Q : ℝ)^n) := by ring
          _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      nlinarith [hm.trans h']
    exact_mod_cast hh
  have hleadLower : t*M ≤ t*L*Q^2 := by
    rw [mul_assoc, hLM, hM]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNQ _))
  have hLcap : L*Q^2 ≤ R := by
    rw [hLM, hR]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hNQ _)
  have hJ : I*Q^2 ≤ 2*R := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<t)
    have hup := hidentity.1
    rw [mul_assoc t I, mul_assoc t L] at hup
    have hcap := Nat.mul_le_mul_left t hLcap
    change t*(L*Q^2) ≤ t*R at hcap
    have hr : R ≤ t*R := by simpa using Nat.mul_le_mul_right R (show 1≤t by omega)
    change t*(I*Q^2) ≤ t*(2*R)
    rw [two_mul  R, mul_add]
    omega
  have he : t*e ≤ (3*n)*Q := by
    dsimp [e]
    calc
      _ = n*(t+t*B) := by ring
      _ ≤ n*(Q+2*N) := Nat.mul_le_mul_left _ (Nat.add_le_add htQ hBt)
      _ ≤ n*(Q+2*Q) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hNQ) _)
      _ = _ := by ring
  have hpoint : t*Q^2 ≤ t*(d*(d-1)) + (6*n+1)*Q^2 := by
    have hd : d ≤ Q := Nat.sub_le ..
    have hd' : Q - d ≤ e := by dsimp [d]; omega
    have h1 : Q^2 ≤ d^2 + 2*Q*e := by
      have h := Nat.mul_le_mul (show Q ≤ d+e by omega) (show Q≤Q by rfl)
      have h' := Nat.mul_le_mul_left d (show Q≤d+e by omega)
      nlinarith [Nat.mul_le_mul_right e hd]
    have h2 : d^2 ≤ d*(d-1)+Q := by
      cases hd0 : d with
      | zero => simp
      | succ k =>
        rw [hd0] at hd
        simp only [pow_two, Nat.succ_sub_one]
        rw [Nat.mul_succ]
        omega
    calc
      _ ≤ t*(d^2 + 2*Q*e) := Nat.mul_le_mul_left _ h1
      _ ≤ t*(d*(d-1)+Q+2*Q*e) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 _)
      _ = t*(d*(d-1)) + t*Q + (2*Q)*(t*e) := by ring
      _ ≤ t*(d*(d-1)) + Q*Q + (2*Q)*((3*n)*Q) :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ htQ) _)
          (Nat.mul_le_mul_left _ he)
      _ = _ := by ring
  have htXup : t*X ≤ t*M + (n+1)*R := by
    have he := Nat.mul_le_mul_left t hexcess.2
    rw [← mul_assoc] at he
    rw [add_mul, one_mul]
    omega
  have htloss : t*(I*Q^2) ≤ t*X + (12*n+2)*R := by
    calc
      _ = I*(t*Q^2) := by ring
      _ ≤ I*(t*(d*(d-1))+(6*n+1)*Q^2) := Nat.mul_le_mul_left _ hpoint
      _ = t*(I*(d*(d-1)))+(6*n+1)*(I*Q^2) := by ring
      _ ≤ t*X+(6*n+1)*(2*R) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hexcess.1) (Nat.mul_le_mul_left _ hJ)
      _ = _ := by ring
  have htXlo : t*M ≤ t*X + (13*n+n^2+2)*R := by
    have hh := hidentity.2
    rw [mul_assoc t L, mul_assoc t I] at hh
    rw [mul_assoc t L] at hleadLower
    have he : (13*n+n^2+2)*R = (n+n^2)*R+(12*n+2)*R := by ring
    rw [he]
    omega
  have htSingleton : t*(I*Q+2*D) ≤ (2+4*n)*R := by
    have hr : M ≤ R := by rw [hM,hR]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hNQ _) (Nat.pow_le_pow_left hNQ _)
    have hx := Nat.mul_le_mul_right (I*Q) htQ
    have hd := htD.trans (Nat.mul_le_mul_left _ hr)
    calc
      _ = t*(I*Q)+2*(t*D) := by ring
      _ ≤ Q*(I*Q)+2*(2*n*R) := Nat.add_le_add hx (Nat.mul_le_mul_left _ hd)
      _ = I*Q^2+4*n*R := by ring
      _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_right hJ _
  have hC : (20*n+n^2+10)*R ≤ C*M := by
    dsimp [C]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hRM
  have hMR : M ≤ R := by rw [hM,hR]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hNQ _) (Nat.pow_le_pow_left hNQ _)
  have htH : t*H ≤ t*M := Nat.mul_le_mul_left _ (by omega)
  have htHlo : t*M ≤ t*H+2*n*R := by
    have hh := congrArg (fun x => t*x) hdiag
    rw [mul_add] at hh
    have h' := htD.trans (Nat.mul_le_mul_left _ hMR)
    omega
  change t*(H+X) ≤ 2*t*M+C*M ∧ 2*t*M ≤ t*(H+X)+C*M ∧ t*(I*Q+2*D) ≤ C*M ∧
    I*Q^2 ≤ 2*R ∧ t*D ≤ 2*n*M
  constructor
  · rw [mul_add]
    have h := Nat.add_le_add htH htXup
    have he := Nat.mul_le_mul_right R (show n+1 ≤ 20*n+n^2+10 by omega)
    rw [two_mul, add_mul]
    omega
  constructor
  · rw [mul_add]
    have h := Nat.add_le_add htHlo htXlo
    have he := Nat.mul_le_mul_right R (show 2*n+(13*n+n^2+2) ≤ 20*n+n^2+10 by omega)
    rw [add_mul] at he
    rw [two_mul, add_mul]
    omega
  · exact ⟨htSingleton.trans ((Nat.mul_le_mul_right R (by omega)).trans hC), hJ, htD⟩

end JointCycle
