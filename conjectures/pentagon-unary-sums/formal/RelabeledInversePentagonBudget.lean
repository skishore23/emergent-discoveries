import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace RelabeledInverse

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

private theorem bernoulli_count (j : ℕ) : (199+j) * 199^j ≤ 199 * 200^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (199+(j+1))*199 ≤ (199+j)*200 := by omega
    calc
      (199+(j+1))*199^(j+1) = ((199+(j+1))*199)*199^j := by rw [pow_succ]; ac_rfl
      _ ≤ ((199+j)*200)*199^j := Nat.mul_le_mul_right _ hstep
      _ = ((199+j)*199^j)*200 := by ac_rfl
      _ ≤ (199*200^j)*200 := Nat.mul_le_mul_right _ ih
      _ = 199*200^(j+1) := by rw [pow_succ, mul_assoc]

private theorem amplified_base : 5 * (199 : ℕ)^800 ≤ 200^800 := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (199 : ℕ))
  calc
    (5*199^800)*199 = (5*199)*199^800 := by ac_rfl
    _ ≤ (199+800)*199^800 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 199*200^800 := bernoulli_count 800
    _ = 200^800*199 := Nat.mul_comm _ _

private theorem amplify_occupancy {d m k : ℕ}
    (h : d * 200^k ≤ 5^m * 199^k) : d^800 * 5^k ≤ 5^(800*m) := by
  have hbase : 5^k * 199^(800*k) ≤ 200^(800*k) := by
    simpa only [mul_pow, ← pow_mul] using Nat.pow_le_pow_left amplified_base k
  have hpower : d^800 * 200^(800*k) ≤ 5^(800*m) * 199^(800*k) := by
    have h' := Nat.pow_le_pow_left h 800
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h'
    simpa only [Nat.mul_comm] using h'
  have hcancel : (d^800 * 5^k) * 199^(800*k) ≤ 5^(800*m) * 199^(800*k) := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hbase).trans hpower
  exact Nat.le_of_mul_le_mul_right hcancel (Nat.pow_pos (by decide))

private theorem transport_slice {d e m k : ℕ}
    (hwindow : d * 200^k ≤ 5^m * 199^k)
    (hslice : d ≤ 5^(3*k) * e) : d^2401 ≤ e * 5^(2400*m) := by
  have hscaled : d^2400 * 5^(3*k) ≤ 5^(2400*m) := by
    have h := Nat.pow_le_pow_left (amplify_occupancy hwindow) 3
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
    rw [show 800*3 = 2400 by decide, show k*3 = 3*k by ring,
      show (800*m)*3 = 2400*m by ring] at h
    exact h
  calc
    d^2401 = d^2400 * d := by rw [show 2401 = 2400+1 by decide, pow_succ]
    _ ≤ d^2400 * (5^(3*k) * e) := Nat.mul_le_mul_left _ hslice
    _ = e * (d^2400 * 5^(3*k)) := by ac_rfl
    _ ≤ e * 5^(2400*m) := Nat.mul_le_mul_left _ hscaled

/-- The exact arithmetic from common-minor loss, a realising slice and the
locality-one bound. The proof needs no asymptotic or logarithmic conversion. -/
theorem pentagon_chord_budget {d e n m k Ls : ℕ}
    (hwindow : d * 200^k ≤ 5^m * 199^k)
    (hslice : d ≤ 5^(3*k) * e)
    (hsparse : e^Ls * 2^n ≤ 5^(Ls*n))
    (hwidth : (4*2401*Ls)*m ≤ (4*2401*Ls+1)*n) :
    d^(4*2401*Ls) * 2^n ≤ 5^((4*2401*Ls)*n) := by
  let L := 4*2401*Ls
  change d^L * 2^n ≤ 5^(L*n)
  have hcomp : d^(2401*Ls) * 2^n ≤ 5^(Ls*(n+2400*m)) := by
    have hb := Nat.pow_le_pow_left (transport_slice hwindow hslice) Ls
    rw [← pow_mul, mul_pow, ← pow_mul] at hb
    calc
      d^(2401*Ls) * 2^n ≤ (e^Ls * 5^((2400*m)*Ls)) * 2^n :=
        Nat.mul_le_mul_right _ hb
      _ = (e^Ls * 2^n) * 5^((2400*m)*Ls) := by ac_rfl
      _ ≤ 5^(Ls*n) * 5^((2400*m)*Ls) := Nat.mul_le_mul_right _ hsparse
      _ = 5^(Ls*(n+2400*m)) := by rw [← pow_add]; congr 1; ring
  have hwide : L*m ≤ L*n+n := by simpa only [L, Nat.add_mul, one_mul] using hwidth
  have hpower : 4*(Ls*(n+2400*m)) ≤ L*n+n := by
    have hsplit : 4*(Ls*(n+2400*m)) = (4*2400*Ls)*m + (4*Ls)*n := by ring
    rw [hsplit]
    rcases le_total m n with hmn | hnm
    · calc
        (4*2400*Ls)*m + (4*Ls)*n ≤ (4*2400*Ls)*n + (4*Ls)*n :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hmn) _
        _ = L*n := by dsimp [L]; ring
        _ ≤ L*n+n := Nat.le_add_right _ _
    · calc
        (4*2400*Ls)*m + (4*Ls)*n ≤ (4*2400*Ls)*m + (4*Ls)*m :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hnm) _
        _ = L*m := by dsimp [L]; ring
        _ ≤ L*n+n := hwide
  have hraised : d^L * 2^(4*n) ≤ 5^(4*(Ls*(n+2400*m))) := by
    have h' := Nat.pow_le_pow_left hcomp 4
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h'
    simpa only [L, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'
  have htwo : 5^n * 2^n ≤ (2 : ℕ)^(4*n) := by
    rw [← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (by decide) n
  have hcancel : (d^L * 2^n) * 5^n ≤ 5^(L*n) * 5^n := by
    calc
      (d^L * 2^n) * 5^n = d^L * (5^n * 2^n) := by ac_rfl
      _ ≤ d^L * 2^(4*n) := Nat.mul_le_mul_left _ htwo
      _ ≤ 5^(4*(Ls*(n+2400*m))) := hraised
      _ ≤ 5^(L*n+n) := Nat.pow_le_pow_right (by decide) hpower
      _ = 5^(L*n) * 5^n := by rw [pow_add]
  exact Nat.le_of_mul_le_mul_right hcancel (Nat.pow_pos (by decide))

end RelabeledInverse

#print axioms RelabeledInverse.pentagon_chord_budget
