import ArbitraryAffineSpec
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

namespace ArbitraryAffine

private theorem half_base {p : ℕ} (hp : 1 ≤ p) :
    2 * (p-1)^p ≤ p^p := by
  have hh := pow_add_mul_le_add_pow (a := p-1) (b := 1)
    (Nat.zero_le _) (Nat.zero_le _) p
  rw [Nat.sub_add_cancel hp, Nat.mul_one] at hh
  have hb : (p-1)^p = (p-1)^(p-1) * (p-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    rw [Nat.sub_add_cancel hp]
  calc
    2 * (p-1)^p = (p-1)^p + (p-1)^p := two_mul _
    _ ≤ (p-1)^p + p * (p-1)^(p-1) := by
      apply Nat.add_le_add_left
      rw [hb, Nat.mul_comm ((p-1)^(p-1)) (p-1)]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ p^p := hh

private theorem eight_seven_base (p : ℕ) : p * 7^(8*p) ≤ 8^(8*p) := by
  have h := Nat.pow_le_pow_left (show 2 * 7^8 ≤ 8^8 by decide) p
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  exact (Nat.mul_le_mul_right _ p.lt_two_pow_self.le).trans h

/-- Arithmetic for the two quantitative alternatives, with natural powers
throughout and the coefficient from the pinned specification. -/
theorem square_arithmetic {p a n k : ℕ} (hp : 2 ≤ p)
    (hminor : 8^k * a ≤ 7^k * p^n)
    (hmatched : a ≤ p^(9*k) * (p-1)^n) :
    a^(K p) * p^n ≤ p^(K p*n) := by
  let t := 20*p^2*k
  by_cases ht : n ≤ t
  · have hexp : 8*p*t = k*K p := by simp [t, K, pow_succ]; ring
    have hbase := Nat.pow_le_pow_left (eight_seven_base p) t
    rw [mul_pow, ← pow_mul, ← pow_mul, hexp] at hbase
    have hn : p^n * 7^(k*K p) ≤ 8^(k*K p) :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ht)).trans hbase
    have hh := Nat.pow_le_pow_left hminor (K p)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hh
    have hmul := Nat.mul_le_mul_right (p^n) hh
    have hmul' : 8^(k*K p) * (a^(K p) * p^n) ≤ 8^(k*K p) * p^(K p*n) := by
      calc
        8^(k*K p) * (a^(K p) * p^n) =
            (8^(k*K p) * a^(K p)) * p^n := by ring
        _ ≤ (7^(k*K p) * p^(n*K p)) * p^n := hmul
        _ = (p^n * 7^(k*K p)) * p^(K p*n) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hn
    exact Nat.le_of_mul_le_mul_left hmul' (Nat.pow_pos (by decide : 0 < (8 : ℕ)))
  · have ht' : 18*k*p^2 ≤ n := by
      have hh : 18*k*p^2 ≤ t := by
        calc
          18*k*p^2 = 18*(p^2*k) := by ring
          _ ≤ 20*(p^2*k) := Nat.mul_le_mul_right _ (by decide)
          _ = t := by simp [t, Nat.mul_assoc]
      exact hh.trans (Nat.le_of_lt (Nat.lt_of_not_ge ht))
    have hp2 : p^(9*k*(2*p)) ≤ 2^n := by
      have hh := Nat.pow_le_pow_left p.lt_two_pow_self.le (9*k*(2*p))
      rw [← pow_mul] at hh
      have he : p*(9*k*(2*p)) = 18*k*p^2 := by ring
      rw [he] at hh
      exact hh.trans (Nat.pow_le_pow_right (by decide) ht')
    have ha := Nat.pow_le_pow_left hmatched (2*p)
    rw [mul_pow, ← pow_mul, ← pow_mul] at ha
    have hb := Nat.pow_le_pow_left (half_base (show 1 ≤ p by omega)) (2*n)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hb
    have hprod : 2^(2*n) * a^(2*p) ≤ 2^n * p^(p*(2*n)) := by
      calc
        _ ≤ 2^(2*n) * (p^(9*k*(2*p)) * (p-1)^(n*(2*p))) :=
          Nat.mul_le_mul_left _ ha
        _ = p^(9*k*(2*p)) * (2^(2*n) * (p-1)^(p*(2*n))) := by ring
        _ ≤ _ := Nat.mul_le_mul hp2 hb
    have hcancel : 2^n * a^(2*p) ≤ p^(p*(2*n)) := by
      have he : 2^(2*n) = 2^n * 2^n := by rw [two_mul, pow_add]
      rw [he, Nat.mul_assoc] at hprod
      exact Nat.le_of_mul_le_mul_left hprod (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
    have hpower := Nat.pow_le_pow_left hcancel (80*p^2)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpower
    have he : (2*p)*(80*p^2) = K p := by simp [K]; ring
    have he' : p*(2*n)*(80*p^2) = K p*n := by simp [K]; ring
    rw [he, he'] at hpower
    have hp' : p ≤ 80*p^2 := by
      have hh : p ≤ p*p := by simpa using Nat.mul_le_mul_left p (show 1 ≤ p by omega)
      exact hh.trans (by rw [pow_two]; simpa using Nat.mul_le_mul_right (p*p) (show 1 ≤ 80 by decide))
    have hs : p^n ≤ 2^(n*(80*p^2)) := by
      have hh := Nat.pow_le_pow_left p.lt_two_pow_self.le n
      rw [← pow_mul] at hh
      exact hh.trans (Nat.pow_le_pow_right (by decide) (by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left n hp'))
    exact (Nat.mul_le_mul_left _ hs).trans (by simpa [Nat.mul_comm] using hpower)

end ArbitraryAffine
