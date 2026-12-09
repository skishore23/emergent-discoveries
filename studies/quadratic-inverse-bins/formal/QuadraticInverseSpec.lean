import ArbitraryAffineSpec

namespace QuadraticInverse

open ArbitraryAffine (Domain NativeDistinguishable Word)

noncomputable def position {p n m : ℕ} {D : Finset (Word p n)}
    (b : Domain D → Word p m) (offset : Domain D → Fin m → ℝ)
    (x : Domain D) (j : Fin m) : ℝ :=
  ((b x j).val : ℝ) / (p : ℝ) + offset x j

/-- Each native distinction must have a strict witness on one actual chart axis. -/
def Preserves {p n m : ℕ} {D : Finset (Word p n)}
    (q : ℕ) (b : Domain D → Word p m) (offset : Domain D → Fin m → ℝ) : Prop :=
  (∀ x j, 0 ≤ offset x j ∧ offset x j < 1 / (p : ℝ)) ∧
    ∀ x y : Domain D, NativeDistinguishable q x.val y.val →
      ∃ j : Fin m,
        (q : ℝ) / (p : ℝ) < |position b offset x j - position b offset y j| ∧
        |position b offset x j - position b offset y j| < 1 - (q : ℝ) / (p : ℝ)

/-- One ambient bilinear diagonal, linear part and constant agree with the inverse
on every occupied bin. -/
def HasQuadraticInverse {p n m : ℕ} {D : Finset (Word p n)}
    (b : Domain D → Word p m) : Prop :=
  ∃ (Q : Word p m →ₗ[ZMod p] (Word p m →ₗ[ZMod p] Word p n))
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n),
      ∀ x : Domain D, Q (b x) (b x) + M (b x) + a = x.val

/-- Candidate finite density inequality for a strict chart with a quadratic inverse. -/
def statement : Prop :=
  ∀ (p q : ℕ) [Fact (Nat.Prime p)], 2 ≤ q → 2 * q < p →
    ∃ L : ℕ, 1 ≤ L ∧
      ∀ (n m : ℕ), L * m ≤ (L + 1) * n →
        ∀ (D : Finset (Word p n)) (b : Domain D → Word p m)
          (offset : Domain D → Fin m → ℝ),
          HasQuadraticInverse b → Preserves q b offset →
            D.card ^ L * 2 ^ n ≤ p ^ (L * n)

end QuadraticInverse

#print QuadraticInverse.position
#print QuadraticInverse.Preserves
#print QuadraticInverse.HasQuadraticInverse
#print QuadraticInverse.statement
