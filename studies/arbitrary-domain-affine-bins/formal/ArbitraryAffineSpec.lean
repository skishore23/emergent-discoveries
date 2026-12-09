import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic

namespace ArbitraryAffine

abbrev Word (p n : ℕ) := Fin n → ZMod p

def cyclicDistance {p : ℕ} (a : ZMod p) : ℕ :=
  min a.val (p - a.val)

def NativeDistinguishable {p n : ℕ} (q : ℕ) (x y : Word p n) : Prop :=
  ∃ i : Fin n, q ≤ cyclicDistance (y i - x i)

abbrev Domain {p n : ℕ} (D : Finset (Word p n)) :=
  {x : Word p n // x ∈ D}

def bin {p n m : ℕ} {D : Finset (Word p n)}
    (b : Word p m) (L : Word p n →ₗ[ZMod p] Word p m) (x : Domain D) : Word p m :=
  b + L x.val

noncomputable def position {p n m : ℕ} {D : Finset (Word p n)}
    (b : Word p m) (L : Word p n →ₗ[ZMod p] Word p m)
    (offset : Domain D → Fin m → ℝ) (x : Domain D) (i : Fin m) : ℝ :=
  ((bin b L x i).val : ℝ) / (p : ℝ) + offset x i

/-- Source nonedges must have a strictly separating target coordinate. -/
def Preserves {p n m : ℕ} {D : Finset (Word p n)}
    (q : ℕ) (b : Word p m) (L : Word p n →ₗ[ZMod p] Word p m)
    (offset : Domain D → Fin m → ℝ) : Prop :=
  (∀ x i, 0 ≤ offset x i ∧ offset x i < 1 / (p : ℝ)) ∧
    ∀ x y : Domain D, NativeDistinguishable q x.val y.val →
      ∃ i : Fin m,
        (q : ℝ) / (p : ℝ) < |position b L offset x i - position b L offset y i| ∧
        |position b L offset x i - position b L offset y i| < 1 - (q : ℝ) / (p : ℝ)

def K (p : ℕ) : ℕ := 160 * p ^ 3

/-- Equal-width density bound for an invertible ambient linear part. -/
def squareStatement : Prop :=
  ∀ (p q n : ℕ) [Fact (Nat.Prime p)], 2 ≤ q → 2 * q < p →
    ∀ (D : Finset (Word p n)) (b : Word p n)
      (L : Word p n ≃ₗ[ZMod p] Word p n) (offset : Domain D → Fin n → ℝ),
      Preserves q b L.toLinearMap offset →
        D.card ^ K p * p ^ n ≤ p ^ (K p * n)

/-- One arithmetic bound for every input and output width and every ambient linear part. -/
def rectangularStatement : Prop :=
  ∀ (p q n m : ℕ) [Fact (Nat.Prime p)], 2 ≤ q → 2 * q < p →
    ∀ (D : Finset (Word p n)) (b : Word p m)
      (L : Word p n →ₗ[ZMod p] Word p m) (offset : Domain D → Fin m → ℝ),
      Preserves q b L offset →
        D.card ^ (2 * K p) * p ^ n * q ^ (K p * m) ≤
          p ^ (K p * (n + m)) * q ^ (K p * n)

end ArbitraryAffine

#print ArbitraryAffine.Domain
#print ArbitraryAffine.cyclicDistance
#print ArbitraryAffine.NativeDistinguishable
#print ArbitraryAffine.bin
#print ArbitraryAffine.position
#print ArbitraryAffine.Preserves
#print ArbitraryAffine.K
#print ArbitraryAffine.squareStatement
#print ArbitraryAffine.rectangularStatement
