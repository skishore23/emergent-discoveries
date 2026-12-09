import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic

namespace PrimeAffine

abbrev Word (p n : ℕ) := Fin n → ZMod p

/-- The distance around the native cycle, computed from a modular difference. -/
def cyclicDistance {p : ℕ} (a : ZMod p) : ℕ :=
  min a.val (p - a.val)

def NativeDistinguishable {p n : ℕ} (q : ℕ) (x y : Word p n) : Prop :=
  ∃ i : Fin n, q ≤ cyclicDistance (y i - x i)

/-- Membership uses the translate of the given source direction submodule. -/
def Domain {p n : ℕ} (x₀ : Word p n) (V : Submodule (ZMod p) (Word p n)) :=
  {x : Word p n // x - x₀ ∈ V}

/-- The bins are affine in the direction from the chosen source origin. -/
def bin {p n m : ℕ} {x₀ : Word p n} {V : Submodule (ZMod p) (Word p n)}
    (b : Word p m) (L : V →ₗ[ZMod p] Word p m) (x : Domain x₀ V) : Word p m :=
  b + L ⟨x.val - x₀, x.property⟩

noncomputable def position {p n m : ℕ} {x₀ : Word p n} {V : Submodule (ZMod p) (Word p n)}
    (b : Word p m) (L : V →ₗ[ZMod p] Word p m)
    (offset : Domain x₀ V → Fin m → ℝ) (x : Domain x₀ V) (i : Fin m) : ℝ :=
  ((bin b L x i).val : ℝ) / (p : ℝ) + offset x i

/-- For representatives in the unit half-open interval, the open interval
for the absolute difference expresses circular distance strictly above q/p. -/
def Preserves {p n m : ℕ} {x₀ : Word p n} {V : Submodule (ZMod p) (Word p n)}
    (q : ℕ) (b : Word p m) (L : V →ₗ[ZMod p] Word p m)
    (offset : Domain x₀ V → Fin m → ℝ) : Prop :=
  (∀ x i, 0 ≤ offset x i ∧ offset x i < 1 / (p : ℝ)) ∧
    ∀ x y : Domain x₀ V, NativeDistinguishable q x.val y.val →
      ∃ i : Fin m,
        (q : ℝ) / (p : ℝ) < |position b L offset x i - position b L offset y i| ∧
        |position b L offset x i - position b L offset y i| < 1 - (q : ℝ) / (p : ℝ)

/-- The affine chart obstruction in additive form. -/
def statement : Prop :=
  ∀ (p q n m : ℕ) [Fact (Nat.Prime p)], 2 ≤ q → 2 * q < p →
    ∀ (x₀ : Word p n) (V : Submodule (ZMod p) (Word p n))
      (b : Word p m) (L : V →ₗ[ZMod p] Word p m)
      (offset : Domain x₀ V → Fin m → ℝ),
      Preserves q b L offset →
      let d := Module.finrank (ZMod p) V
      d ≤ m ∧ m + (4 * p * q) * d ≤ (4 * p * q) * m

/-- All coordinates have native distance at most q from zero, with at most
one at distance exactly q. At the prime boundary the exceptions are ±q. -/
def AtMostOneThreshold {p m : ℕ} (q : ℕ) (w : Word p m) : Prop :=
  (∀ i, cyclicDistance (w i) ≤ q) ∧
    ∀ i j, cyclicDistance (w i) = q → cyclicDistance (w j) = q → i = j

/-- Matrix form of the width bound. A is the parity check and Λ restricts on
its kernel to the inverse bin map, viewed in the ambient source word space. -/
def matrixStatement : Prop :=
  ∀ (p q n m r : ℕ) [Fact (Nat.Prime p)], 2 ≤ q → 2 * q < p →
    ∀ (A : Word p m →ₗ[ZMod p] Word p r) (Λ : Word p m →ₗ[ZMod p] Word p n),
      (∀ w, A w = 0 → Λ w = 0 → w = 0) →
      (∀ w, A w = 0 → AtMostOneThreshold q w →
        ∀ i, cyclicDistance (Λ w i) < q) →
      m ≤ (4 * p * q) * r

end PrimeAffine
