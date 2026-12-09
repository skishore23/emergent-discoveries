import QuadraticInverseSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace RelabeledInverse

open ArbitraryAffine (Domain Word)

abbrev UnaryTerms (p n m : ℕ) := Fin m → ZMod p → Word p n

/-- Each summand reads one original physical bin label. -/
def unaryDecoder {p n m : ℕ} (a : Word p n) (g : UnaryTerms p n m)
    (y : Word p m) : Word p n :=
  a + ∑ j : Fin m, g j (y j)

def HasUnarySumInverse {p n m : ℕ} {D : Finset (Word p n)}
    (b : Domain D → Word p m) : Prop :=
  ∃ (a : Word p n) (g : UnaryTerms p n m), ∀ x : Domain D,
    unaryDecoder a g (b x) = x.val

/-- These labels are available to the decoder. The physical bin map remains
the input to the original strict position predicate. -/
def relabelBins {p n m : ℕ} {D : Finset (Word p n)}
    (π : Fin m → (ZMod p ≃ ZMod p)) (b : Domain D → Word p m)
    (x : Domain D) : Word p m :=
  fun j => π j (b x j)

def HasRelabeledQuadraticInverse {p n m : ℕ} {D : Finset (Word p n)}
    (b : Domain D → Word p m) : Prop :=
  ∃ π : Fin m → (ZMod p ≃ ZMod p),
    QuadraticInverse.HasQuadraticInverse (relabelBins π b)

/-- Near-equal-width density claim for a physical unary-sum inverse. -/
def unarySumStatement : Prop :=
  ∀ (p q : ℕ) [Fact (Nat.Prime p)], 2 ≤ q → 2 * q < p →
    ∃ L : ℕ, 1 ≤ L ∧
      ∀ (n m : ℕ), L * m ≤ (L + 1) * n →
        ∀ (D : Finset (Word p n)) (b : Domain D → Word p m)
          (offset : Domain D → Fin m → ℝ),
          HasUnarySumInverse b → QuadraticInverse.Preserves q b offset →
            D.card ^ L * 2 ^ n ≤ p ^ (L * n)

/-- Near-equal-width density claim for a quadratic inverse in permuted labels. -/
def relabeledQuadraticStatement : Prop :=
  ∀ (p q : ℕ) [Fact (Nat.Prime p)], 2 ≤ q → 2 * q < p →
    ∃ L : ℕ, 1 ≤ L ∧
      ∀ (n m : ℕ), L * m ≤ (L + 1) * n →
        ∀ (D : Finset (Word p n)) (b : Domain D → Word p m)
          (offset : Domain D → Fin m → ℝ),
          HasRelabeledQuadraticInverse b → QuadraticInverse.Preserves q b offset →
            D.card ^ L * 2 ^ n ≤ p ^ (L * n)

end RelabeledInverse

#print QuadraticInverse.Preserves
#print QuadraticInverse.position
#print QuadraticInverse.HasQuadraticInverse
#print ArbitraryAffine.NativeDistinguishable
#print ArbitraryAffine.cyclicDistance
#print RelabeledInverse.unaryDecoder
#print RelabeledInverse.HasUnarySumInverse
#print RelabeledInverse.relabelBins
#print RelabeledInverse.HasRelabeledQuadraticInverse
#print RelabeledInverse.unarySumStatement
#print RelabeledInverse.relabeledQuadraticStatement
