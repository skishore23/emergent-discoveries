import Mathlib.FieldTheory.Finite.Basic

namespace TraceShiftRelay

universe u

def localTable {K : Type u} [Field K] (p : ℕ) (c x y : K) : K :=
  (x ^ p - x + c) * y + x

/-- The original ordered grid, with one shared binary function and repeated inputs allowed. -/
def output {K : Type u} (f : K → K → K) {r k : ℕ}
    (input : (Fin r → K) × (Fin k → K)) : Fin r → Fin k → K :=
  fun i j => f (input.1 i) (input.2 j)

def statement : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K]
    (p r k : ℕ) [Fact (Nat.Prime p)] [CharP K p] (c : K),
    2 ≤ r → 2 ≤ k → (∀ x : K, x ^ p - x + c ≠ 0) →
      let q := Fintype.card K
      (Finset.univ.image (output (r := r) (k := k) (localTable p c))).card =
        q ^ r + (q ^ r - (q - 1) * p ^ (r - 1)) * (q ^ k - q)

end TraceShiftRelay
