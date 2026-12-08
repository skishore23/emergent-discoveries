import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix

namespace Emergent.BoundedFanIn

structure FiniteGraph where
  Vertex : Type
  finite : Fintype Vertex
  conf : Vertex → Vertex → Prop
  refl : ∀ x, conf x x
  symm : ∀ x y, conf x y → conf y x

def Cohom (X Y : FiniteGraph) (f : X.Vertex → Y.Vertex) : Prop :=
  ∀ x y, ¬ X.conf x y → ¬ Y.conf (f x) (f y)

def strong {m : ℕ} (X : Fin m → FiniteGraph) : FiniteGraph where
  Vertex := ∀ i, (X i).Vertex
  finite := by
    letI : ∀ i, Fintype (X i).Vertex := fun i => (X i).finite
    infer_instance
  conf u v := ∀ i, (X i).conf (u i) (v i)
  refl u i := (X i).refl (u i)
  symm u v h i := (X i).symm (u i) (v i) (h i)

/-- Native fraction graph with circular nonconfusability threshold b. -/
def fraction (a b : ℕ) (hb : 0 < b) : FiniteGraph where
  Vertex := Fin a
  finite := inferInstance
  conf i j := (max i.val j.val - min i.val j.val) < b ∨
    a - (max i.val j.val - min i.val j.val) < b
  refl i := Or.inl (by simpa using hb)
  symm i j h := by simpa only [max_comm, min_comm] using h

def BelowFraction (p q : ℕ) (Y : FiniteGraph) : Prop :=
  ∃ (a b : ℕ) (hb : 0 < b), 2*b ≤ a ∧ a*q < p*b ∧ Y = fraction a b hb

end Emergent.BoundedFanIn

namespace Emergent.BoundedFanIn.NativeSumDeletion

noncomputable def sumDeletion (p q n : ℕ) (hq : 0 < q) : FiniteGraph where
  Vertex := {u : Fin n → Fin p // (∑ i, (u i).val) % p ≠ 0}
  finite := by
    classical
    exact Fintype.ofFinite _
  conf u v := ∀ i, (fraction p q hq).conf (u.val i) (v.val i)
  refl u i := (fraction p q hq).refl (u.val i)
  symm u v h i := (fraction p q hq).symm (u.val i) (v.val i) (h i)

def IsClique (X : FiniteGraph) (S : Finset X.Vertex) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, X.conf u v

/-- Ordinary nonnegative fractional clique cover, with weight zero on noncliques. -/
noncomputable def fractionalCliqueCoverCost (X : FiniteGraph) : ℝ := by
  classical
  letI : Fintype X.Vertex := X.finite
  exact sInf {t : ℝ | ∃ w : Finset X.Vertex → ℝ,
    (∀ S, 0 ≤ w S) ∧
    (∀ S, ¬ IsClique X S → w S = 0) ∧
    (∀ u : X.Vertex, 1 ≤ ∑ S, if u ∈ S then w S else 0) ∧
    t = ∑ S, w S}

/-- Row t counts the ways that a box with lower-endpoint sum t
can reach the original native sum s. -/
noncomputable def intervalBoxMatrix (p q n : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fun t s => ∑ u : Fin n → Fin q,
    if (t.val + ∑ i, (u i).val) % p = s.val then 1 else 0

noncomputable def deleteNativeSums (p q n : ℕ) (hq : 0 < q)
    (E : Finset (Fin p)) : FiniteGraph where
  Vertex := {u : Fin n → Fin p // ∀ s ∈ E, (∑ i, (u i).val) % p ≠ s.val}
  finite := by
    classical
    exact Fintype.ofFinite _
  conf u v := ∀ i, (fraction p q hq).conf (u.val i) (v.val i)
  refl u i := (fraction p q hq).refl (u.val i)
  symm u v h i := (fraction p q hq).symm (u.val i) (v.val i) (h i)

def HasUntouchedGcdClass {p : ℕ} (q : ℕ) (E : Finset (Fin p)) : Prop :=
  ∃ c : Fin (Nat.gcd p q), ∀ s ∈ E, s.val % Nat.gcd p q ≠ c.val

def NativeFractionPowerCost : Prop :=
  ∀ (p q n : ℕ) (hq : 0 < q), 2*q ≤ p → 0 < n →
    fractionalCliqueCoverCost (strong (fun _ : Fin n => fraction p q hq)) = ((p : ℝ)/q)^n

def NativeDeletedSumsFullCost : Prop :=
  ∀ (p q n : ℕ) (hq : 0 < q), 2*q ≤ p → 0 < n → ∀ E : Finset (Fin p),
    fractionalCliqueCoverCost (deleteNativeSums p q n hq E) = ((p : ℝ)/q)^n ↔
      HasUntouchedGcdClass q E

end Emergent.BoundedFanIn.NativeSumDeletion

open scoped BigOperators

namespace Emergent.BoundedFanIn

/-- An integer clique cap and a compatible source mass obstruct the target product. -/
def NativeWeightedOneFloorObstruction : Prop :=
  ∀ (p q n : ℕ), 0 < q → 2 * q ≤ p → 2 ≤ n →
    ∀ (X : FiniteGraph) (w : X.Vertex → ℕ) (C K : ℕ),
      letI : Fintype X.Vertex := X.finite
      let W := ∑ u : X.Vertex, w u
      0 < W →
      (∀ S : Finset X.Vertex, NativeSumDeletion.IsClique X S → ∑ u ∈ S, w u ≤ C) →
      p * C < q * (K + 1) →
      q ^ (n - 1) * W = p ^ (n - 1) * K →
      ∀ (A B : Fin n → ℕ) (hB : ∀ i, 0 < B i),
        (∀ i, 2 * B i ≤ A i) →
        (∀ i, q * A i ≤ p * B i) →
        (∃ i, q * A i < p * B i) →
        ¬ ∃ f : X.Vertex → (strong (fun i => fraction (A i) (B i) (hB i))).Vertex,
          Cohom X (strong (fun i => fraction (A i) (B i) (hB i))) f

/-- The original native (5/2) power with its zero-sum fiber deleted. -/
noncomputable def sumDeletionFiveHalves (n : ℕ) : FiniteGraph :=
  NativeSumDeletion.deleteNativeSums 5 2 n (by decide) {0}

/-- For every n ≥ 2, no exact n-output map exists if any target fraction is smaller. -/
def SumDeletionFiveHalvesNoNOutputs : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (A B : Fin n → ℕ) (hB : ∀ i, 0 < B i),
      (∀ i, 2 * B i ≤ A i) →
      (∀ i, 2 * A i ≤ 5 * B i) →
      (∃ i, 2 * A i < 5 * B i) →
      ¬ ∃ f : (sumDeletionFiveHalves n).Vertex →
          (strong (fun i => fraction (A i) (B i) (hB i))).Vertex,
        Cohom (sumDeletionFiveHalves n) (strong (fun i => fraction (A i) (B i) (hB i))) f

end Emergent.BoundedFanIn
