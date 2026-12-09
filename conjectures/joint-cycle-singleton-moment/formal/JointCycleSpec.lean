import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pi

namespace JointCycle

universe u

abbrev Alphabet (K : Type u) [Zero K] := {x : K // x ≠ 0}

def rowMap {K : Type u} [Field K] (t : ℕ) (a : Alphabet K) (x : K) : K :=
  x + a.val * x ^ t

/-- Goodness is tested on the entire field. -/
def Good {K : Type u} [Field K] (t : ℕ) (a : Alphabet K) : Prop :=
  Function.Injective (rowMap t a)

noncomputable def goodEquiv {K : Type u} [Field K] [Fintype K]
    {t : ℕ} {a : Alphabet K} (h : Good t a) : K ≃ K :=
  Equiv.ofBijective (rowMap t a) ⟨h, Finite.surjective_of_injective h⟩

/-- The original shared table on the nonzero alphabet. -/
noncomputable def localTable {K : Type u} [Field K] [Fintype K]
    (t : ℕ) [Fact (Nat.Prime t)] (a y : Alphabet K) : Alphabet K := by
  classical
  exact if h : Good t a then
    ⟨(goodEquiv h).symm y.val, by
      intro hzero
      have he := (goodEquiv h).apply_symm_apply y.val
      change rowMap t a ((goodEquiv h).symm y.val) = y.val at he
      rw [hzero] at he
      exact y.property (by simpa [rowMap, zero_pow (Fact.out : Nat.Prime t).ne_zero] using he.symm)⟩
  else
    ⟨a.val * y.val, mul_ne_zero a.property y.property⟩

abbrev Assignment (A : Type u) (l : ℕ) := (Fin l → A) × (Fin l → A)

def next {l : ℕ} (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- At each right vertex, list the values from left vertices i and i+1 in that order. -/
def output {A : Type u} {l : ℕ} (f : A → A → A)
    (input : Assignment A l) : Fin l → A × A :=
  fun i => (f (input.1 i) (input.2 i), f (input.1 (next i)) (input.2 i))

def fiber {A : Type u} [Fintype A] [DecidableEq A] {l : ℕ}
    (f : A → A → A) (z : Fin l → A × A) : Finset (Assignment A l) :=
  Finset.univ.filter fun x => output f x = z

/-- Count each original assignment whose full output fiber has size other than one. -/
def singletonDeficit {A : Type u} [Fintype A] [DecidableEq A]
    (f : A → A → A) (l : ℕ) : ℕ :=
  ((Finset.univ : Finset (Assignment A l)).filter
    fun x => (fiber f (output f x)).card ≠ 1).card

/-- Count ordered equal-output pairs of original assignments, including identical pairs. -/
def secondMoment {A : Type u} [Fintype A] [DecidableEq A]
    (f : A → A → A) (l : ℕ) : ℕ :=
  ((Finset.univ : Finset (Assignment A l × Assignment A l)).filter
    fun xy => output f xy.1 = output f xy.2).card

def statement : Prop :=
  ∀ l : ℕ, 3 ≤ l → ∃ C : ℕ,
    ∀ (t : ℕ) (K : Type u) [Fact (Nat.Prime t)] [Field K] [Fintype K]
      [DecidableEq K] [CharP K t],
      Fintype.card K = t ^ 3 →
      let f := localTable (K := K) t
      let mass := (t ^ 3 - 1) ^ (2 * l)
      t * singletonDeficit f l ≤ C * mass ∧
        t * secondMoment f l - 2 * t * mass ≤ C * mass ∧
        2 * t * mass - t * secondMoment f l ≤ C * mass

end JointCycle
