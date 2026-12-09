import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Basic.Real.Basic

/-!
The original orbital proximity condition uses arbitrary translations of both
representatives, followed by arbitrarily large common translations.
The finite interval witness verifies its geometric obstruction.
-/

namespace TopologyChallenge

noncomputable section

def ProximalOrbits {X : Type*} [MetricSpace X] (move : ℝ → X → X) (x y : X) : Prop :=
  ∃ a b : ℝ, ∀ R ε : ℝ, 0 < ε →
    ∃ t : ℝ, R < |t| ∧ dist (move (t + a) x) (move (t + b) y) < ε

def PreservesProximalOrbits {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (moveX : ℝ → X → X) (moveY : ℝ → Y → Y) (h : X ≃ₜ Y) : Prop :=
  ∀ x y, ProximalOrbits moveX x y → ProximalOrbits moveY (h x) (h y)

def start (n : ℕ) : ℝ := 4 ^ (n + 1)

def movedStart (n : ℕ) : ℝ := 2 * start n - (n : ℝ) * ((n : ℝ) + 1) / 2

def blockEnd (n : ℕ) : ℝ := start n + (n : ℝ) + 1

def movedEnd (n : ℕ) : ℝ := movedStart n + (n : ℝ) + 1

def firstColor : Set ℝ := ⋃ n : ℕ, Set.Icc (start n) (blockEnd n)

def secondColor : Set ℝ := ⋃ n : ℕ, Set.Icc (movedStart n) (movedEnd n)

def EscapingOverlap (first second : Set ℝ) : Prop :=
  ∃ a b : ℝ, ∀ R : ℝ,
    ∃ u ∈ first, ∃ v ∈ second, R < |u - a| ∧ |(u - a) - (v - b)| < 1

def SeparationStatement : Prop := ¬ EscapingOverlap firstColor secondColor

end

end TopologyChallenge
