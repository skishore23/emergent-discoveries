# Exact memory for chronological replay

At amplitude `2/7`, the original process emits a uniform input label for `(0,1)`, `(0,-1)`, or `(2/7,0)`. It then emits a fair bit at each stage. A zero leaves the point alone, and a one applies the scheduled operation. `H(x,y)=(x,-y)` reflects across the horizontal axis. `A(x,y)=(-x,-y)` is a half-turn. The process ends with a four-valued read whose probabilities are `((1+x),(1-x),(1+y),(1-y))/4` at point `(x,y)`.

The sampler knows the schedule and the complete target law. Between stages, it carries only its counted hidden state. It must reproduce the joint distribution of the input label, every chronological bit and the terminal read. For `H,H,A`, the three initial points serve as states through both reflections. The final half-turn sends their branch images into a triangle that still gives a three-state sampler. For `H,A,H`, the half-turn forces both horizontal signs into the next latent triangle. That triangle also contains both vertical midpoints, so it needs two vertices on one horizontal face. The next reflection transports the two-vertex requirement to the other face. Four vertices are necessary. A sampler that tracks the four square corners attains that width.

The maps commute, so matching the bits by operation gives the same terminal read law in the two schedules. Separately minimizing the width at each cut also gives three for both schedules. The exact joint sampler must use compatible state representations across all cuts.

## The result

For every finite schedule of these maps and every real amplitude `0 < a ≤ 1/2`, the least common state capacity is three if each nonterminal operation is `H`, and four otherwise. The empty schedule is included. The lower bound allows arbitrary real nonnegative probabilities and time-dependent kernels. When `a=0`, two states suffice by using the vertical endpoints. The initial midpoint is their uniform mixture, and each nonidentity branch permutes those endpoint states. This explains why the strict lower bound on `a` matters.

At any cut, the identity-only continuation exposes three independent rows in the square's affine read chart. For a three-state sampler, those rows force its hidden suffix laws into the same chart. The probability of the next bit is one half on the chart. Conditioning on the bit therefore gives the correct affine image as a mixture of points at the next cut. The identity branch propagates the three input-point obligations through earlier stages. A nonterminal half-turn then forces the incompatible face counts. The upper bounds construct normalized kernels and reconstruct every original joint probability.

## Scope and reproduction

The ordinary joint comparator is exact nonnegative tensor-train feasibility, including a formulation as linked nested triangles with the same charts. Mode ordering is an established issue in tensor trains. The classification here concerns this two-map exact replay family and keeps its chronological outputs and positivity constraints. General priority, practical memory savings and a distinct Emergent research advantage remain open. [Positive tensor trains](https://arxiv.org/abs/1907.03741) · [Tensor-train ordering](https://library.utia.cas.cz/separaty/2025/SI/tichavsky-0618543.pdf) · [Hidden Markov realization](https://researchportalplus.anu.edu.au/en/publications/realization-problem-for-hidden-markov-models/)

The proof includes an executable decision on the schedule. From the repository root, `python3 -B formal/check.py` builds the checked theorem under the pinned Lean toolchain. The publication workflow separately replays the proof in a fresh kernel. [Proof entry point](../../formal/Publication/ChronologicalReplayProof.lean) · [Decision and its correctness theorem](../../formal/Publication/ChronologicalReplay/DepthDecision.lean) · [Publication rules](../../formal/CONTRIBUTING.md)

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open scoped BigOperators

namespace ChronologicalReplay

abbrev Point := ℝ × ℝ

def north : Point := (0, 1)
def south : Point := (0, -1)

noncomputable def read (p : Point) (j : Fin 4) : ℝ :=
  if j.val = 0 then (1+p.1)/4 else
  if j.val = 1 then (1-p.1)/4 else
  if j.val = 2 then (1+p.2)/4 else (1-p.2)/4

end ChronologicalReplay

namespace ChronologicalReplay.Order

abbrev Input := Fin 3
abbrev Readout := Fin 4

def initialPoint (a : ℝ) (i : Input) : Point :=
  if i.val = 0 then north else if i.val = 1 then south else (a, 0)

/-- H is horizontal-axis reflection and A is central reversal. -/
def H (p : Point) : Point := (p.1, -p.2)
def A (p : Point) : Point := (-p.1, -p.2)

end ChronologicalReplay.Order

namespace ChronologicalReplay.Depth

/-- One typed chronological word. The head is always the earliest item. -/
inductive Word (α : Type) : ℕ → Type where
  | nil : Word α 0
  | cons {n : ℕ} (head : α) (tail : Word α n) : Word α (n+1)

inductive Map where
  | H
  | A
  deriving DecidableEq

abbrev Schedule (n : ℕ) := Word Map n
abbrev Bits (n : ℕ) := Word Bool n

def applyMark (op : Map) (on : Bool) (p : Point) : Point :=
  if on then
    match op with
    | .H => Order.H p
    | .A => Order.A p
  else p

def evolve : {n : ℕ} → Schedule n → Bits n → Point → Point
  | _, .nil, .nil, p => p
  | _, .cons op ops, .cons bit bits, p => evolve ops bits (applyMark op bit p)

/-- The native joint records the original input, every chronological mark,
and the original terminal read. Its marks are independent fair draws. -/
noncomputable def nativeJoint {n : ℕ} (ops : Schedule n) (a : ℝ)
    (i : Order.Input) (bits : Bits n) (j : Order.Readout) : ℝ :=
  read (evolve ops bits (Order.initialPoint a i)) j / (3*(2 : ℝ)^n)

structure FirstKernel (m : ℕ) where
  mass : Fin m → ℝ
  emit : Fin m → Order.Input → ℝ
  mass_nonneg : ∀ s, 0 ≤ mass s
  emit_nonneg : ∀ s i, 0 ≤ emit s i
  mass_total : ∑ s, mass s = 1
  emit_total : ∀ s, (∑ i, emit s i) = 1

structure MarkKernel (m : ℕ) where
  joint : Fin m → Bool → Fin m → ℝ
  nonneg : ∀ s b t, 0 ≤ joint s b t
  total : ∀ s, (∑ b, ∑ t, joint s b t) = 1

structure LastKernel (m : ℕ) where
  emit : Fin m → Order.Readout → ℝ
  nonneg : ∀ s j, 0 ≤ emit s j
  total : ∀ s, (∑ j, emit s j) = 1

/-- There is one kernel per stage. None takes earlier observed marks as
an extra input. A trailing depth of zero still has one hidden cut. -/
inductive Tail (m : ℕ) : ℕ → Type where
  | last (kernel : LastKernel m) : Tail m 0
  | step {n : ℕ} (kernel : MarkKernel m) (rest : Tail m n) : Tail m (n+1)

noncomputable def Tail.likelihood {m : ℕ} :
    {n : ℕ} → Tail m n → Fin m → Bits n → Order.Readout → ℝ
  | _, .last r, s, .nil, j => r.emit s j
  | _, .step k rest, s, .cons b bits, j =>
      ∑ t, k.joint s b t * rest.likelihood t bits j

structure Generator (m n : ℕ) where
  first : FirstKernel m
  tail : Tail m n

noncomputable def Generator.joint {m n : ℕ} (g : Generator m n)
    (i : Order.Input) (bits : Bits n) (j : Order.Readout) : ℝ :=
  ∑ s, g.first.mass s * g.first.emit s i * g.tail.likelihood s bits j

/-- A common capacity m at all cuts, allowing unused hidden slots. -/
def Realizes {n : ℕ} (ops : Schedule n) (a : ℝ) (m : ℕ) : Prop :=
  ∃ g : Generator m n, ∀ i bits j, g.joint i bits j = nativeJoint ops a i bits j

def LeastWidth {n : ℕ} (ops : Schedule n) (a : ℝ) (m : ℕ) : Prop :=
  Realizes ops a m ∧ ∀ k < m, ¬Realizes ops a k

/-- A is allowed only at the final position. Empty and all-H words pass. -/
def NoEarlyA : {n : ℕ} → Schedule n → Prop
  | _, .nil => True
  | k+1, .cons op tail => (0 < k → op = .H) ∧ NoEarlyA tail

/-- The minimum common capacity in the original
chronological law, over all time-dependent normalized real kernels. -/
def statement : Prop :=
  ∀ (n : ℕ) (ops : Schedule n) (a : ℝ), 0 < a → a ≤ 1/2 →
    (NoEarlyA ops → LeastWidth ops a 3) ∧
    (¬NoEarlyA ops → LeastWidth ops a 4)

end ChronologicalReplay.Depth
```

[Independent scope and significance review](../../formal/reviews/chronological-replay-memory.json)

<!-- END LEAN CLAIM -->
