# Exact obstructions to phase-state identification

Suppose an original repair is feasible when a particular set of owners is retained. An identification of two phase thresholds may create a contradictory path in the reduced graph. Label each added edge by the identification that enables it. The labels along a false contradictory path form an obstruction. Every proposed identification set containing those labels recreates the same false contradiction on the same original action.

The Lean claim states the converse as well. For every retained set, reachability after adding the enabled edges implies native reachability exactly when every obstruction contains a disabled label. Adding edges always preserves a native path. Minimizing obstruction label sets yields a hypergraph, and the thresholds to keep separate must hit every minimal obstruction. The paper specialization identifies thresholds by adding a lower-to-upper edge when the upper-to-lower implication already exists. A native phase assignment checks the positive side of a counterexample in the original variables.

This result classifies the specified edge-identification quotients. Other representations may keep different information. The [mark-count extension](../../conjectures/phase-quotient-mark-count/README.md) has a paper proof and exact finite tests, with its separate Lean claim pending. The [representation-recovery experiments](../../archive/rounding-research/README.md#representation-recovery) report the observed behavior against ordinary exact decomposition and counterexample selection.

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
namespace Emergent.RepresentationObstruction

universe u v
variable {Vertex : Type u} {Action : Type v}

inductive Path (edge : Vertex → Vertex → Prop) (s : Vertex) : Vertex → Prop
  | nil : Path edge s s
  | step {x y} : Path edge s x → edge x y → Path edge s y

inductive LabelledPath (native : Vertex → Vertex → Prop)
    (extra : Action → Vertex → Vertex → Prop) (s : Vertex) :
    Vertex → List Action → Prop
  | nil : LabelledPath native extra s s []
  | nativeStep {x y used} :
      LabelledPath native extra s x used → native x y →
      LabelledPath native extra s y used
  | extraStep {x y used a} :
      LabelledPath native extra s x used → extra a x y →
      LabelledPath native extra s y (a :: used)

/-- Every path is enabled exactly when all its extra steps are enabled. -/
def ExactPathLabels (native : Vertex → Vertex → Prop)
    (extra : Action → Vertex → Vertex → Prop) (enabled : Action → Prop)
    (s t : Vertex) : Prop :=
  Path (fun x y => native x y ∨ ∃ a, enabled a ∧ extra a x y) s t ↔
    ∃ used, LabelledPath native extra s t used ∧ ∀ a, a ∈ used → enabled a

/-- Exactness means preserving native path decisions for every retained set. -/
def Safe (native : (Action → Prop) → Vertex → Vertex → Prop)
    (extra : (Action → Prop) → Action → Vertex → Vertex → Prop)
    (enabled : Action → Prop) (s t : Vertex) : Prop :=
  ∀ retained,
    Path (fun x y => native retained x y ∨ ∃ a, enabled a ∧ extra retained a x y) s t →
      Path (native retained) s t

def Obstruction (native : (Action → Prop) → Vertex → Vertex → Prop)
    (extra : (Action → Prop) → Action → Vertex → Vertex → Prop)
    (s t : Vertex) (retained : Action → Prop) (used : List Action) : Prop :=
  LabelledPath (native retained) (extra retained) s t used ∧
    ¬ Path (native retained) s t

def ExactObstructionLanguage (native : (Action → Prop) → Vertex → Vertex → Prop)
    (extra : (Action → Prop) → Action → Vertex → Vertex → Prop)
    (enabled : Action → Prop) (s t : Vertex) : Prop :=
  Safe native extra enabled s t ↔
    ∀ retained used, Obstruction native extra s t retained used →
      ∃ a, a ∈ used ∧ ¬ enabled a

def statement : Prop :=
  ∀ (Vertex Action : Type) (native : (Action → Prop) → Vertex → Vertex → Prop)
    (extra : (Action → Prop) → Action → Vertex → Vertex → Prop)
    (enabled : Action → Prop) (s t : Vertex),
    ExactObstructionLanguage native extra enabled s t

end Emergent.RepresentationObstruction
```

[Independent scope and significance review](../../formal/reviews/phase-quotient-obstruction.json)

<!-- END LEAN CLAIM -->
