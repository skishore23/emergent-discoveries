import Lean

open Lean Elab Command

/-- Audit a theorem against the exact, separately reviewed, closed proposition. -/
elab "#publication_check " result:ident " : " spec:ident : command => do
  let env ← getEnv
  let some (.defnInfo proposition) := env.find? spec.getId
    | throwErrorAt spec "expected a definition of the approved proposition"
  unless proposition.type == .sort .zero do
    throwErrorAt spec "expected a closed proposition with type Prop"
  let some (.thmInfo theoremInfo) := env.find? result.getId
    | throwErrorAt result "expected an actual theorem declaration"
  unless theoremInfo.type == .const spec.getId [] do
    throwErrorAt result "the theorem must state exactly {spec.getId}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let axioms ← Lean.collectAxioms result.getId
  let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
  unless unexpected.isEmpty do
    throwErrorAt result "unapproved transitive axioms: {unexpected}"
  logInfo m!"Publication checked {result.getId}; axioms {axioms}"
