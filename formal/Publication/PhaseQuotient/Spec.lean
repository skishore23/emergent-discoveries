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
