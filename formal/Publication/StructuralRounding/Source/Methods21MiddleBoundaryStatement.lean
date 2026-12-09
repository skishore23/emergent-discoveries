import Publication.StructuralRounding.Source.Methods08VertexCoverStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.MiddleBoundary

abbrev Core (a c : ℕ) := Fin a ⊕ (Unit ⊕ Fin c)

def leftCore {a c : ℕ} (i : Fin a) : Core a c := .inl i
def middleCore (a c : ℕ) : Core a c := .inr (.inl ())
def rightCore {a c : ℕ} (k : Fin c) : Core a c := .inr (.inr k)

def keptCoreSet {a c N : ℕ} (core : Core a c ↪ Fin N) (S : Finset (Core a c)) :
    Finset (Fin N) :=
  (Finset.univ \ Finset.univ.map core) ∪ S.map core

def canRetain {a c N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (core : Core a c ↪ Fin N) (S : Finset (Core a c)) : Prop :=
  ∃ f, repaired w q f ∧ keptOn (keptCoreSet core S) f

structure ProtectedMiddleGuard {a c N d : ℕ} (w : Fin N → Word d)
    (q : Word d) (core : Core a c ↪ Fin N) : Prop where
  phase_zero : ∀ i j, i ≠ j → apart (w i) (w j)
  outside_distinct : ∀ i s, q ≠ shift (w i) s
  left_phase : ∀ i s, apart (shift (w (core (leftCore i))) s) q ↔ s = 2
  right_phase : ∀ k s, apart (shift (w (core (rightCore k))) s) q ↔ s = 0
  retain_left_middle : ∀ i : Fin a, canRetain w q core {leftCore i,middleCore a c}
  retain_middle_right : ∀ k : Fin c, canRetain w q core {middleCore a c,rightCore k}
  retain_outer : ∀ (i : Fin a) (k : Fin c), canRetain w q core {leftCore i,rightCore k}

def tripleBlocked {a c N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (core : Core a c ↪ Fin N) (i : Fin a) (k : Fin c) : Prop :=
  ¬ canRetain w q core {leftCore i,middleCore a c,rightCore k}

/-- Proposed two-rectangle bound with arbitrary retained native auxiliaries. -/
def NativeProtectedMiddleRectangleBound : Prop :=
  ∀ (a c N d : ℕ) (w : Fin N → Word d) (q : Word d) (core : Core a c ↪ Fin N),
    ProtectedMiddleGuard w q core →
    ∃ (L : Fin 2 → Fin a → Prop) (R : Fin 2 → Fin c → Prop),
      (∀ i, L 1 i → L 0 i) ∧ (∀ k, R 0 k → R 1 k) ∧
      ∀ i k, tripleBlocked w q core i k ↔ ∃ t : Fin 2, L t i ∧ R t k

/-- Proposed literal impossibility for the three-corner staircase. -/
def NativeProtectedMiddleThreeCornerImpossible : Prop :=
  ¬ ∃ (N d : ℕ) (w : Fin N → Word d) (q : Word d) (core : Core 3 3 ↪ Fin N),
    ProtectedMiddleGuard w q core ∧
      ∀ i k : Fin 3, tripleBlocked w q core i k ↔ 2 ≤ i.val+k.val

#check NativeProtectedMiddleRectangleBound
#check NativeProtectedMiddleThreeCornerImpossible

end Emergent.StructuralMethods.VertexCoverTransfer.MiddleBoundary
