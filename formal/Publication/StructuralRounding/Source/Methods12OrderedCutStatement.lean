import Publication.StructuralRounding.Source.Methods10CompactStatement

open scoped BigOperators

namespace Emergent.StructuralMethods.VertexCoverTransfer.OrderedCut

/-- Terminal labels decrease along a forbidden request. Labels 2, 1, 0
    correspond to first, middle, last in the ordinary cut convention. -/
abbrev Vertex (n : ℕ) := Fin 3 ⊕ Fin n
abbrev Arcs (n : ℕ) := Vertex n → Vertex n → Prop

def noDirectBackward {n : ℕ} (G : Arcs n) : Prop :=
  ∀ a b : Fin 3, b < a → ¬ G (.inl a) (.inl b)

noncomputable def incidence {n : ℕ} (G : Arcs n) (u : Fin n) : ℕ :=
  degreeAt (fun i j => i ≠ j ∧ G (.inr i) (.inr j)) u +
  degreeAt (fun i j => i ≠ j ∧ G (.inr j) (.inr i)) u

/-- A terminal-free interior walk; repetitions are allowed and charged once. -/
def backwards {n : ℕ} (G : Arcs n) (a b : Fin 3) (p : List (Fin n)) : Prop :=
  b < a ∧ List.IsChain G (.inl a :: (p.map Sum.inr ++ [.inl b]))

def avoidsBackwards {n : ℕ} (G : Arcs n) (D : Finset (Fin n)) : Prop :=
  ∀ a b p, backwards G a b p → ∃ u ∈ p.toFinset, u ∈ D

def fracOrderedCover {n : ℕ} (G : Arcs n) (x : Fin n → ℚ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ ∀ a b p, backwards G a b p → 1 ≤ ∑ u ∈ p.toFinset, x u

def labelAt {n : ℕ} (g : Fin n → Option (Fin 3)) : Vertex n → Option (Fin 3)
  | .inl a => some a
  | .inr u => g u

def orderedAction {n : ℕ} (G : Arcs n) (g : Fin n → Option (Fin 3)) : Prop :=
  ∀ i j, G i j → ∀ s t, labelAt g i = some s → labelAt g j = some t → s ≤ t

def discarded {n : ℕ} (g : Fin n → Option (Fin 3)) : Finset (Fin n) :=
  Finset.univ.filter (fun u => g u = none)

def projectAction {n N : ℕ} (owner : Fin N → Fin n) (core : Fin n ↪ Fin N)
    (f : Fin N → Option (Fin 3)) (u : Fin n) : Option (Fin 3) :=
  if u ∈ ownerDiscards owner f then none else f (core u)

/-- Exact proposed transport for feasible protected-terminal inputs. -/
def NativeCompactOrderedThreeCutTransfer : Prop :=
  ∀ (n Δ : ℕ) (G : Arcs n), noDirectBackward G →
    (∀ u, incidence G u ≤ Δ) →
    (∀ D, avoidsBackwards G D ↔ ∃ g, orderedAction G g ∧ discarded g = D) ∧
    ∃ (N d : ℕ) (w : Fin N → Word d) (q : Word d)
        (core : Fin n ↪ Fin N) (owner : Fin N → Fin n),
      N ≤ n * (10 + 6 * Δ) ∧
      d ≤ 1 + 8 * (Δ+3) * (Nat.log2 N + 1) ∧
      (∀ u, owner (core u) = u) ∧ q 0 = 0 ∧
      (∀ i (k : Fin d), (w i k.succ).val ≤ 2) ∧
      (∀ i j, i ≠ j → apart (w i) (w j)) ∧ onlyGapTwo w ∧
      (∀ i s, q ≠ shift (w i) s) ∧
      (∀ i, ∃ s, apart (shift (w i) s) q) ∧
      (∀ g, orderedAction G g →
        ∃ f, repaired w q f ∧ ownerDiscards owner f = discarded g ∧
          (∀ u, f (core u) = g u) ∧
          (∀ i, (∀ u, core u ≠ i) → ∃ s, f i = some s)) ∧
      (∀ f, repaired w q f →
        orderedAction G (projectAction owner core f) ∧
          discarded (projectAction owner core f) = ownerDiscards owner f) ∧
      (∀ a b p, backwards G a b p →
        ¬ ∃ f, repaired w q f ∧
          keptOn (Finset.univ.filter (fun i => owner i ∈ p.toFinset)) f) ∧
      (∀ x, fracOrderedCover G x →
        ∃ z, fracNativeCover w q z ∧ (∀ u, z (core u) = x u) ∧
          (∀ i, (∀ u, core u ≠ i) → z i = 0) ∧ ownerMass owner z = x) ∧
      (∀ z, fracNativeCover w q z → fracOrderedCover G (ownerMass owner z))

#check NativeCompactOrderedThreeCutTransfer

end Emergent.StructuralMethods.VertexCoverTransfer.OrderedCut
