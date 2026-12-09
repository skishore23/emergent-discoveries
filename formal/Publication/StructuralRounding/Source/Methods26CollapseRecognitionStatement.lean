import Publication.StructuralRounding.Source.Methods14MixedStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

open scoped BigOperators

structure SimplePath {n : ℕ} (A : Fin n → Fin n → Prop) (s t : Fin n) where
  length : ℕ
  vertex : Fin (length + 1) ↪ Fin n
  first : vertex 0 = s
  last : vertex (Fin.last length) = t
  step : ∀ i : Fin length, A (vertex i.castSucc) (vertex i.succ)

def ShortcutFree {n : ℕ} {A : Fin n → Fin n → Prop} {s t : Fin n}
    (P : SimplePath A s t) : Prop :=
  ∀ i j : Fin (P.length + 1), i.val + 1 < j.val → ¬ A (P.vertex i) (P.vertex j)

def DisjointPaths {n : ℕ} (A : Fin n → Fin n → Prop) (a b c e : Fin n) : Prop :=
  ∃ (P : SimplePath A a b) (Q : SimplePath A c e), ∀ i j, P.vertex i ≠ Q.vertex j

def projected {N d : ℕ} (w : Fin N → Word d) (x y : Fin N) : Prop :=
  Mixed.directedGap 2 w x y ∨ Mixed.directedGap 3 w x y

def literalGuard {N d : ℕ} (w : Fin N → Word d) (q : Word d) (s t : Fin N) : Prop :=
  s ≠ t ∧ (∀ i j, i ≠ j → apart (w i) (w j)) ∧
  (∀ x a, q ≠ shift (w x) a) ∧
  (∀ a, apart (shift (w s) a) q ↔ a = 2) ∧
  (∀ a, apart (shift (w t) a) q ↔ a = 0) ∧
  (∀ x, x ≠ s → x ≠ t → ∀ a, apart (shift (w x) a) q)

def PathConflict {N d : ℕ} (w : Fin N → Word d) (s t : Fin N)
    (S : Finset (Fin N)) : Prop :=
  ∃ P : SimplePath (projected w) s t, ∀ i, P.vertex i ∈ S

def CollapseFailure {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (s t : Fin N) : Prop :=
  ∃ S : Finset (Fin N), s ∈ S ∧ t ∈ S ∧ PathConflict w s t S ∧
    ∃ f, repaired w q f ∧ keptOn S f

def ShortcutCertificate {N d : ℕ} (w : Fin N → Word d) (s t : Fin N) : Prop :=
  ∃ P : SimplePath (projected w) s t, ShortcutFree P ∧
    ∃ i j : Fin P.length, i < j ∧
      Mixed.directedGap 3 w (P.vertex i.castSucc) (P.vertex i.succ) ∧
      Mixed.directedGap 3 w (P.vertex j.castSucc) (P.vertex j.succ)

def discardPrice {N : ℕ} (p : Fin N → ℚ) (D : Finset (Fin N)) : ℚ :=
  ∑ x ∈ D, p x

def PositivePriceFailure {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (s t : Fin N) : Prop :=
  ∃ (p : Fin N → ℚ) (D : Finset (Fin N)) (f : Fin N → Option (Fin 3)),
    (∀ x, 0 < p x) ∧ s ∉ D ∧ t ∉ D ∧ repaired w q f ∧
    (∀ x, f x = none ↔ x ∈ D) ∧
    ∀ C : Finset (Fin N), s ∉ C → t ∉ C →
      (¬ PathConflict w s t (Finset.univ \ C)) → discardPrice p D < discardPrice p C

def NativeCollapseCertificates : Prop :=
  ∀ (N d : ℕ) (w : Fin N → Word d) (q : Word d) (s t : Fin N),
    literalGuard w q s t →
    (CollapseFailure w q s t ↔ ShortcutCertificate w s t) ∧
    (CollapseFailure w q s t ↔ PositivePriceFailure w q s t)

abbrev Token (n : ℕ) := Fin n ⊕ ((Fin n × Fin n × Fin 6) ⊕ (Fin 5 ⊕ Fin 6))

def old {n : ℕ} (u : Fin n) : Token n := .inl u
def wire {n : ℕ} (u v : Fin n) (j : Fin 6) : Token n := .inr (.inl (u,v,j))
def bridge {n : ℕ} (j : Fin 5) : Token n := .inr (.inr (.inl j))
def tail {n : ℕ} (j : Fin 6) : Token n := .inr (.inr (.inr j))
def sink (n : ℕ) : Token n := tail 5

def axis {n : ℕ} : Token n → Fin 7
  | .inl _ => 0
  | .inr (.inl (_,_,j)) => Fin.ofNat 7 (2 * (j.val + 1))
  | .inr (.inr (.inl j)) => ([3,6,1,3,5] : List (Fin 7)).getD j.val 0
  | .inr (.inr (.inr j)) => Fin.ofNat 7 (2 * (j.val + 1))

def consecutive {α : Type} (xs : List α) (x y : α) : Prop :=
  ∃ u v : List α, xs = u ++ (x :: y :: v)

def host {n : ℕ} (A : Fin n → Fin n → Prop) (b c e : Fin n)
    (x y : Token n) : Prop :=
  (∃ u v, u ≠ v ∧ A u v ∧
    consecutive ([old u] ++ List.ofFn (wire u v) ++ [old v]) x y) ∨
  consecutive ([old b] ++ List.ofFn bridge ++ [old c]) x y ∨
  consecutive ([old e] ++ List.ofFn tail) x y

def pairCoordinate {N : ℕ} (u v : Fin N) : Fin (N*N + 2) :=
  Fin.ofNat (N*N + 2) (2 + u.val * N + v.val)

def NativeDisjointPathsReduction : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → Prop) (a b c e : Fin n),
    ([a,b,c,e] : List (Fin n)).Nodup →
    let N := n + 6*n*n + 11
    let d := N*N + 1
    ∃ (enc : Token n ≃ Fin N) (w : Fin N → Word d) (q : Word d),
      let s := enc (old a)
      let t := enc (sink n)
      let H := host A b c e
      literalGuard w q s t ∧
      (∀ x, w (enc x) 0 = axis x) ∧ q 0 = 0 ∧ q 1 = 0 ∧
      (∀ x, w x 1 = if x = s ∨ x = t then 1 else 2) ∧
      (∀ u v, q (pairCoordinate u v) = 1) ∧
      (∀ u v x,
        let missing := u < v ∧ ¬ H (enc.symm u) (enc.symm v) ∧ ¬ H (enc.symm v) (enc.symm u)
        (missing → w x (pairCoordinate u v) = (if x = u then 0 else if x = v then 2 else 1)) ∧
        (¬ missing → w x (pairCoordinate u v) = 1)) ∧
      (∀ x y, Mixed.directedGap 3 w (enc x) (enc y) ↔
        (x = old b ∧ y = bridge 0) ∨ (x = bridge 0 ∧ y = bridge 1)) ∧
      (DisjointPaths A a b c e ↔ CollapseFailure w q s t)

#check NativeCollapseCertificates
#check NativeDisjointPathsReduction

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
