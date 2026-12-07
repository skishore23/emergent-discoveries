import Std

namespace LatinSpec

def Bijective {α β : Type} (f : α → β) : Prop :=
  (∀ ⦃x y⦄, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

structure Square (n : Nat) where
  entry : Fin n → Fin n → Fin n
  rowBijective : ∀ r, Bijective (entry r)
  colBijective : ∀ c, Bijective (fun r => entry r c)

/-- Each axis independently reserves the fresh ID `none`. -/
structure Query (n : Nat) where
  row : Option (Fin n)
  col : Option (Fin n)
  symbol : Option (Fin n)

abbrev Cell (n : Nat) := Fin n × Fin n

def accepts {n : Nat} (L : Square n) (q : Query n) (w : Cell n) : Prop :=
  q.row ≠ some w.1 ∧ q.col ≠ some w.2 ∧ q.symbol ≠ some (L.entry w.1 w.2)

/-- Every menu position is first accepting on its original private record. -/
def Productive {n : Nat} (L : Square n) {k : Nat} (menu : Fin k → Query n)
    (privateRecord : Fin k → Cell n) : Prop :=
  (∀ i, accepts L (menu i) (privateRecord i)) ∧
  (∀ i j, i < j → ¬ accepts L (menu i) (privateRecord j))

def Attainable {n : Nat} (L : Square n) (k : Nat) : Prop :=
  ∃ (menu : Fin k → Query n) (privateRecord : Fin k → Cell n),
    Productive L menu privateRecord

structure AbelianLaw (n : Nat) where
  add : Fin n → Fin n → Fin n
  zero : Fin n
  neg : Fin n → Fin n
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add : ∀ x, add (neg x) x = zero

def AbelianIsotope {n : Nat} (L : Square n) : Prop :=
  ∃ (G : AbelianLaw n) (row col symbol : Fin n → Fin n),
    Bijective row ∧ Bijective col ∧ Bijective symbol ∧
      ∀ r c, symbol (L.entry r c) = G.add (row r) (col c)

def ExactCapacity {n : Nat} (L : Square n) (k : Nat) : Prop :=
  Attainable L k ∧ ∀ j, Attainable L j → j ≤ k

def statement : Prop :=
  ∀ (n : Nat) (L : Square n), 3 ≤ n →
    (AbelianIsotope L → ExactCapacity L 7) ∧
    (¬ AbelianIsotope L → ExactCapacity L 8)

end LatinSpec
