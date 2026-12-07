# Latin-square query capacity

A Latin square puts each symbol exactly once in each row and column. Treat each cell as a triple of row, column and symbol. A query excludes one label on each axis and accepts a cell if all three labels differ. Each cell goes to its first accepting query. The goal is to put as many productive queries as possible into one ordered menu.

In the addition table modulo three, the query `(0,0,0)` can take cell `(1,1,2)`. The next query `(0,0,*)`, where `*` is a fresh symbol label, can take `(1,2,0)` because the first query rejects that cell. Five more queries can receive distinct cells in the same menu. A solver can certify an ordered menu by giving one such private cell per query. [A larger worked menu](data/latin-example.json)

The Lean proof covers the exact capacity of every complete square from order three onward. The group condition permits independent relabeling of the rows, columns and symbols. The proof bounds the number of productive queries by the rank of their evaluations, and it gives explicit private cells attaining the appropriate bound. For the abelian restriction, it encodes the equality patterns of just seven cells over rational scalars or a ring of characteristic two. [Lean proof](../../formal/Publication/LatinProof.lean)

The earlier complete-square presentation and executable solver start at order six. The new proof uses the identity row to remove that restriction from the eight-query construction. This formalization covers mathematical correctness for complete squares. The separate archived masked-square study and running-time claims retain their original evidence. [Earlier proof](LATIN-PROOF.md) · [Archived solver](latin_capacity.py) · [Masked-square study](MASK-PROOF.md)

All five research arms solved 16 of 16 masked cases in each of three blocks. This workload showed no advantage from theorem reuse or from Emergent's research procedure. [Matched comparison](data/five-arm-summary.json)

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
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
```

[Independent scope and significance review](../../formal/reviews/latin-capacity.json)

<!-- END LEAN CLAIM -->
