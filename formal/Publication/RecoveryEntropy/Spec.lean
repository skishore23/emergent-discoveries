import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic

namespace RecoveryEntropy

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every newly known vertex can recover using only the originally known set. -/
def Recoverable (N : V → Finset V) (known target : Finset V) : Prop :=
  ∀ v ∈ target, v ∈ known ∨ N v ⊆ known

def Valid (N : V → Finset V) (h : Finset V → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ v, h {v} ≤ 1) ∧
  (∀ S T : Finset V, S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Finset V, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) ∧
  (∀ v, h (insert v (N v)) = h (N v))

def InvolutionBound : Prop :=
  ∀ (N : V → Finset V) (p : Equiv.Perm V),
    (∀ v, p (p v) = v) →
    (∀ v, (N v).map p.toEmbedding = N (p v)) →
    ∀ (h : Finset V → ℝ) (S T A B : Finset V),
      Valid N h →
      Recoverable N S A →
      Recoverable N (A ∪ B) Finset.univ →
      Recoverable N ((A ∩ B) ∪ T) (B.map p.toEmbedding) →
      h Finset.univ ≤ (S.card : ℝ) + (T.card : ℝ)

/-- In an undirected neighborhood relation, parallel recovery is idempotent. -/
def ParallelIdempotence : Prop :=
  ∀ (N : V → Finset V), (∀ v w, w ∈ N v ↔ v ∈ N w) →
    ∀ S U T, Recoverable N S U → Recoverable N U T → Recoverable N S T


def maskSet (size mask : Nat) : Finset (Fin size) :=
  Finset.univ.filter fun v => mask.testBit v.val

/-- Antipodal quotient of the seven-cube in six-bit coordinates. -/
def foldedSevenNeighbors (u : Fin 64) : Finset (Fin 64) :=
  Finset.univ.filter fun v =>
    (u.val ^^^ v.val) ∈ ([1, 2, 4, 8, 16, 32, 63] : List Nat)

/-- Antipodal quotient of the nine-cube in eight-bit coordinates. -/
def foldedNineNeighbors (u : Fin 256) : Finset (Fin 256) :=
  Finset.univ.filter fun v =>
    (u.val ^^^ v.val) ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 255] : List Nat)

/-- Conway's two families of five-cycles, with cross edges indexed by j + ik. -/
def conwayAdjacent (u v : Fin 50) : Prop :=
  let x := min u.val v.val
  let y := max u.val v.val
  let j := x % 5
  let k := y % 5
  if y < 25 then
    x / 5 = y / 5 ∧ ((k + 5 - j) % 5 = 1 ∨ (k + 5 - j) % 5 = 4)
  else if 25 ≤ x then
    x / 5 = y / 5 ∧ ((k + 5 - j) % 5 = 2 ∨ (k + 5 - j) % 5 = 3)
  else
    k = (j + (x / 5) * ((y - 25) / 5)) % 5

instance (u v : Fin 50) : Decidable (conwayAdjacent u v) := by
  unfold conwayAdjacent
  infer_instance

def hoffmanSingletonNeighbors (u : Fin 50) : Finset (Fin 50) :=
  Finset.univ.filter (conwayAdjacent u)

/-- Rows from the DistanceRegular.org Gewirtz adjacency matrix.
Bit v of row u records adjacency u–v in the source's zero-based order. -/
def gewirtzRows : Array Nat := #[
  18019417245944896, 1407390192764544, 2340052812268544, 4262755095040,
  10172685344604160, 721423512371520, 387311565160481, 2815643662680066,
  19141673493734432, 18137544970469386, 9607532637065479, 2271597197025281,
  444203235410952, 317243474348288, 10696066320304200, 18577430067421212,
  1127146522935301, 3377700224929856, 18049621672677504, 642117227589632,
  9013813504582304, 284224108363828, 18035289272877264, 145273179365382,
  2256275205800704, 744124187648, 572880465297921, 4576239344288000,
  31525609711208450, 70532020050320, 985437464234512, 2251851488034875,
  84662429190178, 4646571052466242, 22808271925559300, 45053874176008192,
  9315200100499585, 36064050957844520, 13229841449420, 5840605802406025,
  16044078038843656, 36037601843481608, 40532675845427217, 1304385930395648,
  5629602617629220, 6764332973303376, 45036550996099652, 29282753098813472,
  36029983505788994, 40532397787759776, 36055735054057746, 36205820555430020,
  621799997964288, 212309092877328, 36169551960113921, 22313660772777984
]

def gewirtzNeighbors (u : Fin 56) : Finset (Fin 56) :=
  maskSet 56 gewirtzRows[u.val]!

def NativeBounds : Prop :=
  (∀ h, Valid foldedSevenNeighbors h → h Finset.univ ≤ 38) ∧
  (∀ h, Valid foldedNineNeighbors h → h Finset.univ ≤ 146) ∧
  (∀ h, Valid hoffmanSingletonNeighbors h → h Finset.univ ≤ 34) ∧
  (∀ h, Valid gewirtzNeighbors h → h Finset.univ ≤ 39)


/-- One recovery inequality for any finite system with a preserving involution,
parallel closure for symmetric neighborhoods, and four native upper bounds. -/
def statement : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W], InvolutionBound (V := W)) ∧
  (∀ (W : Type) [DecidableEq W], ParallelIdempotence (V := W)) ∧
  NativeBounds

end RecoveryEntropy
