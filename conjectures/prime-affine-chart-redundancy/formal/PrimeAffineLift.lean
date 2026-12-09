import PrimeAffineRelations
import PrimeAffineRounds

open scoped BigOperators

namespace PrimeAffine

variable {p m r : ℕ} [Fact (Nat.Prime p)]

abbrev unitWord (i : Fin m) : Word p m := Pi.single i 1

def binaryWord (S : Finset (Fin m)) : Word p m := ∑ i ∈ S, unitWord i

private theorem binaryWord_apply (S : Finset (Fin m)) (i : Fin m) :
    binaryWord (p := p) S i = if i ∈ S then 1 else 0 := by
  classical
  simp [binaryWord, Pi.single_apply]

private def bit (S : Finset (Fin m)) (i : Fin m) : ℤ := if i ∈ S then 1 else 0

private def extra {R : Finset (Fin m)} (e : Option ↑R) (i : Fin m) : ℤ :=
  if ∃ j ∈ e.toList, i = j.val then 1 else 0

private theorem bitBounds (S : Finset (Fin m)) (i : Fin m) :
    0 ≤ bit S i ∧ bit S i ≤ 1 := by
  unfold bit
  split <;> decide

private theorem extraBounds {R : Finset (Fin m)} (e : Option ↑R) (i : Fin m) :
    0 ≤ extra e i ∧ extra e i ≤ 1 := by
  unfold extra
  split <;> decide

private theorem binaryRelation {T R S S' : Finset (Fin m)}
    (A : Word p m →ₗ[ZMod p] Word p r) (hTR : Disjoint T R)
    (hS : S ⊆ T) (hS' : S' ⊆ T) (e : Option ↑R)
    (h : A (binaryWord S + castWord (extra e)) = A (binaryWord S')) :
    ∃ z, Relation A T R z ∧
      castWord (p := p) z = binaryWord S + castWord (extra e) - binaryWord S' := by
  let z (i : Fin m) := bit S i + extra e i - bit S' i
  have heq : castWord (p := p) z = binaryWord S + castWord (extra e) - binaryWord S' := by
    ext i
    have hb (S : Finset (Fin m)) : ((bit S i : ℤ) : ZMod p) = binaryWord S i := by
      rw [binaryWord_apply]
      by_cases hi : i ∈ S
      · simp [bit, hi]
      · simp [bit, hi]
    change ((bit S i + extra e i - bit S' i : ℤ) : ZMod p) =
      binaryWord S i + (extra e i : ZMod p) - binaryWord S' i
    rw [Int.cast_sub, Int.cast_add, hb, hb]
  refine ⟨z, ⟨?_, ?_, ?_⟩, heq⟩
  · rw [heq, map_sub, h, sub_self]
  · intro i
    have h₁ := bitBounds S i
    have h₂ := bitBounds S' i
    have h₃ := extraBounds e i
    have hlo : -1 ≤ z i := by dsimp [z]; omega
    have hhi : z i ≤ 1 := by
      by_cases he : ∃ j ∈ e.toList, i = j.val
      · obtain ⟨j, _, rfl⟩ := he
        have hiT : j.val ∉ T := fun hj => Finset.disjoint_left.mp hTR hj j.property
        have h₁' : bit S j.val = 0 := ite_eq_right (fun hh => hiT (hS hh))
        have h₂' : bit S' j.val = 0 := ite_eq_right (fun hh => hiT (hS' hh))
        dsimp [z]
        omega
      · have hz₀ : extra e i = 0 := ite_eq_right he
        dsimp [z]
        omega
    omega
  · refine ⟨e, fun i hi hj => ?_⟩
    have hn : ¬ ∃ j ∈ e.toList, i = j.val := by
      rintro ⟨j, hj', he⟩
      exact hj j hj' he
    have hzero : extra e i = 0 := ite_eq_right hn
    have hbit : bit S i = 0 := ite_eq_right (fun hh => hi (hS hh))
    have hbit' : bit S' i = 0 := ite_eq_right (fun hh => hi (hS' hh))
    simp [z, hzero, hbit, hbit']


variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Module (ZMod p) G]

/-- Binary representations of a syndrome have the same lift. The same
relation condition lifts each translated syndrome in the overlap. -/
theorem liftSubsetSums (A : Word p m →ₗ[ZMod p] Word p r)
    (B : Word p m →ₗ[ZMod p] G) (T R : Finset (Fin m)) (hTR : Disjoint T R)
    (hB : ∀ z, Relation A T R z → B (castWord z) = 0) :
    let P := A.prod B
    let Q := subsetSums (fun i => A (unitWord i)) T
    ∃ F : Finset (Word p r × G), F.Nonempty ∧ F.card = Q.card ∧
      ∀ i ∈ R, Q.card ≤ 2 * (Q ∩ translate Q (A (unitWord i))).card →
        F.card ≤ 2 * (F ∩ translate F (P (unitWord i))).card := by
  classical
  dsimp only
  let P := A.prod B
  let Q := subsetSums (fun i => A (unitWord i)) T
  let F := T.powerset.image (fun S => P (binaryWord S))
  have memQ (x) : x ∈ Q ↔ ∃ S ⊆ T, A (binaryWord S) = x := by
    simp only [Q, subsetSums, Finset.mem_image, Finset.mem_powerset, binaryWord, map_sum]
  have memF (x) : x ∈ F ↔ ∃ S ⊆ T, P (binaryWord S) = x := by
    simp only [F, Finset.mem_image, Finset.mem_powerset]
  have hproj : F.image Prod.fst = Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨S, hS, rfl⟩ := (memF _).mp hy
      exact (memQ _).mpr ⟨S, hS, rfl⟩
    · intro hx
      obtain ⟨S, hS, rfl⟩ := (memQ _).mp hx
      exact Finset.mem_image.mpr ⟨_, (memF _).mpr ⟨S, hS, rfl⟩, rfl⟩
  have compare {S S' : Finset (Fin m)} (hS : S ⊆ T) (hS' : S' ⊆ T) (e : Option ↑R)
      (he : A (binaryWord S + castWord (extra e)) = A (binaryWord S')) :
      P (binaryWord S) + P (castWord (extra e)) = P (binaryWord S') := by
    obtain ⟨z, hz, hz'⟩ := binaryRelation A hTR hS hS' e he
    have hP : P (castWord z) = 0 := Prod.ext hz.1 (hB z hz)
    rw [hz', map_sub, map_add, sub_eq_zero] at hP
    exact hP
  have hnone : castWord (p := p) (extra (R := R) none) = 0 := by
    ext i
    simp [castWord, extra]
  have hone (i : ↑R) : castWord (p := p) (extra (some i)) = unitWord i.val := by
    ext j
    simp [castWord, extra, Pi.single_apply, apply_ite, eq_comm]
  have hcard : F.card = Q.card := by
    symm
    rw [← hproj, Finset.card_image_iff]
    intro x hx y hy hxy
    obtain ⟨S, hS, rfl⟩ := (memF x).mp hx
    obtain ⟨S', hS', rfl⟩ := (memF y).mp hy
    have hh : A (binaryWord S + castWord (extra (R := R) none)) = A (binaryWord S') := by
      change A (binaryWord S) = A (binaryWord S') at hxy
      simpa only [hnone, add_zero] using hxy
    simpa only [hnone, map_zero, add_zero] using compare hS hS' none hh
  refine ⟨F, ⟨_, (memF _).mpr ⟨∅, Finset.empty_subset _, rfl⟩⟩, hcard, ?_⟩
  intro i hi hO
  let E := F ∩ translate F (P (unitWord i))
  have hsub : Q ∩ translate Q (A (unitWord i)) ⊆ E.image Prod.fst := by
    intro x hx
    obtain ⟨hx, hxt⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxt
    obtain ⟨S, hS, rfl⟩ := (memQ _).mp hy
    obtain ⟨S', hS', hsy⟩ := (memQ _).mp hx
    have he : A (binaryWord S + castWord (extra (some (⟨i, hi⟩ : ↑R)))) =
        A (binaryWord S') := by rw [hone, map_add, hsy]
    have hP := compare hS hS' (some ⟨i, hi⟩) he
    rw [hone] at hP
    refine Finset.mem_image.mpr ⟨P (binaryWord S'), Finset.mem_inter.mpr
      ⟨(memF _).mpr ⟨S', hS', rfl⟩, Finset.mem_image.mpr
        ⟨P (binaryWord S), (memF _).mpr ⟨S, hS, rfl⟩, hP⟩⟩, hsy⟩
  rw [hcard]
  exact hO.trans (Nat.mul_le_mul_left 2 ((Finset.card_le_card hsub).trans Finset.card_image_le))

end PrimeAffine
