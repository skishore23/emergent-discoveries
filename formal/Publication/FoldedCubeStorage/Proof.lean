import Publication.FoldedCubeStorage.Spec
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

namespace FoldedCubeStorage

/-- Translate by the four-bit word 1111. -/
private def flip (v : Vertex) : Vertex :=
  ⟨15 - v.val, by omega⟩

private theorem flipTwice (v : Vertex) : flip (flip v) = v := by
  apply Fin.ext
  change 15 - (15 - v.val) = v.val
  omega

private def permutation : Equiv.Perm Vertex :=
  ⟨flip, flip, flipTwice, flipTwice⟩

private def reflect (S : Subset) : Subset := S.map permutation.toEmbedding

set_option maxRecDepth 3000 in
private theorem flipAdjacency : ∀ v w : Vertex, adjacent (flip v) (flip w) ↔ adjacent v w := by
  decide

private theorem reflectNeighbors (v : Vertex) :
    reflect (neighbors v) = neighbors (flip v) := by
  ext w
  simp only [reflect, Finset.mem_map_equiv, neighbors, Finset.mem_filter,
    Finset.mem_univ, true_and]
  change adjacent v (flip w) ↔ adjacent (flip v) w
  simpa only [flipTwice] using (flipAdjacency v (flip w)).symm

private theorem reflectTwice (S : Subset) : reflect (reflect S) = S := by
  ext w
  simp only [reflect, Finset.mem_map_equiv]
  change flip (flip w) ∈ S ↔ w ∈ S
  rw [flipTwice]

private noncomputable def average (h : Subset → ℝ) (S : Subset) : ℝ :=
  (h S + h (reflect S)) / 2

private theorem averageValid {h : Subset → ℝ} (hh : ShannonValid h) :
    ShannonValid (average h) := by
  obtain ⟨hzero, hcap, hmono, hsub, hrec⟩ := hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [average, reflect, hzero]
  · intro v
    have hm : reflect {v} = {flip v} := by simp [reflect, permutation]
    unfold average
    rw [hm]
    linarith [hcap v, hcap (flip v)]
  · intro S T hST
    have hr : reflect S ⊆ reflect T := Finset.map_subset_map.mpr hST
    unfold average
    linarith [hmono S T hST, hmono _ _ hr]
  · intro S T
    have hu : reflect (S ∪ T) = reflect S ∪ reflect T := Finset.map_union _ _
    have hi : reflect (S ∩ T) = reflect S ∩ reflect T := Finset.map_inter _ _
    unfold average
    rw [hu, hi]
    linarith [hsub S T, hsub (reflect S) (reflect T)]
  · intro v
    have hm : reflect (insert v (neighbors v)) =
        insert (flip v) (neighbors (flip v)) := by
      unfold reflect
      rw [Finset.map_insert]
      exact congrArg (insert (flip v)) (reflectNeighbors v)
    unfold average
    rw [hm, reflectNeighbors, hrec, hrec]

private theorem averageUniv (h : Subset → ℝ) : average h Finset.univ = h Finset.univ := by
  have hm : reflect Finset.univ = Finset.univ := Finset.map_univ_equiv permutation
  unfold average
  rw [hm]
  linarith

private theorem averageReflect (h : Subset → ℝ) (S : Subset) :
    average h (reflect S) = average h S := by
  unfold average
  rw [reflectTwice, add_comm]

private theorem singleCost {h : Subset → ℝ} (hh : ShannonValid h)
    (S : Subset) (v : Vertex) : h (insert v S) ≤ h S + 1 := by
  obtain ⟨hzero, hcap, _, hsub, _⟩ := hh
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv]
    linarith
  · have hu : ({v} : Subset) ∪ S = insert v S := by
      ext x
      simp
    have hi : ({v} : Subset) ∩ S = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hx⟩
      exact hv hx
    have hs := hsub {v} S
    rw [hu, hi, hzero] at hs
    linarith [hcap v]

private theorem cardBound {h : Subset → ℝ} (hh : ShannonValid h) (S : Subset) :
    h S ≤ (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [hh.1]
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    linarith [singleCost hh S v]

private theorem recoverExtra {h : Subset → ℝ} (hh : ShannonValid h)
    (S : Subset) (v : Vertex) (hn : neighbors v ⊆ S) : h (insert v S) = h S := by
  obtain ⟨_, _, hmono, hsub, hrec⟩ := hh
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv]
  · have hu : S ∪ insert v (neighbors v) = insert v S := by
      rw [Finset.union_insert, Finset.union_eq_left.mpr hn]
    have hi : S ∩ insert v (neighbors v) = neighbors v := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, rfl | hx'⟩
        · exact (hv hx).elim
        · exact hx'
      · exact fun hx => ⟨hn hx, Or.inr hx⟩
    have hs := hsub S (insert v (neighbors v))
    rw [hu, hi, hrec] at hs
    exact le_antisymm (by linarith) (hmono _ _ (Finset.subset_insert _ _))

private def setOfMask (mask : Nat) : Subset :=
  Finset.univ.filter fun v => mask.testBit v.val

private theorem recoverStep {h : Subset → ℝ} (hh : ShannonValid h)
    (before after : Nat) (v : Vertex)
    (hn : neighbors v ⊆ setOfMask before)
    (he : insert v (setOfMask before) = setOfMask after) :
    h (setOfMask after) = h (setOfMask before) :=
  he ▸ recoverExtra hh _ _ hn

/-- Two overlapping subsets suffice. One costs nine units. The increase
from their intersection to the other subset costs at most one unit,
after the translation and two local recoveries. -/
theorem result : statement := by
  intro h hh
  let g := average h
  have hg : ShannonValid g := averageValid hh
  have ha := recoverStep hg 7910 7918 3 (by decide) (by decide)
  have haBound : g (setOfMask 7918) ≤ 9 := by
    rw [ha]
    have hw : (setOfMask 7910).card = 9 := by decide
    simpa only [hw, Nat.cast_ofNat] using cardBound hg (setOfMask 7910)
  have hb1 := recoverStep hg 7913 7929 4 (by decide) (by decide)
  have hb2 := recoverStep hg 7929 8185 8 (by decide) (by decide)
  have ht : reflect (setOfMask 40952) = setOfMask 8185 := by decide
  have hb : g (setOfMask 40952) = g (setOfMask 8185) :=
    (congrArg g ht).symm.trans (averageReflect h _ ) |>.symm
  have hk : insert 0 (setOfMask 7912) = setOfMask 7913 := by decide
  have hbBound : g (setOfMask 40952) ≤ g (setOfMask 7912) + 1 := by
    rw [hb, hb2, hb1, ← hk]
    exact singleCost hg _ _
  have hu1 := recoverStep hg 40958 49150 13 (by decide) (by decide)
  have hu2 := recoverStep hg 49150 65534 14 (by decide) (by decide)
  have hu3 := recoverStep hg 65534 65535 0 (by decide) (by decide)
  have huniv : setOfMask 65535 = Finset.univ := by decide
  have hUnion : setOfMask 7918 ∪ setOfMask 40952 = setOfMask 40958 := by decide
  have hInter : setOfMask 7918 ∩ setOfMask 40952 = setOfMask 7912 := by decide
  have inequality := hg.2.2.2.1 (setOfMask 7918) (setOfMask 40952)
  rw [hUnion, hInter, ← hu1, ← hu2, ← hu3, huniv] at inequality
  rw [← averageUniv h]
  change g Finset.univ ≤ 10
  linarith

#print axioms result

end FoldedCubeStorage
