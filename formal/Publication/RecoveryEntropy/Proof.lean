import Publication.RecoveryEntropy.Spec
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Bitwise

namespace RecoveryEntropy

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem parallelIdempotence : ParallelIdempotence (V := V) := by
  intro N sym S U T first second v hv
  by_cases hs : v ∈ S
  · exact Or.inl hs
  by_cases hu : v ∈ U
  · exact first v hu
  refine Or.inr (fun w hw => ?_)
  have hwu : w ∈ U := ((second v hv).resolve_left hu) hw
  obtain hws | hN := first w hwu
  · exact hws
  · exact (hs (hN ((sym v w).mp hw))).elim

omit [Fintype V] in
private theorem recoverExtra {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h)
    (S : Finset V) (v : V) (hn : N v ⊆ S) : h (insert v S) = h S := by
  obtain ⟨_, _, hmono, hsub, hrec⟩ := hh
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv]
  · have hu : S ∪ insert v (N v) = insert v S := by
      rw [Finset.union_insert, Finset.union_eq_left.mpr hn]
    have hi : S ∩ insert v (N v) = N v := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, rfl | hx'⟩
        · exact (hv hx).elim
        · exact hx'
      · exact fun hx => ⟨hn hx, Or.inr hx⟩
    have hs := hsub S (insert v (N v))
    rw [hu, hi, hrec] at hs
    exact le_antisymm (by linarith) (hmono _ _ (Finset.subset_insert _ _))

omit [Fintype V] in
theorem recoverBound {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h)
    (S T : Finset V) (hr : Recoverable N S T) : h T ≤ h S := by
  have same : h (S ∪ T) = h S := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      have ht := ih (fun w hw => hr w (Finset.mem_insert_of_mem hw))
      rw [Finset.union_insert]
      obtain hs | hn := hr v (Finset.mem_insert_self v T)
      · rw [Finset.insert_eq_of_mem (Finset.mem_union_left T hs), ht]
      · rw [recoverExtra hh _ v (hn.trans (Finset.subset_union_left)), ht]
  exact (hh.2.2.1 T (S ∪ T) Finset.subset_union_right).trans_eq same

omit [Fintype V] in
private theorem singleCost {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h)
    (S : Finset V) (v : V) : h (insert v S) ≤ h S + 1 := by
  obtain ⟨hzero, hcap, _, hsub, _⟩ := hh
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv]
    linarith
  · have hu : ({v} : Finset V) ∪ S = insert v S := by
      ext x
      simp
    have hi : ({v} : Finset V) ∩ S = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hx⟩
      exact hv hx
    have hs := hsub {v} S
    rw [hu, hi, hzero] at hs
    linarith [hcap v]

omit [Fintype V] in
private theorem cardBound {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h) (S : Finset V) :
    h S ≤ (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [hh.1]
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    linarith [singleCost hh S v]

private noncomputable def average (p : Equiv.Perm V) (h : Finset V → ℝ) (S : Finset V) : ℝ :=
  (h S + h (S.map p.toEmbedding)) / 2

omit [Fintype V] in
private theorem averageValid {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h)
    (p : Equiv.Perm V) (hp : ∀ v, (N v).map p.toEmbedding = N (p v)) :
    Valid N (average p h) := by
  obtain ⟨hzero, hcap, hmono, hsub, hrec⟩ := hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [average, hzero]
  · intro v
    unfold average
    rw [Finset.map_singleton]
    change (h {v} + h {p v}) / 2 ≤ 1
    linarith [hcap v, hcap (p v)]
  · intro S T hST
    have hr : S.map p.toEmbedding ⊆ T.map p.toEmbedding := Finset.map_subset_map.mpr hST
    unfold average
    linarith [hmono S T hST, hmono _ _ hr]
  · intro S T
    unfold average
    rw [Finset.map_union, Finset.map_inter]
    linarith [hsub S T, hsub (S.map p.toEmbedding) (T.map p.toEmbedding)]
  · intro v
    unfold average
    rw [Finset.map_insert, hp]
    change (h (insert v (N v)) + h (insert (p v) (N (p v)))) / 2 = _
    rw [hrec, hrec]

omit [DecidableEq V] in
private theorem averageUniv (p : Equiv.Perm V) (h : Finset V → ℝ) :
    average p h Finset.univ = h Finset.univ := by
  unfold average
  rw [Finset.map_univ_equiv]
  linarith

omit [Fintype V] [DecidableEq V] in
private theorem averageReflect (p : Equiv.Perm V) (pp : ∀ v, p (p v) = v)
    (h : Finset V → ℝ) (S : Finset V) : average p h (S.map p.toEmbedding) = average p h S := by
  have he : p.toEmbedding.trans p.toEmbedding = Function.Embedding.refl V := by
    ext v
    exact pp v
  unfold average
  rw [Finset.map_map, he, Finset.map_refl, add_comm]

theorem involutionBound : InvolutionBound (V := V) := by
  intro N p pp hp h S T A B hh ha recoverV hb
  let g := average p h
  let K := A ∩ B
  have hg : Valid N g := averageValid hh p hp
  have hA : g A ≤ (S.card : ℝ) :=
    (recoverBound hg S A ha).trans (cardBound hg S)
  have hB := recoverBound hg (K ∪ T) (B.map p.toEmbedding) hb
  have hreflect : g (B.map p.toEmbedding) = g B := averageReflect p pp h B
  rw [hreflect] at hB
  have hK : 0 ≤ g (K ∩ T) := by
    have := hg.2.2.1 ∅ (K ∩ T) (Finset.empty_subset _)
    simpa only [hg.1] using this
  have hUnion := hg.2.2.2.1 K T
  have hT := cardBound hg T
  have hFull := recoverBound hg (A ∪ B) Finset.univ recoverV
  have hSub := hg.2.2.2.1 A B
  rw [← averageUniv p h]
  change g Finset.univ ≤ (S.card : ℝ) + (T.card : ℝ)
  change g (A ∪ B) + g K ≤ g A + g B at hSub
  linarith


private theorem certificate {n : Nat} (N : Fin n → Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (pp : ∀ v, p (p v) = v) (hp : ∀ v, (N v).map p.toEmbedding = N (p v))
    (S T A B : Finset (Fin n))
    (ha : Recoverable N S A) (hu : Recoverable N (A ∪ B) Finset.univ)
    (hb : Recoverable N ((A ∩ B) ∪ T) (B.map p.toEmbedding))
    (budget : Nat) (hc : S.card + T.card ≤ budget)
    (h : Finset (Fin n) → ℝ) (hh : Valid N h) : h Finset.univ ≤ budget := by
  have bound := involutionBound N p pp hp h S T A B hh ha hu hb
  exact bound.trans (by exact_mod_cast hc)


private def foldedFlip (v : Fin 64) : Fin 64 :=
  Fin.ofNat 64 (v.val ^^^ 63)

set_option maxRecDepth 15000 in
private theorem foldedFlipTwice : ∀ v, foldedFlip (foldedFlip v) = v := by decide

private def foldedPerm : Equiv.Perm (Fin 64) :=
  ⟨foldedFlip, foldedFlip, foldedFlipTwice, foldedFlipTwice⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 100000000 in
private theorem foldedPreserves : ∀ v,
    (foldedSevenNeighbors v).map foldedPerm.toEmbedding = foldedSevenNeighbors (foldedPerm v) := by decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 100000000 in
private theorem foldedBound (h : Finset (Fin 64) → ℝ) (hh : Valid foldedSevenNeighbors h) :
    h Finset.univ ≤ 38 := by
  exact certificate foldedSevenNeighbors foldedPerm foldedFlipTwice foldedPreserves
    (maskSet 64 1648846804939075222)
    (maskSet 64 9225632632895700992)
    (maskSet 64 1720904948741238526)
    (maskSet 64 9180420673421899519)
    (by unfold Recoverable; decide) (by unfold Recoverable; decide)
    (by unfold Recoverable; decide) 38 (by decide) h hh

private def foldedNineFlip (v : Fin 256) : Fin 256 :=
  Fin.ofNat 256 (v.val ^^^ 255)

private theorem foldedNineFlipVal (v : Fin 256) :
    (foldedNineFlip v).val = v.val ^^^ 255 := by
  unfold foldedNineFlip
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) v.isLt (by decide))

private theorem foldedNineFlipTwice (v : Fin 256) : foldedNineFlip (foldedNineFlip v) = v := by
  apply Fin.ext
  rw [foldedNineFlipVal, foldedNineFlipVal, Nat.xor_xor_cancel_right]

private def foldedNinePerm : Equiv.Perm (Fin 256) :=
  ⟨foldedNineFlip, foldedNineFlip, foldedNineFlipTwice, foldedNineFlipTwice⟩

private theorem foldedNinePreserves (v : Fin 256) :
    (foldedNineNeighbors v).map foldedNinePerm.toEmbedding =
      foldedNineNeighbors (foldedNinePerm v) := by
  ext u
  simp only [Finset.mem_map_equiv, foldedNineNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  change (v.val ^^^ (foldedNineFlip u).val) ∈ _ ↔ ((foldedNineFlip v).val ^^^ u.val) ∈ _
  rw [foldedNineFlipVal, foldedNineFlipVal, Nat.xor_assoc, Nat.xor_comm 255 u.val]

/-- Exact mask check using only the nine actual neighbors of each vertex. -/
private theorem foldedNineRecover (known target : Nat)
    (h : ∀ v : Fin 256, target.testBit v.val = true →
      known.testBit v.val = true ∨
        ([1, 2, 4, 8, 16, 32, 64, 128, 255] : List Nat).all
          (fun offset => known.testBit (v.val ^^^ offset)) = true) :
    Recoverable foldedNineNeighbors (maskSet 256 known) (maskSet 256 target) := by
  intro v hv
  simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain hv' | verified := h v hv
  · exact Or.inl (by simpa [maskSet] using hv')
  · refine Or.inr (fun u hu => ?_)
    simp only [foldedNineNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hu' := List.all_eq_true.mp verified _ hu
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hu'
    simpa [maskSet] using hu'

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem foldedNineBound (h : Finset (Fin 256) → ℝ) (hh : Valid foldedNineNeighbors h) :
    h Finset.univ ≤ 146 := by
  let S := maskSet 256 10137292542625693399094682484244425796373322986086320777013778011243946731926
  let T := maskSet 256 57896765862156471807627837990591761940052394205987251958210168263903727845376
  let A := maskSet 256 10628476053594647974078618108571496443216263401060570502898469301396288634878
  let B := maskSet 256 57894439938147191417004537597345833849611269884991185099049175099977330786303
  have hA : Recoverable foldedNineNeighbors S A := foldedNineRecover _ _ (by decide)
  have hUnion : A ∪ B = maskSet 256 57895323375159721870908864174295238781371645645117614256160888154690812837887 := by decide
  have hFull : (Finset.univ : Finset (Fin 256)) = maskSet 256 115792089237316195423570985008687907853269984665640564039457584007913129639935 := by decide
  have hAll : Recoverable foldedNineNeighbors (A ∪ B) Finset.univ := by
    rw [hUnion, hFull]
    exact foldedNineRecover _ _ (by decide)
  have hOverlap : (A ∩ B) ∪ T = maskSet 256 68524358478738589327802129522213853451508281846921393303996924510586534428670 := by decide
  have hImage : B.map foldedNinePerm.toEmbedding = maskSet 256 115791205800303663224632375587937595695065166086957544209313007644164221370366 := by decide
  have hB : Recoverable foldedNineNeighbors ((A ∩ B) ∪ T) (B.map foldedNinePerm.toEmbedding) := by
    rw [hOverlap, hImage]
    exact foldedNineRecover _ _ (by decide)
  exact certificate foldedNineNeighbors foldedNinePerm foldedNineFlipTwice foldedNinePreserves
    S T A B hA hAll hB 146 (by decide) h hh

private def hoffmanFlip (v : Fin 50) : Fin 50 :=
  Fin.ofNat 50 ((#[0, 4, 3, 2, 1, 5, 9, 8, 7, 6, 10, 14, 13, 12, 11, 15, 19, 18, 17, 16, 20, 24, 23, 22, 21, 25, 29, 28, 27, 26, 45, 49, 48, 47, 46, 40, 44, 43, 42, 41, 35, 39, 38, 37, 36, 30, 34, 33, 32, 31] : Array Nat)[v.val]!)

set_option maxRecDepth 10000 in
private theorem hoffmanFlipTwice : ∀ v, hoffmanFlip (hoffmanFlip v) = v := by decide

private def hoffmanPerm : Equiv.Perm (Fin 50) :=
  ⟨hoffmanFlip, hoffmanFlip, hoffmanFlipTwice, hoffmanFlipTwice⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem hoffmanPreserves : ∀ v,
    (hoffmanSingletonNeighbors v).map hoffmanPerm.toEmbedding = hoffmanSingletonNeighbors (hoffmanPerm v) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem hoffmanBound (h : Finset (Fin 50) → ℝ) (hh : Valid hoffmanSingletonNeighbors h) :
    h Finset.univ ≤ 34 := by
  exact certificate hoffmanSingletonNeighbors hoffmanPerm hoffmanFlipTwice hoffmanPreserves
    (maskSet 50 676868013159741) (maskSet 50 512)
    (maskSet 50 817622690037055) (maskSet 50 1090747713420415)
    (by unfold Recoverable; decide) (by unfold Recoverable; decide)
    (by unfold Recoverable; decide) 34 (by decide) h hh

private def gewirtzFlip (v : Fin 56) : Fin 56 :=
  Fin.ofNat 56 ((#[0, 30, 51, 20, 50, 37, 36, 38, 29, 9, 11, 10, 13, 12, 53, 17, 31, 15, 35, 19, 3, 55, 43, 47, 46, 32, 54, 33, 49, 8, 1, 16, 25, 27, 40, 18, 6, 5, 7, 42, 34, 41, 39, 22, 45, 44, 24, 23, 48, 28, 4, 2, 52, 14, 26, 21] : Array Nat)[v.val]!)

set_option maxRecDepth 10000 in
private theorem gewirtzFlipTwice : ∀ v, gewirtzFlip (gewirtzFlip v) = v := by decide

private def gewirtzPerm : Equiv.Perm (Fin 56) :=
  ⟨gewirtzFlip, gewirtzFlip, gewirtzFlipTwice, gewirtzFlipTwice⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem gewirtzPreserves : ∀ v,
    (gewirtzNeighbors v).map gewirtzPerm.toEmbedding = gewirtzNeighbors (gewirtzPerm v) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem gewirtzBound (h : Finset (Fin 56) → ℝ) (hh : Valid gewirtzNeighbors h) :
    h Finset.univ ≤ 39 := by
  exact certificate gewirtzNeighbors gewirtzPerm gewirtzFlipTwice gewirtzPreserves
    (maskSet 56 34867077817806571) (maskSet 56 1125899906842624)
    (maskSet 56 34867159758782191) (maskSet 56 70870118254280189)
    (by unfold Recoverable; decide) (by unfold Recoverable; decide)
    (by unfold Recoverable; decide) 39 (by decide) h hh

theorem result : statement :=
  ⟨fun _ _ _ => involutionBound, fun _ _ => parallelIdempotence,
    foldedBound, foldedNineBound, hoffmanBound, gewirtzBound⟩

#print axioms result

end RecoveryEntropy
