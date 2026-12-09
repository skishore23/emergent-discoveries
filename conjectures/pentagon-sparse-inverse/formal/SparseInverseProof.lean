import SparseInverseHubDegrees
import SparseInverseRuleCount
import ChartWindowLoss
import SparseInverseNumeric

namespace SparseInverse

theorem sparse_inverse_bound : statement := by
  intro K n m hK hwidth D b offset hinj hloc hpres
  classical
  by_cases hn : n = 0
  · subst n
    have hcard : D.card ≤ 1 := by
      simpa [Word] using Finset.card_le_univ D
    simpa using Nat.pow_le_pow_left hcard (L K)
  by_cases hempty : D.card = 0
  · have hL : L K ≠ 0 := by unfold L; positivity
    simp [hempty, zero_pow hL]
  obtain ⟨A, hAK, hAd⟩ := LocalRules.exists_of_locallyDetermined hloc
  let d := 100 * (K + 1)
  obtain ⟨S, hhub, hinj', hpres', hdec, hsupport, hdegree⟩ :=
    A.exists_bounded_hub_slice d K hAK hAd hinj hpres
  let A' := A.project S
  let E := S.retained
  let h := (A.hubs d).card
  have hbad (i : Fin n) (hi : i ∈ A'.badRows) :
      ∃ a b : ↑(A'.support i) → ZMod 5,
        (∀ j, cyclicDistance (b j - a j) < 2) ∧
        2 ≤ cyclicDistance (A'.rule i b - A'.rule i a) := by
    obtain ⟨a, b, hab, hd⟩ := (A'.bad_iff_witness i).mp ((A'.mem_badRows i).mp hi)
    exact ⟨a, b, fun j => Nat.lt_succ_of_le ((near_iff_distance (a j) (b j)).mp (hab j)), hd⟩
  have hdegree' (j : Fin (m-h)) :
      (A'.badRows.filter (fun i => j ∈ A'.support i)).card ≤ d := by
    apply (Finset.card_le_card (t := Finset.univ.filter (fun i => j ∈ A'.support i)) ?_).trans
      (hdegree j)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨r, hgreedy, hcount⟩ := SparseInverseCount.chart_bad_rules_loss hinj' hpres'
    A'.support A'.badRows K d A'.rule hdec (fun i _ => hsupport i) hdegree' hbad
  obtain ⟨C⟩ := A'.count_distinct_projections hdec
  have hsource : E.card ≤ 5^n := by simpa [Word, ZMod.card] using Finset.card_le_univ E
  have hhm : h ≤ m := by
    simpa [h] using Finset.card_le_univ (A.hubs d)
  have hhub' : h*100*(K+1) ≤ K*n := by
    calc
      _ = d*h := by dsimp [d]; ring
      _ ≤ _ := hhub
  have hgreedy' : A'.badRows.card ≤ K*100*(K+1)*r := by
    calc
      _ ≤ K*d*r := hgreedy
      _ = _ := by dsimp [d]; ring
  have hkm : C.k ≤ m-h := by
    simpa using Fintype.card_le_of_injective C.matching.output C.matching.output.injective
  have hsg : A'.signedRows.card + A'.badRows.card ≤ n := by
    have hh := A'.partition_card
    omega
  have himage : E.card ≤ 5^(C.k+A'.badRows.card)*3^(n-A'.signedRows.card-A'.badRows.card) := by
    have hs : n-A'.signedRows.card-A'.badRows.card = A'.smallRows.card := by
      have hh := A'.partition_card
      omega
    simpa only [pow_add, hs] using C.bound
  have hmatch : E.card * 2^(m-h-C.k) ≤ 5^(n-C.k+(m-h-C.k))*4^C.k := by
    have hh := C.dilation hpres'
    rw [pow_add]
    convert hh using 1
    ring
  exact numeric_bound K n m D.card E.card h r A'.badRows.card C.k A'.signedRows.card
    hK (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hempty) hsource hhm hhub' S.mass
    hwidth hgreedy' hcount C.k_le_signed hkm hsg himage hmatch

end SparseInverse

#print axioms SparseInverse.sparse_inverse_bound
