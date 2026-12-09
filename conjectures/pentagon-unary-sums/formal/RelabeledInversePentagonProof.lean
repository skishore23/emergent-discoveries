import RelabeledInversePentagonWindow
import RelabeledInversePentagonSlice
import RelabeledInversePentagonBudget
import SparseInverseProof

namespace RelabeledInverse

open ArbitraryAffine (Domain Word)

/-- The conclusion of `unarySumStatement` at the physical pentagon parameters. -/
def pentagonUnarySumStatement : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧
    ∀ (n m : ℕ), L * m ≤ (L + 1) * n →
      ∀ (D : Finset (Word 5 n)) (b : Domain D → Word 5 m)
        (offset : Domain D → Fin m → ℝ),
        HasUnarySumInverse b → QuadraticInverse.Preserves 2 b offset →
          D.card ^ L * 2 ^ n ≤ 5 ^ (L * n)

/-- The density estimate with the explicit pentagon exponent. -/
theorem pentagon_unary_sum_bound (hCommon : pentagonCommonChordLoss)
    {n m : ℕ}
    (hwidth : (4*2401*SparseInverse.L 1)*m ≤ (4*2401*SparseInverse.L 1+1)*n)
    (D : Finset (Word 5 n)) (b : Domain D → Word 5 m)
    (offset : Domain D → Fin m → ℝ)
    (hInv : HasUnarySumInverse b) (hPres : QuadraticInverse.Preserves 2 b offset) :
    D.card^(4*2401*SparseInverse.L 1) * 2^n ≤ 5^((4*2401*SparseInverse.L 1)*n) := by
  classical
  obtain ⟨a, g, hdec⟩ := hInv
  have hb : Function.Injective b := by
    intro x y h
    apply Subtype.ext
    exact (hdec x).symm.trans ((congrArg (unaryDecoder a g) h).trans (hdec y))
  let B := Finset.univ.image b
  have hB : B.card = D.card := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_coe]
  obtain ⟨k, s, hminor, hmax⟩ := exists_maximal_chord_pair g
  obtain ⟨P⟩ := (hasCommonChordMinors_iff_minorPair g s).mp hminor
  have hocc := hCommon n m k B a g s hminor (chart_row_cap hPres a g hdec)
  rw [hB] at hocc
  obtain ⟨E, hED, e, _, _, hmass, _, hinj, hloc, hpres⟩ :=
    pentagon_locality_one_slice b offset a g hdec hPres s P hmax
  have hsmall : SparseInverse.L 1 * (m-2*k) ≤ (SparseInverse.L 1+1)*n := by
    have hbase : SparseInverse.L 1 * m ≤ (SparseInverse.L 1+1)*n := by
      change 384160000000*m ≤ 384160000001*n at hwidth
      change 40000000*m ≤ 40000001*n
      omega
    exact (Nat.mul_le_mul_left _ (Nat.sub_le m _)).trans hbase
  have hsparse := SparseInverse.sparse_inverse_bound 1 n (m-2*k) (by decide) hsmall E
    (fun x j => b ⟨x.val, hED x.property⟩ (e j))
    (fun x j => offset ⟨x.val, hED x.property⟩ (e j)) hinj hloc hpres
  exact pentagon_chord_budget hocc (by simpa only [Nat.mul_comm] using hmass) hsparse hwidth

theorem pentagon_unary_sum_of_commonChordLoss (hCommon : pentagonCommonChordLoss) :
    pentagonUnarySumStatement := by
  refine ⟨4*2401*SparseInverse.L 1, by decide, ?_⟩
  intro n m hwidth D b offset hInv hPres
  exact pentagon_unary_sum_bound hCommon hwidth D b offset hInv hPres

/-- This is the same conclusion as specializing the frozen general statement. -/
theorem pentagon_unary_sum_of_general (h : unarySumStatement) : pentagonUnarySumStatement := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact h 5 2 (by decide) (by decide)

end RelabeledInverse

#print axioms RelabeledInverse.pentagon_unary_sum_bound
#print axioms RelabeledInverse.pentagon_unary_sum_of_commonChordLoss
#print axioms RelabeledInverse.pentagon_unary_sum_of_general
