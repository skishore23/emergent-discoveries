import Publication.SymmetricParityFiber.Cycle47NativeFiber
import Publication.SymmetricParityFiber.Cycle47BooleanZeta

namespace Emergent.SymmetricRank

/-- Identify a binary word with the subset of coordinates equal to one. -/
noncomputable def bitSupport (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ZMod 2) ≃ Finset ι where
  toFun b := Finset.univ.filter (fun i => b i = 1)
  invFun S i := if i ∈ S then 1 else 0
  left_inv b := by
    funext i
    have hb : b i = 0 ∨ b i = 1 := by
      generalize b i = x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hb with h | h <;> simp [h]
  right_inv S := by
    ext i
    by_cases h : i ∈ S <;> simp [h]

theorem bitSupport_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (i : ι) :
    (bitSupport ι).symm S i = if i ∈ S then 1 else 0 := rfl

-- The local bit-factorization from Cycle21NativeCover, on an arbitrary coordinate type.
private theorem sum_bits (f : ZMod 2 → ZMod 2) :
    ∑ x, f x = f 0 + f 1 := by
  calc
    _ = ∑ x : Fin 2, f (ZMod.finEquiv 2 x) :=
      Fintype.sum_equiv (ZMod.finEquiv 2).toEquiv.symm _ _ (by simp)
    _ = _ := Fin.sum_univ_two _

private theorem sum_bit_products {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ZMod 2 → ZMod 2) :
    (∑ x : ι → ZMod 2, ∏ i, f i (x i)) = ∏ i, ∑ b, f i b := by
  classical
  simpa using Finset.sum_prod_piFinset (Finset.univ : Finset (ZMod 2)) f

private noncomputable def leftBit {ι : Type*} (T : Finset ι) (i : ι) (b : ZMod 2) :
    ZMod 2 := by
  classical
  exact if i ∈ T then b else 1

private noncomputable def rightBit {ι : Type*} (S : Finset ι) (i : ι) (b : ZMod 2) :
    ZMod 2 := by
  classical
  exact if i ∈ S then 1 else 1 + b

private noncomputable def monomialToBits (ι : Type*) [Fintype ι] :
    Matrix (ι → ZMod 2) (Finset ι) (ZMod 2) :=
  fun x S => ∏ i, rightBit S i (x i)

private noncomputable def bitsToMonomial (ι : Type*) [Fintype ι] :
    Matrix (Finset ι) (ι → ZMod 2) (ZMod 2) :=
  fun T x => ∏ i, leftBit T i (x i)

private theorem local_shift {ι : Type*} [DecidableEq ι] (S T : Finset ι) (i : ι) (g : ZMod 2) :
    (∑ b, leftBit T i b * rightBit S i (b+g)) =
      if (i ∈ S → i ∈ T) ∧ (i ∈ T → i ∉ S → g = 1) then 1 else 0 := by
  rw [sum_bits]
  have hg : g = 0 ∨ g = 1 := by
    fin_cases g
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hg with rfl | rfl <;> by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [leftBit,rightBit,hs,ht,h11]

private theorem prod_indicator {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] [Decidable (∀ i, p i)] :
    (∏ i, if p i then (1 : ZMod 2) else 0) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem shifted_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ZMod 2) (S T : Finset ι) :
    (∑ x : ι → ZMod 2, bitsToMonomial ι T x * monomialToBits ι (x+g) S) =
      if S ⊆ T ∧ ∀ i ∈ T \ S, g i = 1 then 1 else 0 := by
  classical
  simp only [bitsToMonomial,monomialToBits, ← Finset.prod_mul_distrib, Pi.add_apply]
  rw [sum_bit_products (fun i b => leftBit T i b * rightBit S i (b+g i))]
  simp only [local_shift, prod_indicator]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨fun i hi => (h i).1 hi, fun i hi =>
      (h i).2 (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2⟩
  · rintro ⟨hst,h⟩ i
    exact ⟨fun hi => hst hi, fun ht hs => h i (Finset.mem_sdiff.mpr ⟨ht,hs⟩)⟩

private theorem left_incidence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ι) (x : ι → ZMod 2) :
    bitsToMonomial ι D x = (binaryZeta ι).transpose D (bitSupport ι x) := by
  classical
  unfold bitsToMonomial
  change _ = if D ⊆ bitSupport ι x then 1 else 0
  have h (i : ι) : leftBit D i (x i) = if i ∈ D → x i = 1 then 1 else 0 := by
    have hx : x i = 0 ∨ x i = 1 := by
      generalize x i = b
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx with hx | hx <;> by_cases hi : i ∈ D <;> simp [leftBit,hi,hx]
  simp_rw [h]
  rw [prod_indicator]
  simp [bitSupport,Finset.subset_iff]

private theorem right_incidence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset ι) (x : ι → ZMod 2) :
    monomialToBits ι x C = (binaryZeta ι).transpose (bitSupport ι x) C := by
  classical
  unfold monomialToBits
  change _ = if bitSupport ι x ⊆ C then 1 else 0
  have h (i : ι) : rightBit C i (x i) = if x i = 1 → i ∈ C then 1 else 0 := by
    have hx : x i = 0 ∨ x i = 1 := by
      generalize x i = b
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx with hx | hx <;> by_cases hi : i ∈ C <;> simp [rightBit,hi,hx,binary_add_self]
  simp_rw [h]
  rw [prod_indicator]
  simp [bitSupport,Finset.subset_iff]

theorem shifted_support_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ZMod 2) (C D : Finset ι) :
    (∑ x : Finset ι, (binaryZeta ι).transpose D x *
        (binaryZeta ι).transpose (bitSupport ι ((bitSupport ι).symm x + g)) C) =
      if C ⊆ D then ∏ i ∈ D \ C, g i else 0 := by
  classical
  rw [← (bitSupport ι).sum_comp]
  simp only [Equiv.symm_apply_apply, ← left_incidence, ← right_incidence, shifted_entry]
  by_cases h : C ⊆ D
  · simp only [h, true_and, ite_true]
    by_cases hg : ∀ i ∈ D \ C, g i = 1
    · rw [ite_eq_left hg, Finset.prod_eq_one hg]
    · rw [ite_eq_right hg]
      push Not at hg
      obtain ⟨i, hi, hn⟩ := hg
      have hz : g i = 0 := by
        generalize g i = b at hn ⊢
        fin_cases b
        · rfl
        · exact (hn rfl).elim
      exact (Finset.prod_eq_zero hi hz).symm
  · simp [h]

#print axioms shifted_support_entry

end Emergent.SymmetricRank
