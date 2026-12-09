import Publication.StructuralRounding.Source.Methods41Intervals
import Publication.StructuralRounding.Source.Methods39Supports
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid

open scoped BigOperators

theorem common_denominator {n : ℕ} (x : Fin n → ℚ) (hx : ∀ i, 0 ≤ x i) :
    ∃ (N : ℕ) (m : Fin n → ℤ), 0 < N ∧ (∀ i, 0 ≤ m i) ∧
      ∀ i, x i = (m i : ℚ) / (N : ℚ) := by
  classical
  let N := ∏ i, (x i).den
  have hp : 0 < N := Finset.prod_pos (fun i _ => (x i).den_pos)
  have hd (i : Fin n) : (x i).den ∣ N :=
    Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  choose c hc using hd
  let m (i : Fin n) : ℤ := (x i).num * (c i : ℤ)
  have he (i : Fin n) : x i = (m i : ℚ) / (N : ℚ) := by
    have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hq : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_pos.ne'
    apply (eq_div_iff hn).2
    rw [hc i, Nat.cast_mul]
    have ht := (div_eq_iff hq).mp (x i).num_div_den
    simp only [m,Int.cast_mul,Int.cast_natCast]
    rw [← mul_assoc, ← ht]
  refine ⟨N,m,hp,?_,he⟩
  intro i
  have hn : 0 < (N : ℚ) := by exact_mod_cast hp
  have h := hx i
  rw [he] at h
  have hm : (0 : ℚ) ≤ (m i : ℚ) := by simpa using (le_div_iff₀ hn).mp h
  exact_mod_cast hm

variable {α β : Type} [Fintype α] [Fintype β]

noncomputable def values (N : ℤ) (adj : α → Prop) (m : α → ℤ) : Finset ℤ := by
  classical
  exact insert N ((Finset.univ.filter adj).image m)

theorem values_nonempty (N : ℤ) (adj : α → Prop) (m : α → ℤ) :
    (values N adj m).Nonempty := by
  classical
  exact ⟨N,Finset.mem_insert_self _ _⟩

noncomputable def least (N : ℤ) (adj : α → Prop) (m : α → ℤ) : ℤ :=
  (values N adj m).min' (values_nonempty N adj m)

theorem least_le {N : ℤ} {adj : α → Prop} {m : α → ℤ} {i : α} (hi : adj i) :
    least N adj m ≤ m i := by
  classical
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)

theorem least_cases (N : ℤ) (adj : α → Prop) (m : α → ℤ) :
    least N adj m = N ∨ ∃ i, adj i ∧ m i = least N adj m := by
  classical
  have h : least N adj m ∈ values N adj m := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp h with h | h
  · exact .inl h
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact .inr ⟨i,(Finset.mem_filter.mp hi).2,he⟩

theorem least_nonneg {N : ℤ} {adj : α → Prop} {m : α → ℤ}
    (hn : 0 ≤ N) (hm : ∀ i, 0 ≤ m i) : 0 ≤ least N adj m := by
  rcases least_cases N adj m with he | ⟨i,_,he⟩
  · rwa [he]
  · rw [← he]; exact hm i

theorem least_pair {N p : ℤ} {adj : α → Prop} {other : β → Prop}
    {m : α → ℤ} {v : β → ℤ} (hn : 0 ≤ N) (hp : 0 ≤ p)
    (hm : ∀ i, 0 ≤ m i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i j, adj i → other j → N ≤ m i + v j + p) :
    N ≤ least N adj m + least N other v + p := by
  have h₁ := least_nonneg (adj := adj) hn hm
  have h₂ := least_nonneg (adj := other) hn hv
  rcases least_cases N adj m with he | ⟨i,hi,he⟩
  · omega
  rcases least_cases N other v with hf | ⟨j,hj,hf⟩
  · omega
  · rw [← he,← hf]
    exact h i j hi hj

theorem least_one {N p y : ℤ} {adj : α → Prop} {m : α → ℤ}
    (hp : 0 ≤ p) (hy : 0 ≤ y) (h : ∀ i, adj i → N ≤ m i + y + p) :
    N ≤ least N adj m + y + p := by
  rcases least_cases N adj m with he | ⟨i,hi,he⟩
  · omega
  · rw [← he]
    exact h i hi

theorem scaled_triple {n N : ℕ} {x : Fin n → ℚ} {m : Fin n → ℤ}
    (hp : 0 < N) (he : ∀ i, x i = (m i : ℚ) / (N : ℚ)) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : 1 ≤ ∑ i ∈ ({a,b,c} : Finset (Fin n)), x i) :
    (N : ℤ) ≤ m a + m b + m c := by
  have hn : 0 < (N : ℚ) := by exact_mod_cast hp
  have hh : (1 : ℚ) ≤ x a + (x b + x c) := by
    simpa [Finset.sum_insert,hab,hac,hbc] using h
  rw [he a,he b,he c,← add_div,← add_div] at hh
  have hh' := (le_div_iff₀ hn).mp hh
  rw [one_mul] at hh'
  have hh'' : (N : ℤ) ≤ m a + (m b + m c) := by exact_mod_cast hh'
  omega

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid
