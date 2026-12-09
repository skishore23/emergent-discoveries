import SparseInverseAligned

namespace SparseInverse

variable {n m : ℕ} {D : Finset (Word n)} {b : Domain D → Word m}

structure HubSlice (D : Finset (Word n)) (b : Domain D → Word m) (H : Finset (Fin m)) where
  retained : Finset (Word n)
  subset : retained ⊆ D
  fixed : ↑H → ZMod 5
  common : ∀ (x : Domain retained) (j : ↑H), b (includeDomain subset x) j.val = fixed j
  kept : Fin (m-H.card) ≃ {j : Fin m // j ∉ H}
  mass : D.card ≤ 5^H.card * retained.card

def HubSlice.projectedBin {H : Finset (Fin m)} (S : HubSlice D b H)
    (x : Domain S.retained) : Word (m-H.card) :=
  fun i => b (includeDomain S.subset x) (S.kept i).val

def HubSlice.projectedOffset {H : Finset (Fin m)} (S : HubSlice D b H)
    (offset : Domain D → Fin m → ℝ) (x : Domain S.retained) (i : Fin (m-H.card)) : ℝ :=
  offset (includeDomain S.subset x) (S.kept i).val

theorem exists_hubSlice (H : Finset (Fin m)) : Nonempty (HubSlice D b H) := by
  classical
  let f (x : Domain D) (j : ↑H) := b x j.val
  obtain ⟨v, hv⟩ := ArbitraryAffine.exists_large_value_fiber (Finset.univ : Finset (Domain D)) f
  let A := Finset.univ.filter (fun x => f x = v)
  let E := A.image Subtype.val
  have he : E.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hED : E ⊆ D := fun _ hx => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    exact x.property
  have hm : Fintype.card {j : Fin m // j ∉ H} = m-H.card := by
    rw [Fintype.card_subtype_compl]
    simp
  refine ⟨⟨E, hED, v, ?_, (Fintype.equivFinOfCardEq hm).symm, ?_⟩⟩
  · intro x j
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp x.property
    have hye : y = includeDomain hED x := Subtype.ext heq
    exact congrFun (hye ▸ (Finset.mem_filter.mp hy).2) j
  · rw [he]
    simpa [A, ZMod.card] using hv

theorem HubSlice.projected_injective {H : Finset (Fin m)} (S : HubSlice D b H)
    (hb : Function.Injective b) : Function.Injective S.projectedBin := by
  classical
  intro x y h
  have he := hb (show b (includeDomain S.subset x) = b (includeDomain S.subset y) from by
    funext j
    by_cases hj : j ∈ H
    · exact (S.common x ⟨j, hj⟩).trans (S.common y ⟨j, hj⟩).symm
    · obtain ⟨i, hi⟩ := S.kept.surjective ⟨j, hj⟩
      have hh := congrFun h i
      simpa only [projectedBin, hi] using hh)
  exact Subtype.ext (congrArg (fun z : Domain D => z.val) he)

theorem HubSlice.projected_preserves {H : Finset (Fin m)} (S : HubSlice D b H)
    {offset : Domain D → Fin m → ℝ} (h : Preserves b offset) :
    Preserves S.projectedBin (S.projectedOffset offset) := by
  classical
  refine ⟨fun x j => h.1 _ _, ?_⟩
  intro x y hxy
  obtain ⟨j, hj⟩ := preserves_separation h (includeDomain S.subset x) (includeDomain S.subset y) hxy
  have hn : j ∉ H := by
    intro he
    exact equal_bin_not_separated h ((S.common x ⟨j, he⟩).trans (S.common y ⟨j, he⟩).symm) hj
  obtain ⟨i, hi⟩ := S.kept.surjective ⟨j, hn⟩
  refine ⟨i, ?_⟩
  simpa only [position, projectedBin, projectedOffset, hi, StrictSeparated, ArbitraryAffine.Separated, Nat.cast_ofNat]
    using hj

theorem HubSlice.normalized_mass {H : Finset (Fin m)} (S : HubSlice D b H) :
    D.card * 5^(m-H.card) ≤ S.retained.card * 5^m := by
  have hc : H.card ≤ m := by simpa using Finset.card_le_univ H
  calc
    _ ≤ (5^H.card * S.retained.card) * 5^(m-H.card) := Nat.mul_le_mul_right _ S.mass
    _ = S.retained.card * (5^H.card * 5^(m-H.card)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hc]

end SparseInverse
