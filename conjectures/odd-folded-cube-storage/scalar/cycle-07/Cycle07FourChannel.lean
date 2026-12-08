import Cycle05Commutator

namespace Emergent.FoldedCube.Rev2

section FourChannel

variable {K W : Type*} [Field K] [char : CharP K 2] [AddCommGroup W] [modK : Module K W]

include char modK

private theorem twice_zero (x : W) : x + x = 0 := by
  rw [← two_smul K, CharTwo.two_eq_zero, zero_smul]

private theorem twice_zero_nat (x : W) : (2 : ℕ) • x = 0 := by
  rw [two_nsmul, twice_zero (K := K)]

private theorem twice_zero_int (x : W) : (2 : ℤ) • x = 0 := by
  have h : ((2 : ℕ) : ℤ) • x = 0 := by
    rw [natCast_zsmul, twice_zero_nat (K := K)]
  exact h

private theorem zero_add_right_iff (x y : W) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = (x + y) + y := by rw [add_assoc, twice_zero (K := K), add_zero]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact twice_zero (K := K) x

omit [CharP K 2] in
def uniformChannelMap (d g : Module.End K W) :
    (W × W × W × W) →ₗ[K] (W × W × W × W) where
  toFun x :=
    (d x.1 + x.2.1 + x.2.2.1 + g x.2.2.2,
     x.1 + d x.2.1 + g x.2.2.1 + x.2.2.2,
     x.1 + g x.2.1 + d x.2.2.1 + x.2.2.2,
     g x.1 + x.2.1 + x.2.2.1 + d x.2.2.2)
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  map_smul' c x := by
    ext <;> simp [smul_add]

theorem uniformChannel_ker_iff (d g : Module.End K W)
    (hd : ∀ v, d (d v) = v) (hg : ∀ v, g (g v) = v)
    (hcomm : ∀ v, g (d v) = d (g v)) (a b c e : W) :
    (a, b, c, e) ∈ (uniformChannelMap d g).ker ↔
      e = d (g a + b + c) ∧
      d a + b ∈ (d + g).ker ∧ d a + c ∈ (d + g).ker := by
  have heq : g a + b + c + d e = 0 ↔ e = d (g a + b + c) := by
    rw [zero_add_right_iff (K := K)]
    constructor <;> intro h
    · simpa only [hd] using (congrArg d h).symm
    · rw [h, hd]
  have h₁ :
      a + d b + g c + d (g a + b + c) = (d + g) (d a + c) := by
    simp only [map_add, LinearMap.add_apply, hd, hcomm]
    abel_nf
    simp [twice_zero_int (K := K)]
  have h₂ :
      a + g b + d c + d (g a + b + c) = (d + g) (d a + b) := by
    simp only [map_add, LinearMap.add_apply, hd, hcomm]
    abel_nf
    simp [twice_zero_int (K := K)]
  have h₃ :
      d a + b + c + g (d (g a + b + c)) =
        d ((d + g) (d a + b) + (d + g) (d a + c)) := by
    simp only [map_add, LinearMap.add_apply, hd, hcomm, hg]
    abel_nf
    simp [twice_zero_int (K := K)]
  rw [LinearMap.mem_ker]
  change (_, _, _, _) = (0, 0, 0, 0) ↔ _
  simp only [Prod.mk.injEq, LinearMap.mem_ker]
  constructor
  · rintro ⟨_, hB, hC, hD⟩
    have he := heq.mp hD
    exact ⟨he, by simpa only [he, h₂] using hC, by simpa only [he, h₁] using hB⟩
  · rintro ⟨he, hq, hr⟩
    refine ⟨?_, ?_, ?_, heq.mpr he⟩
    · rw [he, h₃, hq, hr, add_zero, map_zero]
    · rwa [he, h₁]
    · rwa [he, h₂]

omit char in
private def channelLift (d g : Module.End K W) :
    (W × (d + g).ker × (d + g).ker) →ₗ[K] (W × W × W × W) where
  toFun x := (d x.1, x.1 + x.2.1.val, x.1 + x.2.2.val,
    g x.1 + d (x.2.1.val + x.2.2.val))
  map_add' x y := by
    ext <;> simp [map_add] <;> abel
  map_smul' a x := by
    ext <;> simp [smul_add]

noncomputable def uniformChannelKernelEquiv (d g : Module.End K W)
    (hd : ∀ v, d (d v) = v) (hg : ∀ v, g (g v) = v)
    (hcomm : ∀ v, g (d v) = d (g v)) :
    (W × (d + g).ker × (d + g).ker) ≃ₗ[K] (uniformChannelMap d g).ker := by
  let L := channelLift d g
  let f := L.codRestrict (uniformChannelMap d g).ker (fun x => by
    rcases x with ⟨p,q,r⟩
    change (d p, p + q.val, p + r.val, g p + d (q.val + r.val)) ∈ _
    rw [uniformChannel_ker_iff d g hd hg hcomm, hd]
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_add, hcomm, hd]
      abel_nf
      simp [twice_zero_int (K := K)]
    · rw [show p + (p + q.val) = q.val by
        rw [← add_assoc, twice_zero (K := K), zero_add]]
      exact q.property
    · rw [show p + (p + r.val) = r.val by
        rw [← add_assoc, twice_zero (K := K), zero_add]]
      exact r.property)
  apply LinearEquiv.ofBijective f
  constructor
  · rintro ⟨p,q,r⟩ ⟨p',q',r'⟩ he
    have h := congrArg Subtype.val he
    change (d p, p + q.val, p + r.val, _) = (d p', p' + q'.val, p' + r'.val, _) at h
    simp only [Prod.mk.injEq] at h
    have hp : p = p' := by simpa only [hd] using congrArg d h.1
    subst p'
    exact Prod.ext rfl (Prod.ext (Subtype.ext (add_left_cancel h.2.1))
      (Subtype.ext (add_left_cancel h.2.2.1)))
  · rintro ⟨⟨a,b,c,e⟩, h⟩
    obtain ⟨he,hq,hr⟩ := (uniformChannel_ker_iff d g hd hg hcomm a b c e).mp h
    refine ⟨(d a, ⟨d a + b, hq⟩, ⟨d a + c, hr⟩), Subtype.ext ?_⟩
    change (d (d a), d a + (d a + b), d a + (d a + c),
      g (d a) + d ((d a + b) + (d a + c))) = (a,b,c,e)
    rw [he]
    simp only [Prod.mk.injEq, hd, map_add, hcomm]
    constructor
    · trivial
    constructor
    · rw [← add_assoc, twice_zero (K := K), zero_add]
    constructor
    · rw [← add_assoc, twice_zero (K := K), zero_add]
    · abel_nf
      simp [twice_zero_int (K := K)]

#print axioms uniformChannel_ker_iff
#print axioms uniformChannelKernelEquiv

end FourChannel
end Emergent.FoldedCube.Rev2
