import Publication.StructuralRounding.Source.Methods42ChainExactStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks FractionalResidual
open scoped BigOperators

variable {l h r n : ℕ} (E : TripartiteIncidence l h r)
  (enc : ChainCore l (2*h+l) r ≃ Fin n)

def evenHinge (j : Fin h) : Fin (2*h+l) := ⟨2*j.val, by have := j.isLt; omega⟩
def beforeHinge (j : Fin h) : Fin (2*h+l+1) := ⟨2*j.val, by have := j.isLt; omega⟩
def afterHinge (j : Fin h) : Fin (2*h+l+1) := ⟨2*j.val+1, by have := j.isLt; omega⟩
def outerPivot (i : Fin l) : Fin (2*h+l+1) := ⟨2*h+i.val, by have := i.isLt; omega⟩

theorem owner_injective : Function.Injective (@coverOwner l h r) := by
  intro a b he
  rcases a with i | j | v <;> rcases b with i' | j' | v' <;>
    simp [coverOwner,Fin.mk.injEq] at he ⊢
  all_goals first | assumption | exact Fin.ext he

def ownerEmbed : CoverVertex l h r ↪ Fin n :=
  ⟨fun v => enc (coverOwner v), enc.injective.comp owner_injective⟩

@[simp] theorem owner_mem (C : Finset (CoverVertex l h r)) (v : CoverVertex l h r) :
    enc (coverOwner v) ∈ C.map (ownerEmbed enc) ↔ v ∈ C :=
  Finset.mem_map' (ownerEmbed enc)

theorem pivot_absent (C : Finset (CoverVertex l h r)) (p : Fin (2*h+l+1)) :
    enc (pivot p) ∉ C.map (ownerEmbed enc) := by
  intro hp
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hp
  have he := enc.injective hv
  rcases v with i | j | a <;> cases he

theorem roles_forward : LocalForward (coverAttachments E) := by
  exact ⟨fun _ _ hh => .inl hh.2.symm,fun _ _ hh => .inl hh.2⟩

def coverRank : (Fin 4 ⊕ ChainCore l (2*h+l) r) → ℕ
  | .inl i => if i.val < 2 then i.val else 5+2*(2*h+l)+i.val
  | .inr (.inl _) => 2
  | .inr (.inr (.inl p)) => 3+2*p.val
  | .inr (.inr (.inr (.inl j))) => 4+2*j.val
  | .inr (.inr (.inr (.inr _))) => 5+2*(2*h+l)

theorem chain_cover_dag : ForwardDag (sourceGraph (coverAttachments E) enc) := by
  refine ⟨fun x => coverRank (x.map id enc.symm), ?_, ?_⟩
  · have rankArc (x y : Fin 4 ⊕ ChainCore l (2*h+l) r) :
        chainArc (coverAttachments E) x y → coverRank x < coverRank y := by
      rcases x with i | x <;> rcases y with j | y
      · simp [chainArc]
      · rcases y with y | y | y | y <;> simp [chainArc,coverRank] <;> rintro rfl <;> simp; omega
      · rcases x with x | x | x | x <;> simp [chainArc,coverRank] <;> rintro rfl <;> simp; omega
      · rcases x with x | x | x | x <;> rcases y with y | y | y | y <;>
          simp [chainArc,coverRank,coverAttachments] <;> intro hv <;>
          omega
    exact fun x y => rankArc (x.map id enc.symm) (y.map id enc.symm)
  · intro i j hij
    change coverRank (.inl i) < coverRank (.inl j)
    simp only [coverRank]
    split <;> split <;> omega

theorem lh_edge {i : Fin l} {p : Fin (2*h+l+1)} {j : Fin (2*h+l)}
    (hi : (coverAttachments E).enter i p) (hj : (coverAttachments E).intoHinge p j) :
    ∃ a : Fin h, j = evenHinge a ∧ E.lh i a = true := by
  obtain ⟨⟨a,ha⟩,hp⟩ := hj
  refine ⟨a,Fin.ext ha,?_⟩
  rcases hi with ⟨b,hb,he⟩ | hi
  · have : a = b := Fin.ext (by omega)
    simpa [this] using he
  · have := a.isLt
    omega

theorem hr_edge {j : Fin (2*h+l)} {p : Fin (2*h+l+1)} {v : Fin r}
    (hj : (coverAttachments E).outOfHinge j p) (hv : (coverAttachments E).exitTo p v) :
    ∃ a : Fin h, j = evenHinge a ∧ E.hr a v = true := by
  obtain ⟨⟨a,ha⟩,hp⟩ := hj
  refine ⟨a,Fin.ext ha,?_⟩
  rcases hv with ⟨b,hb,he⟩ | ⟨b,hb,_⟩
  · have : a = b := Fin.ext (by omega)
    simpa [this] using he
  · have := a.isLt
    omega

theorem lr_edge {i : Fin l} {p : Fin (2*h+l+1)} {v : Fin r}
    (hi : (coverAttachments E).enter i p) (hv : (coverAttachments E).exitTo p v) :
    E.lr i v = true := by
  rcases hi with ⟨a,ha,_⟩ | hi <;> rcases hv with ⟨b,hb,he⟩ | ⟨b,hb,he⟩
  · omega
  · have := a.isLt
    omega
  · have := b.isLt
    omega
  · have : i = b := Fin.ext (by omega)
    simpa [this] using he

theorem cover_iff_requests (C : Finset (CoverVertex l h r)) :
    ThreeRequests (sourceGraph (coverAttachments E) enc) (C.map (ownerEmbed enc)) ↔
      TripartiteCover E C := by
  classical
  constructor
  · intro hok
    have hit {S} (hs : Triple (coverAttachments E) enc S) :=
      requests_hit_support.mp hok S (triple_forbidden hs)
    refine ⟨?_,?_,?_⟩
    · intro i j he
      obtain ⟨v,hv,hd⟩ := hit (.lh i (beforeHinge j) (evenHinge j)
        (.inl ⟨j,rfl,he⟩) ⟨⟨j,rfl⟩,rfl⟩)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact .inl ((owner_mem enc C (.inl i)).mp hd)
      · exact (pivot_absent enc C _ hd).elim
      · exact .inr ((owner_mem enc C (.inr (.inl j))).mp hd)
    · intro j i he
      obtain ⟨v,hv,hd⟩ := hit (.hr (evenHinge j) (afterHinge j) i
        ⟨⟨j,rfl⟩,rfl⟩ (.inl ⟨j,rfl,he⟩))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact .inl ((owner_mem enc C (.inr (.inl j))).mp hd)
      · exact (pivot_absent enc C _ hd).elim
      · exact .inr ((owner_mem enc C (.inr (.inr i))).mp hd)
    · intro i j he
      obtain ⟨v,hv,hd⟩ := hit (.lr i (outerPivot i) j (.inr rfl) (.inr ⟨i,rfl,he⟩))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact .inl ((owner_mem enc C (.inl i)).mp hd)
      · exact (pivot_absent enc C _ hd).elim
      · exact .inr ((owner_mem enc C (.inr (.inr j))).mp hd)
  · intro hc
    apply triples_cut
    intro S hs
    cases hs with
    | lh i p j hi hj =>
      obtain ⟨a,rfl,he⟩ := lh_edge E hi hj
      rcases hc.1 i a he with hl | hh
      · exact ⟨enc (left i),by simp,(owner_mem enc C (.inl i)).mpr hl⟩
      · exact ⟨enc (hinge (evenHinge a)),by simp,(owner_mem enc C (.inr (.inl a))).mpr hh⟩
    | hr j p i hj hi =>
      obtain ⟨a,rfl,he⟩ := hr_edge E hj hi
      rcases hc.2.1 a i he with hh | hr
      · exact ⟨enc (hinge (evenHinge a)),by simp,(owner_mem enc C (.inr (.inl a))).mpr hh⟩
      · exact ⟨enc (right i),by simp,(owner_mem enc C (.inr (.inr i))).mpr hr⟩
    | lr i p j hi hj =>
      rcases hc.2.2 i j (lr_edge E hi hj) with hl | hr
      · exact ⟨enc (left i),by simp,(owner_mem enc C (.inl i)).mpr hl⟩
      · exact ⟨enc (right j),by simp,(owner_mem enc C (.inr (.inr j))).mpr hr⟩

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
