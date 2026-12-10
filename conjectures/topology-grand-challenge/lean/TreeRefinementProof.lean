import TreeRefinementSpec

namespace TopologyChallenge.BernerJuhasz

open Set TopologicalSpace

theorem converges_of_subbasis {X : Type} {g : Set (Set X)} {I : Set X} {x : X}
    (h : ∀ U ∈ g, x ∈ U → (I \ U).Finite) :
    @ConvergesAsSet X (generateFrom g) I x := by
  intro U hU
  change GenerateOpen g U at hU
  induction hU with
  | basic U hU => exact h U hU
  | univ => simp
  | inter U V _ _ hU hV =>
    intro hx
    rw [sdiff_inter]
    exact (hU hx.1).union (hV hx.2)
  | sUnion family _ ih =>
    rintro ⟨U, hU, hx⟩
    exact (ih U hU hx).subset (sdiff_subset_sdiff_right (subset_sUnion_of_mem hU))

theorem ConvergesAsSet.subset {X : Type} [TopologicalSpace X] {I J : Set X} {x : X}
    (h : ConvergesAsSet I x) (hJI : J ⊆ I) : ConvergesAsSet J x :=
  fun U hU hx => (h U hU hx).subset (sdiff_subset_sdiff_left hJI)

private theorem hull_mono {X : Type} (base : TopologicalSpace X) :
    Monotone (limitHull base) := by
  intro A B hAB x hx
  rcases hx with hx | ⟨I, hIA, hI, hIx⟩
  · exact Or.inl (hAB hx)
  · exact Or.inr ⟨I, hIA.trans hAB, hI, hIx⟩

private theorem blocked_intro {X : Type} {base : TopologicalSpace X} {cone : X → Set X}
    {A : Set X} {u x : X} (hu : u ∈ limitHull base A) (hx : x ∈ cone u) :
    x ∈ blocked base cone A :=
  mem_iUnion₂.mpr ⟨u, hu, hx⟩

private theorem hull_subset_clopen {X : Type} (base : TopologicalSpace X) {A C : Set X}
    (hAC : A ⊆ C) (hC : @IsClopen X base C) :
    limitHull base A ⊆ C := by
  let : TopologicalSpace X := base
  intro x hx
  rcases hx with hx | ⟨I, hIA, hI, hIx⟩
  · exact hAC hx
  by_contra hxc
  have hfin := hIx Cᶜ hC.isClosed.isOpen_compl hxc
  apply hI (hfin.subset ?_)
  exact fun z hz => ⟨hz, by simpa using hAC (hIA hz)⟩

private theorem old_le {X : Type} (base : TopologicalSpace X) (cone : X → Set X)
    (h : RefinementInput X base cone) : refined base cone ≤ base := by
  let : TopologicalSpace X := base
  have heq := (@isTopologicalBasis_isClopen X base h.zeroDimensional).eq_generateFrom
  exact (generateFrom_anti subset_union_left).trans_eq heq.symm

private theorem new_open {X : Type} (base : TopologicalSpace X) (cone : X → Set X) (A : Set X) :
    @IsOpen X (refined base cone) (blocked base cone A)ᶜ :=
  isOpen_generateFrom_of_mem (Or.inr (mem_range_self A))

private theorem blocked_open_old {X : Type} (base : TopologicalSpace X) (cone : X → Set X)
    (h : RefinementInput X base cone) (A : Set X) : @IsOpen X base (blocked base cone A) := by
  let : TopologicalSpace X := base
  exact isOpen_iUnion fun u => isOpen_iUnion fun _ => (h.coneClopen u).isOpen

private theorem refined_zero_dimensional {X : Type}
    (base : TopologicalSpace X) (cone : X → Set X) (h : RefinementInput X base cone) :
    @ZeroDimensionalSpace X (refined base cone) := by
  let : TopologicalSpace X := refined base cone
  have hopen := TopologicalSpace.le_def.mp (old_le base cone h)
  have genClopen : ∀ U ∈ {U | @IsClopen X base U} ∪
      range (fun A => (blocked base cone A)ᶜ), IsClopen U := by
    rintro U (hU | ⟨A, rfl⟩)
    · change @IsClopen X base U at hU
      exact ⟨isOpen_compl_iff.mp (hopen Uᶜ ((@isOpen_compl_iff X U base).mpr hU.1)), hopen U hU.2⟩
    · refine ⟨(hopen _ (blocked_open_old base cone h A)).isClosed_compl, new_open base cone A⟩
  apply ZeroDimensionalSpace.of_isTopologicalBasis _ (isTopologicalBasis_of_subbasis rfl)
  rintro U ⟨family, ⟨hfin, hsub⟩, rfl⟩
  exact ⟨isClosed_sInter fun V hV => (genClopen V (hsub hV)).isClosed,
    hfin.isOpen_sInter fun V hV => (genClopen V (hsub hV)).isOpen⟩

private theorem converge_refined {X : Type} (base : TopologicalSpace X) (cone : X → Set X)
    (h : RefinementInput X base cone) {I : Set X} {x : X}
    (hIx : @ConvergesAsSet X base I x) : @ConvergesAsSet X (refined base cone) I x := by
  let : TopologicalSpace X := base
  apply converges_of_subbasis
  rintro U (hU | ⟨A, rfl⟩) hx
  · exact hIx U hU.2 hx
  let J := ancestors cone I ∩ limitHull base A
  have hJ : J.Finite := by
    by_contra hinf
    have hxHull : x ∈ limitHull base (limitHull base A) :=
      Or.inr ⟨J, inter_subset_right, hinf, (h.ancestorsConverge hIx).subset inter_subset_left⟩
    rw [h.hullIdempotent] at hxHull
    exact hx (blocked_intro hxHull (h.selfMem x))
  have hcones : (⋃ u ∈ J, I ∩ cone u).Finite :=
    hJ.biUnion fun u hu => by
      have hxc : x ∈ (cone u)ᶜ := fun hxu => hx (blocked_intro hu.2 hxu)
      simpa only [sdiff_compl] using hIx _ (h.coneClopen u).isClosed.isOpen_compl hxc
  apply hcones.subset
  intro z hz
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp (show z ∈ blocked base cone A from by simpa using hz.2)
  exact mem_iUnion₂.mpr ⟨u, ⟨⟨z, hz.1, hzu⟩, hu⟩, hz.1, hzu⟩

private theorem hull_of_closure {X : Type} (base : TopologicalSpace X) (cone : X → Set X)
    (h : RefinementInput X base cone) {A : Set X} :
    @closure X (refined base cone) A ⊆ limitHull base A := by
  let : TopologicalSpace X := refined base cone
  intro x hclosure
  by_contra hx
  let C := A ∩ cone x
  have hxc : x ∉ blocked base cone C := by
    intro hblock
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hblock
    have hux := hull_subset_clopen base inter_subset_right (h.coneClopen x) hu
    have hux_eq := h.antisymm hux hxu
    subst u
    exact hx (hull_mono base inter_subset_left hu)
  have hopen := TopologicalSpace.le_def.mp (old_le base cone h)
  have hs : IsOpen (cone x ∩ (blocked base cone C)ᶜ) :=
    (hopen _ (h.coneClopen x).2).inter (new_open base cone C)
  obtain ⟨z, hz, hzA⟩ := mem_closure_iff.mp hclosure _ hs ⟨h.selfMem x, hxc⟩
  exact hz.2 (blocked_intro (Or.inl (show z ∈ C from ⟨hzA, hz.1⟩)) (h.selfMem z))

private theorem seq_of_convergent_set {X : Type} [TopologicalSpace X] {I A : Set X} {x : X}
    (hIA : I ⊆ A) (hI : I.Infinite) (hIx : ConvergesAsSet I x) : x ∈ seqClosure A := by
  let enumerate := (hI.natEmbedding I).trans (Function.Embedding.subtype (· ∈ I))
  refine ⟨enumerate, fun n => hIA ((hI.natEmbedding I n).property), tendsto_atTop_nhds.mpr ?_⟩
  intro U hx hU
  have hbad := (hIx U hU hx).preimage_embedding enumerate
  obtain ⟨N, hN⟩ := Set.finite_iff_bddAbove.1 hbad
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hnot
  have hnBad : n ∈ enumerate ⁻¹' (I \ U) := ⟨(hI.natEmbedding I n).property, hnot⟩
  exact (Nat.not_succ_le_self N) (hn.trans (hN hnBad))

theorem treeRefinement : treeRefinementStatement := by
  intro X base cone h
  let τ := refined base cone
  let : TopologicalSpace X := τ
  have hle : τ ≤ base := old_le base cone h
  have hequiv (I : Set X) (x : X) : ConvergesAsSet I x ↔ @ConvergesAsSet X base I x :=
    ⟨fun hIx U hU hx => hIx U (TopologicalSpace.le_def.mp hle U hU) hx,
      converge_refined base cone h⟩
  have : ZeroDimensionalSpace X := refined_zero_dimensional base cone h
  refine ⟨hle, hequiv, t1Space_antitone hle h.t1, inferInstance, ⟨?_⟩⟩
  intro A x hx
  rcases hull_of_closure base cone h hx with hxA | ⟨I, hIA, hI, hIx⟩
  · exact ⟨fun _ => x, fun _ => hxA, tendsto_const_nhds⟩
  · exact seq_of_convergent_set hIA hI ((hequiv I x).2 hIx)

#print axioms treeRefinement

end TopologyChallenge.BernerJuhasz
