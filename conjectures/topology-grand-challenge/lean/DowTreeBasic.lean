import DowTreeSpec
import TreeRefinementProof

namespace TopologyChallenge.BernerJuhasz.DowTree

open Set TopologicalSpace

theorem rank_lt_child (t : Node) (j : ℕ) : rank t < rank (j :: t) :=
  Nat.lt_succ_of_le (Nat.right_le_pair j (rank t))

theorem label_lt_rank (t : Node) (j : ℕ) : j < rank (j :: t) :=
  Nat.lt_succ_of_le (Nat.left_le_pair j (rank t))

theorem rank_injective : Function.Injective rank := by
  intro t
  induction t with
  | nil =>
    intro u h
    cases u with
    | nil => rfl
    | cons j u => exact ((Nat.ne_of_gt (Nat.zero_lt_succ _)) h.symm).elim
  | cons j t ih =>
    intro u h
    cases u with
    | nil => exact ((Nat.ne_of_gt (Nat.zero_lt_succ _)) h).elim
    | cons k u =>
      have he := Nat.pair_eq_pair.mp (Nat.succ.inj h)
      rw [he.1, ih he.2]

def rankEmb : Node ↪ ℕ := ⟨rank, rank_injective⟩

def childEmb (t : Node) : ℕ ↪ Node := ⟨fun j => j :: t, fun _ _ h => (List.cons.inj h).1⟩

theorem rank_le_of_suffix {t u : Node} (h : t <:+ u) : rank t ≤ rank u := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact le_rfl
  | cons j pre ih => exact ih.trans (rank_lt_child (pre ++ t) j).le

theorem suffix_comparable {t u v : Node} (ht : t <:+ v) (hu : u <:+ v) :
    t <:+ u ∨ u <:+ t := by
  induction v with
  | nil => simp_all
  | cons j v ih =>
    rcases List.suffix_cons_iff.mp ht with rfl | ht'
    · exact Or.inr hu
    rcases List.suffix_cons_iff.mp hu with rfl | hu'
    · exact Or.inl ht
    · exact ih ht' hu'

theorem cone_antisymm {t u : Node} (ht : t ∈ cone u) (hu : u ∈ cone t) : t = u :=
  hu.eq_of_length_le ht.length_le

theorem has_branch {t u : Node} (hu : u ∈ cone t) (hne : u ≠ t) :
    ∃ j, u ∈ cone (j :: t) := by
  induction u with
  | nil =>
    have ht : t = [] := by simpa [cone] using hu
    exact (hne ht.symm).elim
  | cons j u ih =>
    rcases List.suffix_cons_iff.mp hu with ht | ht
    · exact (hne ht.symm).elim
    by_cases h : u = t
    · subst u
      exact ⟨j, List.suffix_rfl⟩
    obtain ⟨k, hk⟩ := ih ht h
    exact ⟨k, hk.trans (List.suffix_cons _ _)⟩

theorem branch_unique {t u : Node} {j k : ℕ}
    (hj : u ∈ cone (j :: t)) (hk : u ∈ cone (k :: t)) : j = k := by
  rcases suffix_comparable hj hk with h | h
  · exact (List.cons.inj (h.eq_of_length rfl)).1
  · exact (List.cons.inj (h.eq_of_length rfl)).1.symm

theorem legal_suffix {g : ℕ → ℕ} {t u : Node} (h : t <:+ u) (hu : u ∈ legal g) :
    t ∈ legal g := fun j v hv => hu j v (hv.trans h)

theorem legal_root (g : ℕ → ℕ) : [] ∈ legal g := by
  intro j t ht
  simp at ht

theorem legal_child {g : ℕ → ℕ} {t : Node} (ht : t ∈ legal g) {j : ℕ}
    (hj : j ≠ g (rank t)) : j :: t ∈ legal g := by
  intro k v hv
  rcases List.suffix_cons_iff.mp hv with h | h
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact hj
  · exact ht k v h

theorem forbidden_child {g : ℕ → ℕ} (t : Node) :
    g (rank t) :: t ∉ legal g :=
  fun h => h _ _ List.suffix_rfl rfl

section Base

variable {ι : Type} [LinearOrder ι] (s : BoundingScale ι)

theorem cone_open (t : Node) : @IsOpen Node (base s) (cone t) :=
  isOpen_generateFrom_of_mem (Or.inl (Or.inl (mem_range_self t)))

theorem cone_compl_open (t : Node) : @IsOpen Node (base s) (cone t)ᶜ :=
  isOpen_generateFrom_of_mem (Or.inl (Or.inr (mem_range_self t)))

theorem cone_clopen (t : Node) : @IsClopen Node (base s) (cone t) :=
  ⟨@isOpen_compl_iff Node _ (base s) |>.mp (cone_compl_open s t), cone_open s t⟩

theorem legal_open (i : ι) : @IsOpen Node (base s) (legal (s.g i)) :=
  isOpen_generateFrom_of_mem (Or.inr (mem_range_self i))

theorem legal_closed (i : ι) : @IsClosed Node (base s) (legal (s.g i)) := by
  let : TopologicalSpace Node := base s
  apply isOpen_compl_iff.mp
  have hEq : (legal (s.g i))ᶜ = ⋃ t : Node, cone (s.g i (rank t) :: t) := by
    classical
    ext u
    constructor
    · intro hu
      have hu' : ¬ (∀ j t, (j :: t) <:+ u → j ≠ s.g i (rank t)) := hu
      push Not at hu'
      obtain ⟨j, t, hs, rfl⟩ := hu'
      exact mem_iUnion.mpr ⟨t, hs⟩
    · rintro hu hlegal
      obtain ⟨t, ht⟩ := mem_iUnion.mp hu
      exact hlegal _ _ ht rfl
  rw [hEq]
  exact isOpen_iUnion (fun t => cone_open s (s.g i (rank t) :: t))

theorem base_zero_dimensional : @ZeroDimensionalSpace Node (base s) := by
  let : TopologicalSpace Node := base s
  have genClopen : ∀ U ∈ core ∪ range (fun i => legal (s.g i)), IsClopen U := by
    rintro U ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨i, rfl⟩)
    · exact cone_clopen s t
    · exact (cone_clopen s t).compl
    · exact ⟨legal_closed s i, legal_open s i⟩
  apply ZeroDimensionalSpace.of_isTopologicalBasis _ (isTopologicalBasis_of_subbasis rfl)
  rintro U ⟨family, ⟨hfin, hsub⟩, rfl⟩
  exact ⟨isClosed_sInter fun V hV => (genClopen V (hsub hV)).isClosed,
    hfin.isOpen_sInter fun V hV => (genClopen V (hsub hV)).isOpen⟩

theorem base_t1 : @T1Space Node (base s) := by
  let : TopologicalSpace Node := base s
  apply t1Space_iff_exists_open.mpr
  intro t u hne
  by_cases hu : u ∈ cone t
  · exact ⟨(cone u)ᶜ, cone_compl_open s u, fun ht => hne (cone_antisymm ht hu),
      fun hu' => hu' List.suffix_rfl⟩
  · exact ⟨cone t, cone_open s t, List.suffix_rfl, hu⟩

theorem ancestors_finite (t : Node) : {u : Node | t ∈ cone u}.Finite :=
  ((finite_Iic (rank t)).preimage_embedding rankEmb).subset
    (fun _ h => rank_le_of_suffix h)

theorem finite_ancestors_of_finite {I : Set Node} (hI : I.Finite) : (ancestors cone I).Finite := by
  refine (hI.biUnion (t := fun t => {u : Node | t ∈ cone u}) fun t _ =>
    ancestors_finite t).subset ?_
  rintro u ⟨t, ht, hu⟩
  exact mem_iUnion₂.mpr ⟨t, ht, hu⟩

theorem ancestors_converge {I : Set Node} {t : Node}
    (hI : @ConvergesAsSet Node (base s) I t) : @ConvergesAsSet Node (base s) (ancestors cone I) t := by
  apply converges_of_subbasis
  rintro U ((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨i, rfl⟩) ht
  · have hfin := (finite_ancestors_of_finite (hI _ (cone_open s v) ht)).union (ancestors_finite v)
    refine hfin.subset ?_
    rintro u ⟨⟨z, hzI, hzu⟩, hu⟩
    by_cases hz : z ∈ cone v
    · exact Or.inr ((suffix_comparable hz hzu).resolve_left hu)
    · exact Or.inl ⟨z, ⟨hzI, hz⟩, hzu⟩
  · refine (finite_ancestors_of_finite (hI _ (cone_compl_open s v) ht)).subset ?_
    rintro u ⟨⟨z, hzI, hzu⟩, hu⟩
    have huv : v <:+ u := by simpa [cone] using hu
    exact ⟨z, ⟨hzI, fun hz => hz (huv.trans hzu)⟩, hzu⟩
  · refine (finite_ancestors_of_finite (hI _ (legal_open s i) ht)).subset ?_
    rintro u ⟨⟨z, hzI, hzu⟩, hu⟩
    exact ⟨z, ⟨hzI, fun hz => hu (legal_suffix hzu hz)⟩, hzu⟩

end Base
end TopologyChallenge.BernerJuhasz.DowTree
