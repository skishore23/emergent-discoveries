import DowTreeBasic
import ScaleDiagonalProof
import CutoffAmalgamationProof

namespace TopologyChallenge.BernerJuhasz.DowTree

open Set

theorem cutoff_in_cone {g : ℕ → ℕ} (t : Node) : cutoff g t ⊆ cone t :=
  fun _ ⟨j, h, _⟩ => (List.suffix_cons j t).trans h

theorem cutoff_branch_finite (g : ℕ → ℕ) (t : Node) (j : ℕ) :
    (cutoff g t ∩ cone (j :: t)).Finite := by
  refine ((finite_Iio (g (rank (j :: t)))).preimage_embedding rankEmb).subset ?_
  rintro u ⟨⟨k, hk, hrank⟩, hj⟩
  rw [branch_unique hk hj] at hrank
  exact hrank

theorem cutoff_respects_core (g : ℕ → ℕ) {U : Set Node} (hU : U ∈ core)
    {t : Node} (ht : t ∈ U) : (cutoff g t \ U).Finite := by
  rcases hU with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · refine finite_empty.subset ?_
    rintro u ⟨hu, hnu⟩
    exact (hnu (ht.trans (cutoff_in_cone t hu))).elim
  by_cases he : v ∈ cone t
  · obtain ⟨j, hj⟩ := has_branch he (fun h => ht (h ▸ List.suffix_rfl))
    apply (cutoff_branch_finite g t j).subset
    intro u hu
    have huv : v <:+ u := by simpa [cone] using hu.2
    exact ⟨hu.1, hj.trans huv⟩
  · refine finite_empty.subset ?_
    intro u hu
    have huv : v <:+ u := by simpa [cone] using hu.2
    exact (he ((suffix_comparable huv (cutoff_in_cone t hu.1)).resolve_left ht)).elim

theorem cutoff_respects_legal {g : ℕ → ℕ} (hg : Monotone g) {t : Node}
    (ht : t ∈ legal g) : (cutoff g t \ legal g).Finite := by
  apply (cutoff_branch_finite g t (g (rank t))).subset
  rintro u ⟨⟨j, hj, hrank⟩, hbad⟩
  refine ⟨⟨j, hj, hrank⟩, ?_⟩
  by_cases he : j = g (rank t)
  · exact he ▸ hj
  exfalso
  apply hbad
  intro k v hv
  rcases suffix_comparable hv hj with hvj | hjv
  · rcases List.suffix_cons_iff.mp hvj with he' | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he'
      exact he
    · exact ht k v h
  · rcases List.suffix_cons_iff.mp hjv with he' | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he'
      exact he
    · have hlabel := (label_lt_rank v k).trans_le (rank_le_of_suffix hv)
      exact ((hlabel.trans hrank).trans_le (hg (rank_le_of_suffix h))).ne

variable {ι : Type} [LinearOrder ι] (s : BoundingScale ι)

theorem cutoff_grows {i j : ι} (hij : i ≤ j) (t : Node) :
    (cutoff (s.g i) t \ cutoff (s.g j) t).Finite := by
  obtain ⟨N, hN⟩ := s.grows hij
  let p := (childEmb t).trans rankEmb
  have hbad := (finite_Iio N).preimage_embedding p
  refine (hbad.biUnion (t := fun a => cutoff (s.g i) t ∩ cone (a :: t))
    (fun a _ => cutoff_branch_finite (s.g i) t a)).subset ?_
  rintro u ⟨⟨a, ha, hrank⟩, hu⟩
  refine mem_iUnion₂.mpr ⟨a, ?_, ⟨a, ha, hrank⟩, ha⟩
  by_contra hNa
  exact hu ⟨a, ha, hrank.trans_le (hN _ (le_of_not_gt hNa))⟩

theorem branch_finite {S : Set Node} {t : Node}
    (hS : @ConvergesAsSet Node (base s) S t) (j : ℕ) :
    (S ∩ cone (j :: t)).Finite := by
  have ht : t ∈ (cone (j :: t))ᶜ := fun h => by
    have hlen := List.IsSuffix.length_le h
    simp at hlen
  simpa only [sdiff_compl] using hS _ (cone_compl_open s (j :: t)) ht

theorem branches {S : Set Node} {t : Node} (hinf : S.Infinite)
    (hS : @ConvergesAsSet Node (base s) S t) :
    ∃ (j : ℕ ↪ ℕ) (point : ℕ ↪ Node), ∀ n, point n ∈ S ∩ cone (j n :: t) := by
  classical
  let occupied := {j : ℕ | (S ∩ cone (j :: t)).Nonempty}
  have hocc : occupied.Infinite := by
    by_contra hfinite
    have hfin := (Set.not_infinite.mp hfinite).biUnion
      (t := fun j => S ∩ cone (j :: t)) (fun j _ => branch_finite s hS j)
    have houtside := hS _ (cone_open s t) (List.suffix_rfl : t <:+ t)
    apply hinf ((houtside.union ((finite_singleton t).union hfin)).subset ?_)
    intro u hu
    by_cases huc : u ∈ cone t
    · by_cases he : u = t
      · exact Or.inr (Or.inl he)
      · obtain ⟨j, hj⟩ := has_branch huc he
        exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨j, ⟨u, hu, hj⟩, hu, hj⟩))
    · exact Or.inl ⟨hu, huc⟩
  let chooseJ := hocc.natEmbedding occupied
  let j := chooseJ.trans (Function.Embedding.subtype (· ∈ occupied))
  have present (n : ℕ) : (S ∩ cone (j n :: t)).Nonempty := (chooseJ n).property
  choose point hp using present
  have hinj : Function.Injective point := by
    intro n m he
    apply j.injective
    have hm := (hp m).2
    rw [← he] at hm
    exact branch_unique (hp n).2 hm
  exact ⟨j, ⟨point, hinj⟩, hp⟩

theorem cutoff_captures {S : Set Node} {t : Node} (hinf : S.Infinite)
    (hS : @ConvergesAsSet Node (base s) S t) : ∃ i, (S ∩ cutoff (s.g i) t).Infinite := by
  obtain ⟨j, point, hp⟩ := branches s hinf hS
  let p := (j.trans (childEmb t)).trans rankEmb
  obtain ⟨i, hi⟩ := scaleRestriction s p univ (fun n => rank (point n)) infinite_univ
  refine ⟨i, (hi.image point.injective.injOn).mono ?_⟩
  rintro u ⟨n, hn, rfl⟩
  exact ⟨(hp n).1, j n, (hp n).2, hn.2⟩

def cutoffInput : CutoffInput Node ι (base s) where
  core := core
  generator i := legal (s.g i)
  cutoff i := cutoff (s.g i)
  generated := rfl
  countablyBounded := s.countablyBounded
  initialBound := s.initialBound
  captures := cutoff_captures s
  grows := cutoff_grows s
  respectsCore := fun _ _ hU _ ht => cutoff_respects_core _ hU ht
  respectsIndex := fun i _ ht => cutoff_respects_legal (s.inc i).monotone ht

theorem children_converge (t : Node) : @ConvergesAsSet Node (base s) (range (childEmb t)) t := by
  obtain ⟨i, _⟩ := s.unbounded (fun _ => 0)
  apply converges_of_subbasis
  rintro U (hU | ⟨j, rfl⟩) ht
  · have hsub : range (childEmb t) ⊆ cutoff (s.g i) t := by
      rintro u ⟨a, rfl⟩
      exact ⟨a, List.suffix_rfl, s.above i (rank (a :: t))⟩
    exact (cutoff_respects_core _ hU ht).subset (sdiff_subset_sdiff_left hsub)
  · refine (finite_singleton (s.g j (rank t) :: t)).subset ?_
    rintro u ⟨⟨a, rfl⟩, hu⟩
    by_contra hne
    exact hu (legal_child ht (fun ha => hne (congrArg (fun a => a :: t) ha)))

end TopologyChallenge.BernerJuhasz.DowTree
