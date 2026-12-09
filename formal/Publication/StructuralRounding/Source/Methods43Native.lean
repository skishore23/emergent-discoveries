import Publication.StructuralRounding.Source.Methods43TrackBijection
import Publication.StructuralRounding.Source.Methods43Literal

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks
open scoped BigOperators

variable {l h r n : ℕ} (E : TripartiteIncidence l h r)
  (enc : ChainCore l (2*h+l) r ≃ Fin n)

def trackInteriors : CoverTrack E → ℕ
  | .inl _ => 6
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 6
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 5
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 6
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => 6
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))) => 6
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => 6
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))))) => 6
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (_))))))))))) => 6

theorem cover_track_sum :
    ∑ i : CoverTrack E, trackInteriors E i =
      8 + 12*l + 5*(2*h+l) + 5*r + 12*h + 6*incidenceCount E := by
  classical
  simp [CoverTrack,Fintype.sum_sum_type,trackInteriors,Fintype.card_subtype,incidenceCount,
    Finset.sum_const,nsmul_eq_mul]
  omega

theorem exact_native_size (N : ℕ)
    (e : SeparatedMarks.Token (sourceGraph (coverAttachments E) enc) ≃ Fin N) :
    N = coverLiteralSize l h r E := by
  classical
  let G := sourceGraph (coverAttachments E) enc
  let q : CoverTrack E ≃ BaseEdge G := Equiv.ofBijective (coverTrackEdge E enc)
    ⟨coverTrack_injective E enc,coverTrack_surjective E enc⟩
  let _ : Fintype (BaseEdge G) := Fintype.ofEquiv (CoverTrack E) q
  have hn := Fintype.card_congr enc
  simp [Fintype.card_sum] at hn
  have hc := Fintype.card_congr e
  simp only [SeparatedMarks.Token,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at hc
  have hs : (∑ i : BaseEdge G, (trackLength i.val.1 i.val.2 - 1)) =
      ∑ i : CoverTrack E, trackInteriors E i := by
    rw [← q.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    exact track_interior E enc i
  rw [hs,cover_track_sum] at hc
  simp only [Fintype.card_bool] at hc
  unfold coverLiteralSize
  omega

theorem native_chain_cover_transport : NativeChainCoverTransport :=
  native_of_exact_size exact_native_size

#print axioms native_chain_cover_transport

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
