module

public import Publication.Calibration.FinPolicy
public import Publication.Calibration.UpperThreshold

@[expose] public section

namespace CalibrationSpec

open Release

theorem result : statement := by
  constructor
  · intro n k d p bound
    obtain ⟨R, S, different, same⟩ := adaptive_released_lower n k d p bound
    exact ⟨R, S, different, plantResponse R, plantResponse S,
      releaseResponse_measured R.val R.property.2.1,
      releaseResponse_measured S.val S.property.2.1, same⟩
  · intro n d R S f independent r s hr hs same
    have count : Fintype.card (Fin n) ≤ Fintype.card (Fin (n-1)) + 1 := by simp; omega
    apply Subtype.ext
    refine unique_from_independent_forces R.val S.val R.property.2.1 S.property.2.1
      R.property.1 S.property.1 (R.property.2.2.trans S.property.2.2.symm) f independent count ?_
    intro j
    calc
      releaseResponse R.val R.property.2.1 (f j) = r (f j) :=
        releaseResponse_unique R.val R.property.2.1 (f j) (r (f j)) (hr (f j))
      _ = s (f j) := same j
      _ = releaseResponse S.val S.property.2.1 (f j) :=
        (releaseResponse_unique S.val S.property.2.1 (f j) (s (f j)) (hs (f j))).symm

end CalibrationSpec
