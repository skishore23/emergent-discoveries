module

public import Publication.Replay.Attainment
public import Publication.Replay.Lower
public import Publication.Replay.Parameters
public import Publication.Replay.Calibration

@[expose] public section

namespace ReplaySpec

/-- Sharp total variation for the original normalized joint law, including uniform marginals. -/
theorem result : statement := by
  intro n m hm hmn
  obtain ⟨hr, hf, hf1, budget⟩ := ReplayParameters.valid n m hm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro l
    exact ExactTV.law_tv_lower (hm.trans_le hmn) hm hr.le (fractionalRoot n m) hf hf1 budget l
  · exact Attainment.law_tv_attains hm hmn hr hf hf1 budget
  · intro l calibrated
    exact CalibratedReplay.lower (hm.trans_le hmn) l calibrated
  · exact CalibratedReplay.attain (hm.trans_le hmn) hm hmn

#print axioms result

end ReplaySpec
