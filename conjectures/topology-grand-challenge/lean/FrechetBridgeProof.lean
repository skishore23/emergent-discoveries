import FrechetBridgeSpec
import FirstStrategyProof

namespace TopologyChallenge.BernerJuhasz

open Set Filter
open scoped Topology

theorem denseConvergentSetsOfFrechet (X : Type) [TopologicalSpace X] [T1Space X]
    [FrechetUrysohnSpace X] (crowded : Crowded X) : DenseConvergentSets X := by
  intro move x
  have complementDense : Dense ({x} : Set X)ᶜ :=
    dense_compl_singleton_iff_not_open.mpr (crowded x)
  have intersectionDense : Dense (move.val ∩ ({x} : Set X)ᶜ) :=
    move.prop.inter_of_isOpen_right complementDense isClosed_singleton.isOpen_compl
  obtain ⟨seq, hSeq, hLimit⟩ :=
    mem_closure_iff_seq_limit.mp (intersectionDense x)
  refine ⟨range seq, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (hSeq n).1
  · intro finite
    have atLimit : x ∈ range seq :=
      finite.isClosed.mem_of_tendsto hLimit (Eventually.of_forall (fun n => mem_range_self n))
    obtain ⟨n, hn⟩ := atLimit
    have hAway := (hSeq n).2
    exact hAway (mem_singleton_iff.mpr hn)
  · intro U hOpen hMem
    obtain ⟨bound, hBound⟩ :=
      eventually_atTop.mp (hLimit.eventually (hOpen.eventually_mem hMem))
    apply ((finite_lt_nat bound).image seq).subset
    rintro _ ⟨⟨n, rfl⟩, hNot⟩
    exact ⟨n, Nat.lt_of_not_ge (fun h => hNot (hBound n h)), rfl⟩

theorem frechetGame : frechetGameStatement := by
  intro X _ _ _ _ _ crowded hAlpha hPi
  exact conditionalGame X (denseConvergentSetsOfFrechet X crowded) hAlpha hPi

#print axioms frechetGame

end TopologyChallenge.BernerJuhasz
