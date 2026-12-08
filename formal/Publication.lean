import Publication.OrbitRegression
import Publication.LatinSpec
import Publication.RingSpec
import Publication.LatinSpec
import Publication.LatinProof
import Publication.RingSpec
import Publication.RingProof
import Publication.ReplaySpec
import Publication.ReplayProof
import Publication.CalibrationSpec
import Publication.CalibrationProof
import Publication.ChronologicalReplaySpec
import Publication.ChronologicalReplayProof
import Publication.RecoveryEntropy.Spec
import Publication.RecoveryEntropy.Proof
import Publication.FoldedCubeStorage.Spec
import Publication.FoldedCubeStorage.Proof

#publication_check latinCapacity : LatinSpec.statement
#publication_check twoRingRepair : RingSpec.statement
#publication_check ReplaySpec.result : ReplaySpec.statement
#publication_check CalibrationSpec.result : CalibrationSpec.statement
#publication_check ChronologicalReplay.Depth.result : ChronologicalReplay.Depth.statement
#publication_check RecoveryEntropy.result : RecoveryEntropy.statement
#publication_check FoldedCubeStorage.result : FoldedCubeStorage.statement
