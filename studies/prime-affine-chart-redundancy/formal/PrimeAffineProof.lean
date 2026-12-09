import PrimeAffineReduction
import PrimeAffineMatrix

namespace PrimeAffine

/-- The affine width bound for the original native and circle semantics. -/
theorem affine_width_bound : statement :=
  statement_of_matrixStatement matrix_bound

end PrimeAffine

#print axioms PrimeAffine.matrix_bound
#print axioms PrimeAffine.affine_width_bound
