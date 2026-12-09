import PrimeAffineSpec

section
variable (p n : ℕ) [Fact (Nat.Prime p)] (V : Submodule (ZMod p) (PrimeAffine.Word p n))
#synth Field (ZMod p)
#synth Finite (PrimeAffine.Word p n)
#synth Module.Finite (ZMod p) V
end
#print PrimeAffine.statement
#print PrimeAffine.matrixStatement
