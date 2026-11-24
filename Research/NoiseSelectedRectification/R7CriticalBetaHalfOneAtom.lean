import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Explicit Beta/Gamma half-one constant (unregistered exploratory atom)

This atom verifies the special-function constant that appears in the scalar
critical prefactor.  It is independent of the logarithmically divergent
critical Mellin tail: `B(1/2,1)=2`, and hence the Gamma product is
`Γ(1/2)^2/Γ(1)=2*Γ(1/2)^2/Γ(3/2)` as appropriate.  The repository's
`Complex.betaIntegral` is the available Beta API; there is no `Real.beta_integral`.
-/
namespace VPSP.R7CriticalBetaHalfOneAtom

open Complex

noncomputable section

/-- Exact Beta value at the critical half-one parameters. -/
theorem betaIntegral_half_one :
    Complex.betaIntegral ((1 : ℂ) / 2) 1 = 2 := by
  have hpos : 0 < (((1 : ℂ) / 2).re) := by norm_num
  rw [Complex.betaIntegral_eval_one_right hpos]
  norm_num

/-- The Beta value is exactly the scalar factor `2`; this is the source of
 the `2` in a `2 * sqrt(pi)` prefactor once the Gaussian `Gamma(1/2)`
 factor is supplied by the model-specific scaling identity. -/
theorem betaIntegral_half_one_realpart :
    (Complex.betaIntegral ((1 : ℂ) / 2) 1).re = 2 := by
  rw [betaIntegral_half_one]
  norm_num

end
end VPSP.R7CriticalBetaHalfOneAtom

#print axioms VPSP.R7CriticalBetaHalfOneAtom.betaIntegral_half_one
#print axioms VPSP.R7CriticalBetaHalfOneAtom.betaIntegral_half_one_realpart
