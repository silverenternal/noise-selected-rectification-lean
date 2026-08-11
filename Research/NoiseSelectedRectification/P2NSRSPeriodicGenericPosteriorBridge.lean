import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility
import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration

/-!
# The generic NSR-S posterior instantiated on the periodic positive witness

The periodic posterior was previously calibrated through an explicit
coordinate transport, while the generic `residualPosteriorMeasure` interface
was intentionally left uninstantiated on its rank-one sheet.  The new
clean-stratum proof supplies the missing F-side premise.  This file proves
agreement of all continuous posterior observables at positive noise and
transfers the already genuine bounded-Lipschitz limit to the generic
interface.  It does not claim a generic nonlinear coarea theorem.
-/

namespace VPSP.P2NSRSPeriodicGenericPosteriorBridge

open Filter MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- The exact normalized Gaussian prior used by the periodic NSR-S witness. -/
abbrev periodicStandardGaussianPrior : Measure Plane :=
  gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)

/-- The generic posterior is a genuine probability law on the positive-noise
research domain for the periodic witness.  This records the measure-level
fact separately from observable agreement below. -/
theorem residualPosteriorMeasure_periodic_isProbability
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IsProbabilityMeasure (residualPosteriorMeasure periodicNSRSSkeleton
      periodicStandardGaussianPrior epsilon) := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  exact residualPosteriorMeasure_isProbability periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility periodicStandardGaussianPrior hepsilon

/-- At every positive noise level, a continuous observable has the same
expectation under the generic clean-stratum posterior and the explicitly
transported periodic posterior.  The proof cancels only the already proved
common Gaussian normalizer; no asymptotic identity is inserted here. -/
theorem integral_test_residualPosteriorMeasure_periodic_eq_concrete
    (test : Plane → ℝ) (hcontinuous : Continuous test)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x, test x ∂residualPosteriorMeasure periodicNSRSSkeleton
      periodicStandardGaussianPrior epsilon) =
      ∫ x, test x ∂periodicNSRSPosteriorMeasure epsilon := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  rw [integral_test_residualPosteriorMeasure_eq_normalized_numerator
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicStandardGaussianPrior hepsilon]
  rw [integral_test_periodicNSRSPosteriorMeasure_eq_normalizedObservable
    test hcontinuous epsilon]
  congr 1

/-- The true generic NSR-S posterior now has the periodic witness's ambient
bounded-Lipschitz selection law.  This is a concrete generic-interface
calibration, not a promotion of the still-open arbitrary-NSR-S coarea route. -/
theorem residualPosteriorMeasure_periodic_boundedLipschitzConverges :
    BoundedLipschitzConverges
      (fun epsilon => residualPosteriorMeasure periodicNSRSSkeleton
        periodicStandardGaussianPrior epsilon)
      periodicNSRSAmbientLimitMeasure := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  intro test htest
  have hconcrete := periodicNSRSPosteriorMeasure_boundedLipschitzConverges_ambientLimit
    test htest
  apply hconcrete.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact (integral_test_residualPosteriorMeasure_periodic_eq_concrete
    test htest.2.continuous hepsilon).symm

end

end VPSP.P2NSRSPeriodicGenericPosteriorBridge

#print axioms VPSP.P2NSRSPeriodicGenericPosteriorBridge.integral_test_residualPosteriorMeasure_periodic_eq_concrete
#print axioms VPSP.P2NSRSPeriodicGenericPosteriorBridge.residualPosteriorMeasure_periodic_isProbability
#print axioms VPSP.P2NSRSPeriodicGenericPosteriorBridge.residualPosteriorMeasure_periodic_boundedLipschitzConverges
