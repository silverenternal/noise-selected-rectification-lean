import Research.NoiseSelectedRectification.P2NSRSPeriodicGenericPosteriorBridge
import Research.NoiseSelectedRectification.P2BoundedLipschitzWeakTopology

/-! The actual residual posterior as a probability-valued family, and the
concrete periodic witness's weak law. Nonpositive noise is extended by the
prior; the positive-noise family is the literal full posterior. -/

namespace VPSP.P2ActualResidualProbabilityLaw

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2BoundedLipschitzWeakTopology

noncomputable section

/-- The actual posterior for positive noise, extended by the prior elsewhere. -/
def residualProbabilityMeasure
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : ProbabilityMeasure (NSRSAmbient d)) (epsilon : ℝ) :
    ProbabilityMeasure (NSRSAmbient d) :=
  if h : 0 < epsilon then
    ⟨residualPosteriorMeasure data prior epsilon,
      residualPosteriorMeasure_isProbability data hclean prior h⟩
  else prior

theorem coe_residualProbabilityMeasure_of_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : ProbabilityMeasure (NSRSAmbient d))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (residualProbabilityMeasure data hclean prior epsilon : Measure (NSRSAmbient d)) =
      residualPosteriorMeasure data prior epsilon := by
  simp [residualProbabilityMeasure, hepsilon]

def periodicResidualProbabilityLaw : ℝ → ProbabilityMeasure Plane :=
  residualProbabilityMeasure periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    ⟨periodicStandardGaussianPrior,
      standardGaussianDensityPrior_isProbability periodicNSRSSkeleton⟩

def periodicResidualLimitLaw : ProbabilityMeasure Plane :=
  ⟨periodicNSRSAmbientLimitMeasure, periodicNSRSAmbientLimitMeasure_isProbability⟩

/-- The actual periodic residual posterior converges in the weak probability
topology. Its normalization and BL convergence are proved upstream, not
additional premises of this theorem. -/
theorem periodicResidualProbabilityLaw_tendsto :
    Tendsto periodicResidualProbabilityLaw (𝓝[>] (0 : ℝ))
      (𝓝 periodicResidualLimitLaw) := by
  apply probabilityMeasure_tendsto_of_boundedLipschitzConverges
  intro test htest
  have h := residualPosteriorMeasure_periodic_boundedLipschitzConverges test htest
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  simp only [periodicResidualProbabilityLaw,
    coe_residualProbabilityMeasure_of_pos _ _ _ hepsilon]
  rfl

end
end VPSP.P2ActualResidualProbabilityLaw

#print axioms VPSP.P2ActualResidualProbabilityLaw.coe_residualProbabilityMeasure_of_pos
#print axioms VPSP.P2ActualResidualProbabilityLaw.periodicResidualProbabilityLaw_tendsto
