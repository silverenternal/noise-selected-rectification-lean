import Research.NoiseSelectedRectification.N3PeriodicOriginalSelectedRootLabelL1_20260927

/-! Discrete label completion for the original canonical selected isolated
posterior. A cemetery label records the exact off-tube remainder of the
literal selected event. The convergence statements are on the discrete label
space only; no ambient physical total-variation claim is made. -/
namespace VPSP.N3PeriodicOriginalSelectedCemeteryObservable20260927

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927
open VPSP.N3PeriodicOriginalSelectedIsolatedOffTubeRemainder20260927
open VPSP.N3PeriodicOriginalSelectedRootLabelL1_20260927

noncomputable section

def originalSelectedIsolatedOffTubeScaled
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (epsilon ^ 2)⁻¹ * originalSelectedIsolatedOffTubeLikelihood hnonescape hne epsilon

theorem originalSelectedIsolatedOffTubeScaled_tendsto_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (originalSelectedIsolatedOffTubeScaled hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  change Tendsto (fun epsilon : ℝ =>
      (epsilon ^ 2)⁻¹ * originalSelectedIsolatedOffTubeLikelihood
        hnonescape hne epsilon) (𝓝[>] (0 : ℝ)) (𝓝 0)
  exact originalSelectedIsolatedOffTubeLikelihood_secondOrder_zero hnonescape hne

theorem originalSelectedIsolatedOffTubeScaled_nonneg
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    0 ≤ originalSelectedIsolatedOffTubeScaled hnonescape hne epsilon := by
  unfold originalSelectedIsolatedOffTubeScaled
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg epsilon))
    (integral_nonneg fun z =>
      (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).1)

theorem originalSelectedIsolatedCemeteryMass_tendsto_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      originalSelectedIsolatedOffTubeScaled hnonescape hne epsilon /
        originalSelectedIsolatedScaledTotal hnonescape hne epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hoff := originalSelectedIsolatedOffTubeScaled_tendsto_zero hnonescape hne
  have hscaled : Tendsto
      (originalSelectedIsolatedScaledTotal hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 isolatedSecondOrderTotalCoefficient) := by
    convert originalSelectedIsolatedLabelUnion_secondOrder_tendsto
      hnonescape hne using 1
    funext epsilon
    rfl
  have hratio := hoff.div hscaled isolatedSecondOrderTotalCoefficient_pos.ne'
  have hfun : (fun epsilon : ℝ =>
      originalSelectedIsolatedOffTubeScaled hnonescape hne epsilon /
        originalSelectedIsolatedScaledTotal hnonescape hne epsilon) =
      originalSelectedIsolatedOffTubeScaled hnonescape hne /
        originalSelectedIsolatedScaledTotal hnonescape hne := by
    funext epsilon
    rfl
  change Tendsto
    (originalSelectedIsolatedOffTubeScaled hnonescape hne /
      originalSelectedIsolatedScaledTotal hnonescape hne)
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  simpa using hratio

#print axioms originalSelectedIsolatedCemeteryMass_tendsto_zero

end
end VPSP.N3PeriodicOriginalSelectedCemeteryObservable20260927
