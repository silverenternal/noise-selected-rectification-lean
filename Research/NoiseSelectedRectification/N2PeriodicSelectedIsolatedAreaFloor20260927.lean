import Research.NoiseSelectedRectification.N2SelectedReverseAreaFromJacobianFloor20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedRankSelectedAlgebra

/-! The entire zero-section area-density floor is exact for a literal
isolated-labelled selected periodic owner: its F-derived tangent kernel is
zero, so the zero-dimensional norm determinant is one. This uses the
original selected allocation index and does not replace its owner cell. -/

namespace VPSP.N2PeriodicSelectedIsolatedAreaFloor20260927
set_option maxHeartbeats 2000000

open Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
open VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra
open VPSP.N2SelectedReverseAreaFromJacobianFloor20260927

noncomputable section

/-- The area-density floor is exactly one throughout the zero section of
every original selected owner whose literal label is an isolated root. -/
theorem originalSelected_isolatedLabel_zeroSectionAreaDensity_eq_one
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k)
    (t : (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward
      (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane))
      (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane)).toLinearMap.ker) :
    selectedZeroSectionAreaDensity periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n t = 1 := by
  let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hx : x = pairToPlane (periodicIsolatedPoint k) :=
    originalSelected_isolatedLabel_has_rootCentre hnonescape hne n k hlabel
  have hker : (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker = ⊥ := by
    change (fderiv ℝ (derivativeRangeResidual periodicPlaneForward x) x).toLinearMap.ker = ⊥
    rw [hx]
    exact periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot k
  letI : Subsingleton (fderiv ℝ
      (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker :=
    Submodule.subsingleton_iff_eq_bot.mpr hker
  unfold selectedZeroSectionAreaDensity
  exact LinearMap.normDet_of_subsingleton _

/-- For the whole original isolated-labelled owner, the reverse Gaussian
certificate exists without a separate area-Jacobian hypothesis. The constant
may depend on that owner base through its canonical physical source ball. -/
theorem originalSelected_isolatedLabel_exists_reverseGaussian
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k) :
    let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    let p0 := euclideanRankSelectedProductCoordinate periodicNSRSSkeleton.forward
      (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x x
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ selectedZeroNormalSection periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        Real.exp (-‖t‖ ^ 2 / 4) ≤ K *
          (selectedZeroSectionAreaDensity periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n t *
            periodicNSRSSkeleton.gaussianWeight
              (selectedCellEuclideanInverse periodicNSRSSkeleton
                periodicNSRSSkeleton_hasCleanStratumCompatibility
                periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
                (WithLp.toLp 2 (p0.fst, t)))) := by
  apply exists_selectedZeroSection_reverseGaussian_of_areaFloor
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    (delta := 1) (by norm_num)
  intro t ht
  rw [originalSelected_isolatedLabel_zeroSectionAreaDensity_eq_one
    hnonescape hne n k hlabel t]

end
end VPSP.N2PeriodicSelectedIsolatedAreaFloor20260927

#print axioms VPSP.N2PeriodicSelectedIsolatedAreaFloor20260927.originalSelected_isolatedLabel_zeroSectionAreaDensity_eq_one
#print axioms VPSP.N2PeriodicSelectedIsolatedAreaFloor20260927.originalSelected_isolatedLabel_exists_reverseGaussian
