import Research.NoiseSelectedRectification.G2_2AffineC1AlignedFirstNormalTubeCell20260924
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Global measurability of the aligned live product density

The strict local inverse is globally defined by Mathlib's `invFunOn`: it is
continuous on the open IFT target and equal to one fixed default point off
that target.  Hence it is globally Borel measurable.  The general
finite-dimensional measurability theorem for `fderiv` then makes the literal
live inverse-COV density, and its frozen-Haar pullback, globally measurable.
-/

namespace VPSP.G2_2AffineAlignedLiveProductMeasurable20260924

open Set MeasureTheory Topology
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924

noncomputable section

set_option maxHeartbeats 1000000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The actual strict Euclidean local inverse used by the affine aligned
density is globally measurable.  Off its IFT target, `invFunOn` is the fixed
default point; no arbitrary nonmeasurable extension is present. -/
theorem measurable_affineSheet_euclideanLocalInverse (x : Plane) :
    Measurable (euclideanRankSelectedProductCoordinateLocalInverse
      affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x) := by
  classical
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let coordinate := euclideanRankSelectedProductCoordinate
    affineSheetNSRSSkeleton.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward hf x
  let hstrict := hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
    affineSheetNSRSSkeleton.forward hf x
  have hstrictE : HasStrictFDerivAt coordinate e.toContinuousLinearMap x := by
    simpa [coordinate, e, coe_euclideanRankSelectedProductDerivativeEquiv] using hstrict
  let chart := hstrictE.toOpenPartialHomeomorph coordinate
  let defaultPoint : Plane := Classical.choice (inferInstance : Nonempty Plane)
  have hout : ∀ y ∉ chart.target, chart.symm y = defaultPoint := by
    intro y hy
    change Function.invFunOn coordinate
      (Classical.choose hstrictE.approximates_deriv_on_open_nhds) y = defaultPoint
    apply Function.invFunOn_neg
    intro hex
    apply hy
    exact hex
  have hpiece : Measurable
      (chart.target.piecewise chart.symm (fun _ => defaultPoint)) :=
    chart.continuousOn_symm.measurable_piecewise continuous_const.continuousOn
      chart.open_target.measurableSet
  have heq : chart.target.piecewise chart.symm (fun _ => defaultPoint) = chart.symm := by
    funext y
    by_cases hy : y ∈ chart.target
    · simp [hy]
    · simp [hy, hout y hy]
  rw [heq] at hpiece
  change Measurable (hstrictE.localInverse coordinate e x)
  rw [hstrictE.localInverse_def]
  exact hpiece

/-- The literal aligned live inverse-COV density is globally measurable.
The determinant is the derivative of the same selected inverse composed with
the same frozen derivative equivalence; no raw or global affine inverse is
substituted. -/
theorem measurable_affineAlignedLiveInverseCOVDensity
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Measurable (affineAlignedLiveInverseCOVDensity P prior epsilon) := by
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse
    affineSheetNSRSSkeleton.forward hf
    (P.R.A.allocation.anchored.center 0 : Plane)
  let e := euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward hf
    (P.R.A.allocation.anchored.center 0 : Plane)
  let phi : Plane → Plane := fun w => Xi (e w)
  have hXi : Measurable Xi := by
    exact measurable_affineSheet_euclideanLocalInverse
      (P.R.A.allocation.anchored.center 0 : Plane)
  have hphi : Measurable phi := hXi.comp e.continuous.measurable
  have hdet : Measurable (fun w : Plane => |(fderiv ℝ phi w).det|) :=
    (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ phi)).abs
  have hprior : Measurable (fun w : Plane =>
      prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (phi w)) :=
    prior.continuous_gaussianDensity.measurable.comp hphi
  have hlike : Measurable (fun w : Plane =>
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (phi w)) :=
    (continuous_residualGaussianLikelihood affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon).measurable.comp hphi
  have hreal : Measurable (fun w : Plane =>
      |(fderiv ℝ phi w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (phi w)) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (phi w))) :=
    hdet.mul (hprior.mul hlike)
  change Measurable (ENNReal.ofReal ∘ fun w : Plane =>
    (|(fderiv ℝ phi w).det| *
      ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (phi w)) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (phi w))))
  exact ENNReal.measurable_ofReal.comp hreal

/-- The exact frozen-Haar pullback consumed by aligned physical inverse-COV
is globally measurable for every aligned cell. -/
theorem measurable_frozenHaarPulled_affineAlignedLiveInverseCOVDensity
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Measurable
      (frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane))
        (affineAlignedLiveInverseCOVDensity P prior epsilon)) := by
  unfold frozenHaarPulledProductDensity
  exact measurable_const.mul
    ((measurable_affineAlignedLiveInverseCOVDensity P prior epsilon).comp
      ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).symm.continuous.measurable.comp
          (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.measurable))

end
end VPSP.G2_2AffineAlignedLiveProductMeasurable20260924

#print axioms VPSP.G2_2AffineAlignedLiveProductMeasurable20260924.measurable_affineSheet_euclideanLocalInverse
#print axioms VPSP.G2_2AffineAlignedLiveProductMeasurable20260924.measurable_affineAlignedLiveInverseCOVDensity
#print axioms VPSP.G2_2AffineAlignedLiveProductMeasurable20260924.measurable_frozenHaarPulled_affineAlignedLiveInverseCOVDensity
