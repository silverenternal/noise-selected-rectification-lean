import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923
import Research.NoiseSelectedRectification.P2NSRSGaussianDensityPrior

/-!
# Standard Gaussian prior for the affine-sheet calibration

This focused atom instantiates the existing finite-dimensional standard
Gaussian-density construction for the literal Euclidean affine-sheet NSR-S
skeleton.  It proves only the actual prior identity and its probability
normalization.  It supplies neither a canonical cell allocation nor any
normal-envelope, slice-charge, tail, or posterior-limit premise.
-/

namespace VPSP.G2_2AffineSheetGaussianPrior20260923

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

/-- The literal ambient `N(0,I₂)` prior for the Euclidean affine-sheet
calibration, expressed using the NSR-S Gaussian-weight convention. -/
abbrev affineSheetStandardGaussianPrior : Measure (NSRSAmbient 2) :=
  gaussianDensityPrior affineSheetNSRSSkeleton
    (standardGaussianNormalizingConstant 2)

/-- The standard Gaussian density is an exact
`GaussianPriorCompatibility` witness for the actual affine-sheet skeleton. -/
def affineSheet_standardGaussianPriorCompatibility :
    GaussianPriorCompatibility affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior :=
  standardGaussianDensityPriorCompatibility affineSheetNSRSSkeleton

/-- The displayed affine-sheet Gaussian prior has total mass one. -/
theorem affineSheet_standardGaussianPrior_isProbability :
    IsProbabilityMeasure affineSheetStandardGaussianPrior :=
  standardGaussianDensityPrior_isProbability affineSheetNSRSSkeleton

/-- Its measure is literally the Gaussian-weighted ambient Lebesgue density;
this restates the compatibility field for downstream caller audits. -/
theorem affineSheet_standardGaussianPrior_eq_density :
    affineSheetStandardGaussianPrior = volume.withDensity (fun x => ENNReal.ofReal
      (standardGaussianNormalizingConstant 2 * affineSheetNSRSSkeleton.gaussianWeight x)) :=
  affineSheet_standardGaussianPriorCompatibility.prior_eq_gaussianDensity

/-- At every positive noise level, the literal affine-sheet residual posterior
is a probability measure.  This uses the actual sheet clean certificate and
standard Gaussian prior, while making no limiting assertion. -/
theorem affineSheet_residualPosterior_isProbability {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    IsProbabilityMeasure (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  exact GaussianPriorCompatibility.residualPosteriorMeasure_isProbability
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetStandardGaussianPrior hepsilon

end
end VPSP.G2_2AffineSheetGaussianPrior20260923

#print axioms VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheet_standardGaussianPriorCompatibility
#print axioms VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheet_standardGaussianPrior_isProbability
#print axioms VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheet_standardGaussianPrior_eq_density
#print axioms VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheet_residualPosterior_isProbability
