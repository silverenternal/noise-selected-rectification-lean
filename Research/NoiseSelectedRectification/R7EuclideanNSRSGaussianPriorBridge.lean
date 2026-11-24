import Research.NoiseSelectedRectification.R7AffineFixedMatrixStandardGaussianProductTilt
import Research.NoiseSelectedRectification.P2NSRSGaussianDensityPrior

namespace VPSP.R7EuclideanNSRSGaussianPriorBridge

open MeasureTheory Matrix
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.R7AffineFixedMatrixStandardGaussianProductTilt

noncomputable section

/-- The finite-coordinate product kernel used in the R7 fixed-matrix model is
exactly the ambient NSR-S Gaussian weight.  This identifies the two concrete
finite-dimensional priors before any nonlinear phase or small-noise passage. -/
theorem standardGaussianProductTilt_eq_gaussianWeight
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    standardGaussianProductTilt x = data.gaussianWeight x := by
  unfold standardGaussianProductTilt NSRSFibreSkeleton.gaussianWeight
  rw [← Real.exp_sum Finset.univ]
  congr 1
  rw [← Finset.sum_div]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  simp [EuclideanSpace.equiv]


/-- The normalized coordinate product density is the NSR-S ambient Gaussian
weight multiplied by its explicit finite-coordinate constant. -/
theorem standardGaussianCoordinatePriorDensity_eq_bound_mul_gaussianWeight
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    standardGaussianCoordinatePriorDensity x =
      standardGaussianCoordinatePriorBound d * data.gaussianWeight x := by
  unfold standardGaussianCoordinatePriorDensity standardGaussianCoordinatePriorBound
  rw [Finset.prod_mul_distrib]
  change (∏ _ : Fin d, (Real.sqrt (2 * Real.pi))⁻¹) *
    standardGaussianProductTilt x = _
  rw [standardGaussianProductTilt_eq_gaussianWeight data x]

/-- Thus the R7 literal coordinate-product density is precisely an NSR-S
Gaussian density prior with the displayed coordinate normalizing constant. -/
theorem standardGaussianCoordinatePriorDensity_eq_nsrsDensity
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    standardGaussianCoordinatePriorDensity x =
      standardGaussianCoordinatePriorBound d * data.gaussianWeight x :=
  standardGaussianCoordinatePriorDensity_eq_bound_mul_gaussianWeight data x

end
end VPSP.R7EuclideanNSRSGaussianPriorBridge
