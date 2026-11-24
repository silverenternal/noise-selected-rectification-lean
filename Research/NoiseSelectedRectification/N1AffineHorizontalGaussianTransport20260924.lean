import Research.NoiseSelectedRectification.N1AffineCramerNormalGram20260924
import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Affine horizontal Gaussian transport

The affine zero fibre has a literal isometric horizontal parametrization. This
atom identifies its intrinsic `H¹` measure with Lebesgue pushforward and proves
integrability of the actual skeleton Gaussian weight after that parametrization.
It does not bound the closed-grid `G_q` integrand, establish a global budget,
or invoke coarea/tail/posterior conclusions.
-/

namespace VPSP.N1AffineHorizontalGaussianTransport20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSPositiveWitnessOwnership VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Literal horizontal parametrization of the actual affine zero fibre. -/
def affineSheetHorizontalParam (s : ℝ) : Plane :=
  s • EuclideanSpace.basisFun (Fin 2) ℝ 0

private theorem affinePlane_basis_zero_eq_pairToPlane :
    (EuclideanSpace.basisFun (Fin 2) ℝ 0 : Plane) = pairToPlane ((1 : ℝ), (0 : ℝ)) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [pairToPlane]

private theorem pairToPlane_smul (a : ℝ) (w : ℝ × ℝ) :
    pairToPlane (a • w) = a • pairToPlane w := by
  rw [← pairToPlaneLinear_apply, map_smul, pairToPlaneLinear_apply]

theorem affineSheetHorizontalParam_eq_pairToPlane (s : ℝ) :
    affineSheetHorizontalParam s = pairToPlane (s, 0) := by
  rw [affineSheetHorizontalParam, affinePlane_basis_zero_eq_pairToPlane,
    ← pairToPlane_smul]
  simp [smul_eq_mul]

theorem affineSheetHorizontalParam_isometry : Isometry affineSheetHorizontalParam := by
  intro s t
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  congr 1
  change ‖s • EuclideanSpace.basisFun (Fin 2) ℝ 0 -
      t • EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = ‖s - t‖
  rw [← sub_smul, norm_smul]
  simp

theorem range_affineSheetHorizontalParam_eq_zeroFibre :
    Set.range affineSheetHorizontalParam = affineSheetNSRSSkeleton.zeroFibre := by
  rw [affineSheetNSRSSkeleton_zeroFibre]
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    rw [affineSheetHorizontalParam_eq_pairToPlane]
    change (planeToPair (pairToPlane (s, 0))).2 = 0
    rw [planeToPair_pairToPlane]
  · intro hx
    change (planeToPair x).2 = 0 at hx
    refine ⟨(planeToPair x).1, ?_⟩
    rw [affineSheetHorizontalParam_eq_pairToPlane]
    rw [show ((planeToPair x).1, 0) = planeToPair x by ext <;> simp [hx]]
    exact pairToPlane_planeToPair x

theorem map_euclideanHausdorffMeasure_affineSheetHorizontalParam :
    Measure.map affineSheetHorizontalParam (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) =
      (Measure.euclideanHausdorffMeasure 1 : Measure Plane).restrict
        affineSheetNSRSSkeleton.zeroFibre := by
  rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
  exact affineSheetHorizontalParam_isometry.map_euclideanHausdorffMeasure

theorem euclideanHausdorffMeasure_one_real_eq_volume :
    (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) = volume := by
  simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))

private theorem norm_affineSheetHorizontalParam (s : ℝ) :
    ‖affineSheetHorizontalParam s‖ = |s| := by
  rw [affineSheetHorizontalParam, norm_smul]
  simp

theorem affineSheet_gaussianWeight_horizontalParam (s : ℝ) :
    affineSheetNSRSSkeleton.gaussianWeight (affineSheetHorizontalParam s) =
      Real.exp (-(s ^ 2) / 2) := by
  unfold NSRSFibreSkeleton.gaussianWeight
  rw [norm_affineSheetHorizontalParam]
  congr 2
  rw [sq_abs]

theorem integrable_affineSheet_gaussianWeight_horizontalParam :
    Integrable (fun s : ℝ =>
      affineSheetNSRSSkeleton.gaussianWeight (affineSheetHorizontalParam s)) volume := by
  rw [show (fun s : ℝ => affineSheetNSRSSkeleton.gaussianWeight
      (affineSheetHorizontalParam s)) = fun s : ℝ => Real.exp (-(s ^ 2) / 2) by
    funext s; exact affineSheet_gaussianWeight_horizontalParam s]
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  convert h using 1
  ext s
  congr 1
  ring


/-- The actual skeleton Gaussian is integrable on the literal affine zero fibre
with its restricted intrinsic `H¹` measure.  This transports only the Gaussian
factor; the closed-grid `G_q` coefficient is deliberately absent. -/
theorem integrable_affineSheet_gaussianWeight_zeroFibre :
    Integrable affineSheetNSRSSkeleton.gaussianWeight
      ((Measure.euclideanHausdorffMeasure 1 : Measure Plane).restrict
        affineSheetNSRSSkeleton.zeroFibre) := by
  rw [← map_euclideanHausdorffMeasure_affineSheetHorizontalParam,
    euclideanHausdorffMeasure_one_real_eq_volume]
  exact (integrable_map_measure
    (measurable_gaussianWeight affineSheetNSRSSkeleton).aestronglyMeasurable
    affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable).mpr
      integrable_affineSheet_gaussianWeight_horizontalParam

end
end VPSP.N1AffineHorizontalGaussianTransport20260924

#print axioms VPSP.N1AffineHorizontalGaussianTransport20260924.map_euclideanHausdorffMeasure_affineSheetHorizontalParam
#print axioms VPSP.N1AffineHorizontalGaussianTransport20260924.integrable_affineSheet_gaussianWeight_horizontalParam
#print axioms VPSP.N1AffineHorizontalGaussianTransport20260924.integrable_affineSheet_gaussianWeight_zeroFibre
