import Research.NoiseSelectedRectification.N2CertifiedAllocationImageOwnedAssembly20260925
import Research.NoiseSelectedRectification.N3AffineActualFullEvidenceLimit20260926
import Research.NoiseSelectedRectification.N1AffineHorizontalGaussianTransport20260924

/-! Physical Gaussian likelihood coefficients on the exact certified affine
allocation. These coefficients use the normalized tangent Gaussian and are
distinct from the intrinsic closed-grid `G_q` budget charges. -/

namespace VPSP.N2AffineCertifiedPhysicalCoefficient20260927

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N2CertifiedAllocationImageOwnedAssembly20260925

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The physical coefficient measure is the literal normalized tangent
Gaussian transported through the isometric horizontal zero-fibre chart. -/
def affinePhysicalCoefficientMeasure : Measure Plane :=
  Measure.map affineSheetHorizontalParam (gaussianReal 0 1)

/-- The coefficient of the exact ambient cell in the same certified
allocation; the zero-fibre restriction makes its geometry explicit. -/
def affineCertifiedPhysicalCoefficient
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) (i : ℕ) : ℝ≥0∞ :=
  affinePhysicalCoefficientMeasure
    (A.anchored.ambientCell i ∩ affineSheetNSRSSkeleton.zeroFibre)

/-- The standard normal likelihood integral cancels the normal marginal
prior density at zero. The horizontal chart has Hausdorff Jacobian one. -/
theorem affine_normalGaussian_coefficient_eq_one :
    gaussianPDFReal 0 1 0 *
      (∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) = 1 := by
  have hpdf (u : ℝ) : gaussianPDFReal 0 1 u =
      gaussianPDFReal 0 1 0 * Real.exp (-(u ^ 2) / 2) := by
    unfold gaussianPDFReal
    norm_num
  calc
    gaussianPDFReal 0 1 0 *
        (∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) =
      ∫ u : ℝ, gaussianPDFReal 0 1 u := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with u
        exact (hpdf u).symm
    _ = 1 := integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) (by norm_num)

/-- Exact cell coefficient as an integral of the correctly normalized
tangent density on the preimage of the *same* ambient cell. -/
theorem affineCertifiedPhysicalCoefficient_eq_gaussian_integral
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) (i : ℕ) :
    affineCertifiedPhysicalCoefficient A i = ENNReal.ofReal
      (∫ t in affineSheetHorizontalParam ⁻¹' (A.anchored.ambientCell i ∩
          affineSheetNSRSSkeleton.zeroFibre), gaussianPDFReal 0 1 t) := by
  have hzero : MeasurableSet affineSheetNSRSSkeleton.zeroFibre := by
    rw [affineSheetNSRSSkeleton_zeroFibre]
    exact measurable_affineSheetPlaneStratum ()
  have hcell := (A.anchored.ambient_measurable i).inter hzero
  unfold affineCertifiedPhysicalCoefficient affinePhysicalCoefficientMeasure
  rw [Measure.map_apply affineSheetHorizontalParam_isometry.continuous.measurable hcell]
  exact gaussianReal_apply_eq_integral 0 (by norm_num) _

/-- The transported Gaussian is supported on the literal affine zero fibre. -/
theorem affinePhysicalCoefficientMeasure_zeroFibre_eq_one :
    affinePhysicalCoefficientMeasure affineSheetNSRSSkeleton.zeroFibre = 1 := by
  have hzero : MeasurableSet affineSheetNSRSSkeleton.zeroFibre := by
    rw [affineSheetNSRSSkeleton_zeroFibre]
    exact measurable_affineSheetPlaneStratum ()
  unfold affinePhysicalCoefficientMeasure
  rw [Measure.map_apply affineSheetHorizontalParam_isometry.continuous.measurable hzero]
  have hpre : affineSheetHorizontalParam ⁻¹' affineSheetNSRSSkeleton.zeroFibre =
      (Set.univ : Set ℝ) := by
    rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
    ext t
    simp
  rw [hpre]
  simp

/-- The normalized physical coefficients conserve total likelihood
coefficient one across the exact certified allocation. -/
theorem tsum_affineCertifiedPhysicalCoefficient_eq_one
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) :
    (∑' i, affineCertifiedPhysicalCoefficient A i) = 1 := by
  calc
    (∑' i, affineCertifiedPhysicalCoefficient A i) =
        ∑' i, affinePhysicalCoefficientMeasure (certifiedSliceImage A i) := by
      apply tsum_congr
      intro i
      rw [affineCertifiedPhysicalCoefficient, certifiedSliceImage,
        A.anchored.slice_image_eq i]
    _ = affinePhysicalCoefficientMeasure affineSheetNSRSSkeleton.zeroFibre := by
      rw [measure_zeroFibre_eq_tsum_certifiedSliceImage A
        affinePhysicalCoefficientMeasure]
    _ = 1 := affinePhysicalCoefficientMeasure_zeroFibre_eq_one

/-- Real-valued form of the physical coefficient conservation, matching the
`HasSum` input of finite-head mass conservation. -/
theorem hasSum_affineCertifiedPhysicalCoefficient_toReal_one
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) :
    HasSum (fun i => (affineCertifiedPhysicalCoefficient A i).toReal) 1 := by
  have hfinite : (∑' i, affineCertifiedPhysicalCoefficient A i) ≠ ∞ := by
    rw [tsum_affineCertifiedPhysicalCoefficient_eq_one]
    exact ENNReal.one_ne_top
  have hsingle : ∀ i, affineCertifiedPhysicalCoefficient A i ≠ ∞ := by
    intro i
    exact ne_top_of_le_ne_top hfinite (ENNReal.le_tsum i)
  have hsummable : Summable (fun i =>
      (affineCertifiedPhysicalCoefficient A i).toReal) :=
    ENNReal.summable_toReal hfinite
  have hsum : (∑' i, (affineCertifiedPhysicalCoefficient A i).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq hsingle,
      tsum_affineCertifiedPhysicalCoefficient_eq_one]
    rfl
  rw [← hsum]
  exact hsummable.hasSum

end
end VPSP.N2AffineCertifiedPhysicalCoefficient20260927

#print axioms VPSP.N2AffineCertifiedPhysicalCoefficient20260927.affine_normalGaussian_coefficient_eq_one
#print axioms VPSP.N2AffineCertifiedPhysicalCoefficient20260927.affineCertifiedPhysicalCoefficient_eq_gaussian_integral
#print axioms VPSP.N2AffineCertifiedPhysicalCoefficient20260927.tsum_affineCertifiedPhysicalCoefficient_eq_one
#print axioms VPSP.N2AffineCertifiedPhysicalCoefficient20260927.hasSum_affineCertifiedPhysicalCoefficient_toReal_one
