import Research.NoiseSelectedRectification.N3ProfileTangentialSignedTVObstruction20260927

/-! The atomic gain and sheet loss in the genuine first tangential correction
have exactly equal total mass. -/

namespace VPSP.N3ProfileTangentialCorrectionMassZero20260927

open MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileTangentialSignedTVObstruction20260927

noncomputable section

instance signedFirstTangentialCorrection_variation_finite
    (profile : PeriodicSimpleRootProfile) :
    IsFiniteMeasure (signedFirstTangentialCorrection profile).variation := by
  unfold signedFirstTangentialCorrection
  have hroot : IsFiniteMeasure
      ((rootAtomicTangentialMeasure profile).toSignedMeasure).variation := by
    rw [Measure.variation_toSignedMeasure]
    infer_instance
  have hsheet : IsFiniteMeasure
      ((sheetTangentialMeasure profile).toSignedMeasure).variation := by
    rw [Measure.variation_toSignedMeasure]
    infer_instance
  letI := hroot
  letI := hsheet
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le

/-- The signed first-order tangential correction annihilates the constant
observable, as a normalized posterior perturbation must. -/
theorem signedFirstTangentialCorrection_integral_one_zero
    (profile : PeriodicSimpleRootProfile) :
    (∫ᵛ _ : ℝ, (1 : ℝ) ∂<•signedFirstTangentialCorrection profile) = 0 := by
  have h := signedFirstTangentialCorrection_integral_unit profile
    (fun _ : ℝ => (1 : ℝ)) continuous_const (by intro _; simp)
  simpa only [mul_one, integral_one, profileSheetProbabilityDensity_integral_one,
    mul_one, sub_self] using h

/-- The finite signed correction itself has total mass zero. -/
theorem signedFirstTangentialCorrection_univ_zero
    (profile : PeriodicSimpleRootProfile) :
    signedFirstTangentialCorrection profile Set.univ = 0 := by
  have h := signedFirstTangentialCorrection_integral_one_zero profile
  rw [VectorMeasure.integral_const] at h
  simpa using h

end
end VPSP.N3ProfileTangentialCorrectionMassZero20260927

#print axioms VPSP.N3ProfileTangentialCorrectionMassZero20260927.signedFirstTangentialCorrection_integral_one_zero
#print axioms VPSP.N3ProfileTangentialCorrectionMassZero20260927.signedFirstTangentialCorrection_univ_zero
