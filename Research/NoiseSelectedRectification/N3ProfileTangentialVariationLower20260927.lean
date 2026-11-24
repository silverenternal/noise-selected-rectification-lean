import Research.NoiseSelectedRectification.N3ProfileTangentialSignedTVObstruction20260927

/-! The physical first-variation error has a uniform lower bound in the
Mathlib variation measure.  Here `variation Set.univ` is the *full* total
variation mass, with no factor of one half. -/

namespace VPSP.N3ProfileTangentialVariationLower20260927

open MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N3ProfileTangentialPhysicalAtomlessness20260927
open VPSP.N3ProfileTangentialSignedTVObstruction20260927

noncomputable section

theorem scaledTangentialFirstVariationError_variation_rootSet_lower
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    ENNReal.ofReal ((∑' i : RootLabel profile,
        isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile) ≤
      (scaledTangentialFirstVariationError profile ε).variation
        profile.repeatedRoots := by
  have hpos : 0 ≤ (∑' i : RootLabel profile,
      isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile :=
    (div_pos (isolatedTotalCoefficient_pos profile)
      (profileSheetFirstCoefficient_pos profile)).le
  calc
    _ = ‖scaledTangentialFirstVariationError profile ε profile.repeatedRoots‖ₑ := by
      rw [scaledTangentialFirstVariationError_rootSet, enorm_neg,
        Real.enorm_eq_ofReal hpos]
    _ ≤ _ := VectorMeasure.enorm_measure_le_variation _ _

theorem scaledTangentialFirstVariationError_variation_univ_lower
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    ENNReal.ofReal ((∑' i : RootLabel profile,
        isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile) ≤
      (scaledTangentialFirstVariationError profile ε).variation Set.univ := by
  exact (scaledTangentialFirstVariationError_variation_rootSet_lower profile ε).trans
    (measure_mono (Set.subset_univ _))

theorem scaledTangentialFirstVariationError_variation_univ_pos
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    0 < (scaledTangentialFirstVariationError profile ε).variation Set.univ := by
  have hcoeff : 0 < (∑' i : RootLabel profile,
      isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile :=
    div_pos (isolatedTotalCoefficient_pos profile)
      (profileSheetFirstCoefficient_pos profile)
  exact (ENNReal.ofReal_pos.mpr hcoeff).trans_le
    (scaledTangentialFirstVariationError_variation_univ_lower profile ε)

instance scaledTangentialFirstVariationError_variation_finite
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    IsFiniteMeasure (scaledTangentialFirstVariationError profile ε).variation := by
  have hposterior : IsFiniteMeasure
      (((profilePhysicalPosteriorMeasure profile ε).map Prod.fst).toSignedMeasure).variation := by
    rw [Measure.variation_toSignedMeasure]
    infer_instance
  have hsheet : IsFiniteMeasure
      ((sheetTangentialMeasure profile).toSignedMeasure).variation := by
    rw [Measure.variation_toSignedMeasure]
    infer_instance
  letI := hposterior
  letI := hsheet
  have hdiff : IsFiniteMeasure
      (((profilePhysicalPosteriorMeasure profile ε).map Prod.fst).toSignedMeasure -
        (sheetTangentialMeasure profile).toSignedMeasure).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hfirst : IsFiniteMeasure
      (signedFirstTangentialCorrection profile).variation := by
    unfold signedFirstTangentialCorrection
    have hroot : IsFiniteMeasure
        ((rootAtomicTangentialMeasure profile).toSignedMeasure).variation := by
      rw [Measure.variation_toSignedMeasure]
      infer_instance
    letI := hroot
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  letI := hdiff
  letI := hfirst
  unfold scaledTangentialFirstVariationError
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le

theorem scaledTangentialFirstVariationError_totalVariationReal_lower
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) :
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile ≤
      (scaledTangentialFirstVariationError profile ε).variation.real Set.univ := by
  have hpos : 0 ≤ (∑' i : RootLabel profile,
      isolatedCellCoefficient profile i) /
      profileSheetFirstCoefficient profile :=
    (div_pos (isolatedTotalCoefficient_pos profile)
      (profileSheetFirstCoefficient_pos profile)).le
  have h := scaledTangentialFirstVariationError_variation_univ_lower profile ε
  simpa only [ENNReal.toReal_ofReal hpos, Measure.real_def] using
    ENNReal.toReal_mono (measure_ne_top _ Set.univ) h

end

end VPSP.N3ProfileTangentialVariationLower20260927

#print axioms VPSP.N3ProfileTangentialVariationLower20260927.scaledTangentialFirstVariationError_totalVariationReal_lower
