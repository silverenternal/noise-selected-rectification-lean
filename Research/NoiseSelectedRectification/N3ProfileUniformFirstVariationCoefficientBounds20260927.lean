import Research.NoiseSelectedRectification.N3UniformPosteriorVariationAlgebra20260927
import Research.NoiseSelectedRectification.N3ProfilePhysicalUniformBLRate20260927

/-! Actual coefficient bounds needed to instantiate the uniform normalization
algebra on the profile model's unit bounded-Lipschitz class. These bounds do
not assert a uniform second-order numerator remainder. -/

namespace VPSP.N3ProfileUniformFirstVariationCoefficientBounds20260927

open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfilePhysicalUniformBLRate20260927
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

theorem rootWeightedCoefficient_unitBL_abs_le
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test) :
    |rootWeightedCoefficient profile test| ≤
      ∑' i : RootLabel profile, isolatedCellCoefficient profile i := by
  have hpoint : ∀ i : RootLabel profile,
      ‖isolatedCellCoefficient profile i *
        test (profile.periodicRootPoint i.1.1 i.2, 1)‖ ≤
          isolatedCellCoefficient profile i := by
    intro i
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (isolatedCellCoefficient_pos profile i)]
    exact mul_le_of_le_one_right (isolatedCellCoefficient_pos profile i).le
      (htest.1 _)
  have h := tsum_of_norm_bounded
    (summable_isolatedCellCoefficient profile).hasSum hpoint
  simpa only [rootWeightedCoefficient, Real.norm_eq_abs] using h

/-- The actual sheet and root first-variation coefficients have a common
test-independent bound on the unit bounded-Lipschitz class. -/
theorem profile_firstVariation_coefficients_unitBL_bounded
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test) :
    |sheetWeightedCoefficient profile test| ≤
        profileSheetFirstCoefficient profile ∧
      |rootWeightedCoefficient profile test| ≤
        ∑' i : RootLabel profile, isolatedCellCoefficient profile i :=
  ⟨sheetWeightedCoefficient_unitBL_abs_le profile htest,
    rootWeightedCoefficient_unitBL_abs_le profile htest⟩

def profileFirstVariationCommonCoefficientBound
    (profile : PeriodicSimpleRootProfile) : ℝ :=
  max (profileSheetFirstCoefficient profile)
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i)

theorem profileFirstVariationCommonCoefficientBound_nonneg
    (profile : PeriodicSimpleRootProfile) :
    0 ≤ profileFirstVariationCommonCoefficientBound profile := by
  unfold profileFirstVariationCommonCoefficientBound
  exact (profileSheetFirstCoefficient_pos profile).le.trans (le_max_left _ _)

theorem profile_firstVariation_coefficients_common_bound
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test) :
    |sheetWeightedCoefficient profile test| ≤
        profileFirstVariationCommonCoefficientBound profile ∧
      |rootWeightedCoefficient profile test| ≤
        profileFirstVariationCommonCoefficientBound profile := by
  rcases profile_firstVariation_coefficients_unitBL_bounded profile htest with
    ⟨hsheet, hroot⟩
  exact ⟨hsheet.trans (le_max_left _ _),
    hroot.trans (le_max_right _ _)⟩

#print axioms rootWeightedCoefficient_unitBL_abs_le
#print axioms profile_firstVariation_coefficients_unitBL_bounded
#print axioms profile_firstVariation_coefficients_common_bound

end
end VPSP.N3ProfileUniformFirstVariationCoefficientBounds20260927
