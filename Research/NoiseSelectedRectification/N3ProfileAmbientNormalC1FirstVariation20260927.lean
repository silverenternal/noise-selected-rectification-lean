import Research.NoiseSelectedRectification.N3ProfileWeightedPhysicalTwoTerm20260927
import Research.NoiseSelectedRectification.N3ProfilePhysicalUniformBLRate20260927

/-! Pointwise first variation for ambient unit bounded-Lipschitz observables
with a continuous normal derivative trace. The BL condition supplies both
the global normal Lipschitz bound and the derivative bound needed by the
weighted sheet theorem. This does not assert uniformity over the test class. -/

namespace VPSP.N3ProfileAmbientNormalC1FirstVariation20260927

open Filter Topology
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfilePhysicalUniformBLRate20260927

noncomputable section

theorem unitBL_normal_derivative_bound
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test)
    (df : ℝ → ℝ)
    (hderiv : ∀ s : ℝ, HasDerivAt (fun h : ℝ => test (s, h)) (df s) 0)
    (s : ℝ) : |df s| ≤ 1 := by
  have hLip : LipschitzWith 1 (fun h : ℝ => test (s, h)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := htest.2.dist_le_mul (s, x) (s, y)
    simpa only [NNReal.coe_one, one_mul, dist_prod_same_left] using h
  have hbound := norm_deriv_le_of_lipschitz (x₀ := (0 : ℝ)) hLip
  simpa [Real.norm_eq_abs, hderiv s |>.deriv] using hbound

/-- The true whole-plane posterior has the root-atom first correction for
each ambient unit BL test with a continuous normal derivative trace. -/
theorem profileClassPhysicalPosterior_ambient_normalC1_firstVariation
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ) (htest : IsUnitBoundedLipschitz test)
    (hdf : Continuous df)
    (hderiv : ∀ s : ℝ, HasDerivAt (fun h : ℝ => test (s, h)) (df s) 0) :
    Tendsto (fun ε : ℝ =>
      (profileClassPhysicalPosteriorExpectation profile ε test -
        sheetWeightedCoefficient profile test /
          profileSheetFirstCoefficient profile) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (rootWeightedCoefficient profile test /
          profileSheetFirstCoefficient profile -
        (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
          sheetWeightedCoefficient profile test /
          profileSheetFirstCoefficient profile ^ 2)) := by
  apply profileClassPhysicalPosterior_firstVariation profile test df
    htest.2.continuous hdf htest.1
    (D := 1)
  · exact unitBL_normal_derivative_bound htest df hderiv
  · intro s h
    simpa using unitBL_normal_lipschitz htest s h
  · exact hderiv

end
end VPSP.N3ProfileAmbientNormalC1FirstVariation20260927

#print axioms VPSP.N3ProfileAmbientNormalC1FirstVariation20260927.unitBL_normal_derivative_bound
#print axioms VPSP.N3ProfileAmbientNormalC1FirstVariation20260927.profileClassPhysicalPosterior_ambient_normalC1_firstVariation
