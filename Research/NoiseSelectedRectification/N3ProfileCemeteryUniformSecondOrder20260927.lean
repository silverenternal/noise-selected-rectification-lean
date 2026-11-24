import Research.NoiseSelectedRectification.N3ProfileUniformFirstVariationCoefficientBounds20260927

/-! The genuine profile cemetery has a single second-order negligible mass
bound for every unit-bounded observable simultaneously. -/

namespace VPSP.N3ProfileCemeteryUniformSecondOrder20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

/-- One sufficiently small-noise range controls the actual physical
cemetery's epsilon-squared weighted contribution for *all* continuous
unit-bounded physical tests. -/
theorem profileClassPhysicalCemetery_uniform_secondOrder
    (profile : PeriodicSimpleRootProfile) {ρ : ℝ} (hρ : 0 < ρ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ test : ℝ × ℝ → ℝ, Continuous test →
        (∀ z, ‖test z‖ ≤ 1) →
          ‖(standardGaussianNormalizingConstant 2 *
            ∫ z in (profileClassPhysicalRegion profile ρ)ᶜ,
              profileClassDensity profile ε z * test z ∂volume) /
                ε ^ 2‖ < η := by
  have hmass := profileClassPhysicalCemeteryMass_secondOrder_tendsto_zero
    profile hρ
  have hsmall := hmass.eventually (Iio_mem_nhds hη)
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hsmallε
  change 0 < ε at hε
  intro test htest hbound
  have hpoint :
      ‖(standardGaussianNormalizingConstant 2 *
        ∫ z in (profileClassPhysicalRegion profile ρ)ᶜ,
          profileClassDensity profile ε z * test z ∂volume) / ε ^ 2‖ ≤
        profileClassPhysicalCemeteryMass profile ρ ε / ε ^ 2 := by
    rw [norm_div, norm_mul]
    simp only [Real.norm_eq_abs, abs_of_pos (pow_pos hε 2),
      abs_of_pos (standardGaussianNormalizingConstant_pos 2)]
    unfold profileClassPhysicalCemeteryMass
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (norm_weighted_setIntegral_le_mass profile ε _
          (measurableSet_profileClassPhysicalRegion profile ρ).compl
          htest hbound)
        (standardGaussianNormalizingConstant_pos 2).le) (pow_nonneg hε.le 2)
  exact hpoint.trans_lt hsmallε

#print axioms profileClassPhysicalCemetery_uniform_secondOrder

end
end VPSP.N3ProfileCemeteryUniformSecondOrder20260927
