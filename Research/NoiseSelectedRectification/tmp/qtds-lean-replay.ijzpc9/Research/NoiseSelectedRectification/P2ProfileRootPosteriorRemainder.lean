import Research.NoiseSelectedRectification.P2ProfileIsolatedTubeMass
import Research.NoiseSelectedRectification.P2ProfileComplementRemainder

/-!
# Vanishing posterior mass of the countable rank-two root branch

The root tubes are a literal countable physical union.  Their `O(epsilon^2)`
ambient mass and the selected sheet's `Omega(epsilon)` full-evidence floor
therefore imply a vanishing normalized contribution.  This is a separate
statement from the complement tail and does not yet identify the selected
sheet numerator.
-/

namespace VPSP.P2ProfileRootPosteriorRemainder

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileIsolatedTubeMass
open VPSP.P2ProfileSheetEvidence
open VPSP.P2ProfileSheetChangeOfVariables
open VPSP.P2StrictProfileTubeGeometry
open VPSP.P2ProfileRootCountability

noncomputable section

theorem exists_profileRootUnion_posteriorWeight_tendsto_zero
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ sigma : ℝ, 0 < sigma ∧
      Tendsto (fun epsilon : ℝ =>
        (∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume) /
        (∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases exists_summable_literal_isolatedTube_mass profile with
    ⟨c, rho, sigma, epsilon₀, hc, hrho, _hrho_quarter, hsigma, _hsigma_rho,
      hepsilon₀, _hsummable, hroot_mass⟩
  letI : Countable profile.roots := root_set_countable profile
  let L : ℝ := ∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume
  let B : ℝ := isolatedGaussianMassConstant c rho *
    ∑' r : profile.roots, Real.exp (-(r : ℝ) ^ 2 / 4)
  have hL : 0 < L := profileSheetRescaledLimitDensity_integral_pos profile
  have hone_rho : 0 < 1 - rho := by linarith
  have hmass_constant_nonneg : 0 ≤ isolatedGaussianMassConstant c rho := by
    unfold isolatedGaussianMassConstant
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hmass_constant_nonneg (tsum_nonneg fun r => (Real.exp_pos _).le)
  have hfloor := eventually_fullEvidence_ge_sheet_floor profile
  have hlinear : Tendsto (fun epsilon : ℝ => ((2 / L) * B) * epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 / L) * B)
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 / L) * B))).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds))
  refine ⟨sigma, hsigma, ?_⟩
  apply squeeze_zero'
  · filter_upwards [Ioc_mem_nhdsGT hepsilon₀, hfloor] with epsilon hepsilon_range hfloor_epsilon
    have hepsilon_pos : 0 < epsilon := hepsilon_range.1
    have hfloor_pos : 0 <
        ∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume := by
      have : 0 < (1 / 2 : ℝ) * L * epsilon := by positivity
      exact lt_of_lt_of_le this hfloor_epsilon
    exact div_nonneg
      (setIntegral_nonneg
        (MeasurableSet.iUnion fun r : profile.roots =>
          measurableSet_strictProfileRootTube (r : ℝ) sigma)
        fun z _ => profileDensity_nonneg profile epsilon z)
      hfloor_pos.le
  · filter_upwards [Ioc_mem_nhdsGT hepsilon₀, hfloor] with epsilon hepsilon_range hfloor_epsilon
    have hepsilon_pos : 0 < epsilon := hepsilon_range.1
    have hepsilon_le : epsilon ≤ epsilon₀ := hepsilon_range.2
    have hmass := hroot_mass hepsilon_pos hepsilon_le
    have hfloor_pos : 0 <
        ∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume := by
      have : 0 < (1 / 2 : ℝ) * L * epsilon := by positivity
      exact lt_of_lt_of_le this hfloor_epsilon
    have hupper_nonneg : 0 ≤ epsilon ^ 2 * B :=
      mul_nonneg (sq_nonneg _) hB
    calc
      (∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume) /
          (∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume) ≤
        (epsilon ^ 2 * B) /
          (∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume) := by
          apply div_le_div_of_nonneg_right _ hfloor_pos.le
          simpa [B, mul_assoc] using hmass
      _ ≤ (epsilon ^ 2 * B) / ((1 / 2 : ℝ) * L * epsilon) :=
        div_le_div_of_nonneg_left hupper_nonneg (by positivity) hfloor_epsilon
      _ = ((2 / L) * B) * epsilon := by
        field_simp [ne_of_gt hL, ne_of_gt hepsilon_pos]
  · exact hlinear

end

end VPSP.P2ProfileRootPosteriorRemainder

#print axioms VPSP.P2ProfileRootPosteriorRemainder.exists_profileRootUnion_posteriorWeight_tendsto_zero
