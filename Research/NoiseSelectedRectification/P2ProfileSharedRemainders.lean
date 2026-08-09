import Research.NoiseSelectedRectification.P2ProfileFullPhysicalAssembly
import Research.NoiseSelectedRectification.P2ProfileComplementRemainder

/-!
# Shared-allocation scaled remainders

The root and complement terms below use one already-fixed physical allocation.
They prove true `o(epsilon)` evidence remainders before any posterior quotient
is formed.
-/

namespace VPSP.P2ProfileSharedRemainders

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2StrictProfileTubeGeometry
open VPSP.P2ProfileLiteralComplementGap
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileIsolatedTubeMass
open VPSP.P2ProfileSharedAllocation
open VPSP.P2ProfileComplementRemainder
open VPSP.P2ProfileFullPhysicalAssembly

noncomputable section

/-- On the common physical allocation, both non-selected pieces are
`o(epsilon)` at evidence scale. -/
theorem exists_sharedProfileRemainders_scaled_tendsto_zero
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ c rho sigma epsilon₀ gap : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧ 0 < sigma ∧ sigma ≤ rho ∧
      0 < epsilon₀ ∧ 0 < gap ∧
      Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
        ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
        ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
          profileDensity profile epsilon z ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases exists_sharedProfileComplement_mass_bound profile with
    ⟨c, rho, sigma, epsilon₀, gap, hc, hrho, hrho_quarter, hsigma, hsigma_rho,
      hepsilon₀, hgap, hroot_mass, hcomplement_mass⟩
  let B : ℝ := isolatedGaussianMassConstant c rho *
    ∑' r : profile.roots, Real.exp (-(r : ℝ) ^ 2 / 4)
  let A : ℝ := ∫ z : ℝ × ℝ, gaussianPrior z ∂volume
  letI : Countable profile.roots := VPSP.P2ProfileRootCountability.root_set_countable profile
  have hmass_constant_nonneg : 0 ≤ isolatedGaussianMassConstant c rho := by
    unfold isolatedGaussianMassConstant
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hmass_constant_nonneg (tsum_nonneg fun r => (Real.exp_pos _).le)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact integral_nonneg fun z => gaussianPrior_nonneg z
  have hroot_linear : Tendsto (fun epsilon : ℝ => B * epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => B) (𝓝[>] (0 : ℝ)) (𝓝 B)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hcomplement_tail : Tendsto (fun epsilon : ℝ =>
      A * (Real.exp (-(gap / (2 * epsilon ^ 2))) / epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htail := profileComplement_gap_scaled_tendsto_zero hgap
    simpa only [neg_div, mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) (𝓝[>] (0 : ℝ)) (𝓝 A)).mul htail)
  refine ⟨c, rho, sigma, epsilon₀, gap, hc, hrho, hrho_quarter, hsigma, hsigma_rho,
    hepsilon₀, hgap, ?_, ?_⟩
  · apply squeeze_zero'
    · filter_upwards [Ioc_mem_nhdsGT hepsilon₀] with epsilon hepsilon_range
      have hepsilon_pos : 0 < epsilon := hepsilon_range.1
      exact mul_nonneg (inv_nonneg.mpr hepsilon_pos.le)
        (setIntegral_nonneg
          (MeasurableSet.iUnion fun r : profile.roots =>
            measurableSet_strictProfileRootTube (r : ℝ) sigma)
          fun z _ => profileDensity_nonneg profile epsilon z)
    · filter_upwards [Ioc_mem_nhdsGT hepsilon₀] with epsilon hepsilon_range
      have hepsilon_pos : 0 < epsilon := hepsilon_range.1
      have hepsilon_le : epsilon ≤ epsilon₀ := hepsilon_range.2
      have hmass := hroot_mass hepsilon_pos hepsilon_le
      have hupper : 0 ≤ epsilon ^ 2 * B := mul_nonneg (sq_nonneg _) hB
      calc
        epsilon⁻¹ * ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
            profileDensity profile epsilon z ∂volume ≤
          epsilon⁻¹ * (epsilon ^ 2 * B) :=
          mul_le_mul_of_nonneg_left (by simpa [B, mul_assoc] using hmass)
            (inv_nonneg.mpr hepsilon_pos.le)
        _ = B * epsilon := by field_simp [ne_of_gt hepsilon_pos]
    · exact hroot_linear
  · apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      have hepsilon_pos : 0 < epsilon := hepsilon
      exact mul_nonneg (inv_nonneg.mpr hepsilon_pos.le)
        (setIntegral_nonneg (measurableSet_strictProfileTubeUnion profile sigma).compl
          fun z _ => profileDensity_nonneg profile epsilon z)
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      have hepsilon_pos : 0 < epsilon := hepsilon
      have hmass := hcomplement_mass hepsilon_pos
      have hupper : 0 ≤ Real.exp (-(gap / (2 * epsilon ^ 2))) * A :=
        mul_nonneg (Real.exp_nonneg _) hA
      calc
        epsilon⁻¹ * ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
            profileDensity profile epsilon z ∂volume ≤
          epsilon⁻¹ * (Real.exp (-(gap / (2 * epsilon ^ 2))) * A) :=
          mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hepsilon_pos.le)
        _ = A * (Real.exp (-(gap / (2 * epsilon ^ 2))) / epsilon) := by
          field_simp [ne_of_gt hepsilon_pos]
    · exact hcomplement_tail

/-- Bounded observable numerators on the two nonselected pieces are also
`o(epsilon)` on the same physical allocation. -/
theorem exists_sharedProfileObservableRemainders_scaled_tendsto_zero
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (bound : ℝ) (hbound : ∀ z, ‖test z‖ ≤ bound) :
    ∃ c rho sigma epsilon₀ gap : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧ 0 < sigma ∧ sigma ≤ rho ∧
      0 < epsilon₀ ∧ 0 < gap ∧
      Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
        ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          test z * profileDensity profile epsilon z ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
        ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
          test z * profileDensity profile epsilon z ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases exists_sharedProfileRemainders_scaled_tendsto_zero profile with
    ⟨c, rho, sigma, epsilon₀, gap, hc, hrho, hrho_quarter, hsigma, hsigma_rho,
      hepsilon₀, hgap, hroot, hcomplement⟩
  have hbound_nonneg : 0 ≤ bound := (norm_nonneg (test (0, 0))).trans (hbound (0, 0))
  have hroot_upper : Tendsto (fun epsilon : ℝ =>
      bound * (epsilon⁻¹ * ∫ z in ⋃ r : profile.roots,
        strictProfileRootTube (r : ℝ) sigma, profileDensity profile epsilon z ∂volume))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => bound) (𝓝[>] (0 : ℝ)) (𝓝 bound)).mul hroot)
  have hcomplement_upper : Tendsto (fun epsilon : ℝ =>
      bound * (epsilon⁻¹ * ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
        profileDensity profile epsilon z ∂volume))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => bound) (𝓝[>] (0 : ℝ)) (𝓝 bound)).mul hcomplement)
  refine ⟨c, rho, sigma, epsilon₀, gap, hc, hrho, hrho_quarter, hsigma, hsigma_rho,
    hepsilon₀, hgap, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using (show Tendsto (fun epsilon : ℝ =>
        |epsilon⁻¹ * ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          test z * profileDensity profile epsilon z ∂volume|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) by
      apply squeeze_zero'
      · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
        exact abs_nonneg _
      · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
        have hepsilon_pos : 0 < epsilon := hepsilon
        have habs := abs_setIntegral_profileObservable_le_bound_mul_density
          profile epsilon test bound hbound
          (⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma)
        calc
          |epsilon⁻¹ * ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
              test z * profileDensity profile epsilon z ∂volume| =
            epsilon⁻¹ * |∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
              test z * profileDensity profile epsilon z ∂volume| := by
              rw [abs_mul, abs_inv, abs_of_pos hepsilon_pos]
          _ ≤ epsilon⁻¹ * (bound * ∫ z in ⋃ r : profile.roots,
              strictProfileRootTube (r : ℝ) sigma, profileDensity profile epsilon z ∂volume) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hepsilon_pos.le)
          _ = bound * (epsilon⁻¹ * ∫ z in ⋃ r : profile.roots,
              strictProfileRootTube (r : ℝ) sigma, profileDensity profile epsilon z ∂volume) := by ring
      · exact hroot_upper)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using (show Tendsto (fun epsilon : ℝ =>
        |epsilon⁻¹ * ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
          test z * profileDensity profile epsilon z ∂volume|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) by
      apply squeeze_zero'
      · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
        exact abs_nonneg _
      · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
        have hepsilon_pos : 0 < epsilon := hepsilon
        have habs := abs_setIntegral_profileObservable_le_bound_mul_density
          profile epsilon test bound hbound (strictProfileTubeUnion profile sigma)ᶜ
        calc
          |epsilon⁻¹ * ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
              test z * profileDensity profile epsilon z ∂volume| =
            epsilon⁻¹ * |∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
              test z * profileDensity profile epsilon z ∂volume| := by
              rw [abs_mul, abs_inv, abs_of_pos hepsilon_pos]
          _ ≤ epsilon⁻¹ * (bound * ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
              profileDensity profile epsilon z ∂volume) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hepsilon_pos.le)
          _ = bound * (epsilon⁻¹ * ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
              profileDensity profile epsilon z ∂volume) := by ring
      · exact hcomplement_upper)

end

end VPSP.P2ProfileSharedRemainders

#print axioms VPSP.P2ProfileSharedRemainders.exists_sharedProfileRemainders_scaled_tendsto_zero
#print axioms VPSP.P2ProfileSharedRemainders.exists_sharedProfileObservableRemainders_scaled_tendsto_zero
