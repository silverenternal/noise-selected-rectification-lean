import Research.NoiseSelectedRectification.P2ProfileLiteralComplementGap
import Research.NoiseSelectedRectification.P2ProfileGaussianDensity
import Research.NoiseSelectedRectification.P2ProfileSheetChangeOfVariables
import Research.NoiseSelectedRectification.P1EnergyGapComplement

/-!
# Actual likelihood remainder on the literal physical complement

This module converts the literal residual-energy gap into an estimate for the
one genuine ambient density.  It does not normalize a posterior and does not
replace the strict physical allocation by a closed proxy strip: those are
separate assembly obligations.
-/

namespace VPSP.P2ProfileComplementRemainder

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileLiteralComplementGap
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileSheetEvidence
open VPSP.P2ProfileSheetChangeOfVariables
open VPSP.P1EnergyGapComplement

noncomputable section

/-- Outside the literal physical allocation, the genuine likelihood is
bounded by the exponential of the actual residual gap. -/
theorem exists_profileComplement_density_pointwise_bound
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ rho gap : ℝ, 0 < rho ∧ 0 < gap ∧
      ∀ {epsilon : ℝ}, 0 < epsilon → ∀ z ∉ strictProfileTubeUnion profile rho,
        profileDensity profile epsilon z ≤
          Real.exp (-(gap / (2 * epsilon ^ 2))) * gaussianPrior z := by
  rcases energy_lower_bound_outside_strictProfileTubeUnion profile with
    ⟨rho, eta, hrho, heta, henergy⟩
  let gap : ℝ := min (rho ^ 2 / 4) (eta ^ 2 / 4)
  have hgap : 0 < gap := by
    dsimp [gap]
    exact lt_min (by positivity) (by positivity)
  refine ⟨rho, gap, hrho, hgap, ?_⟩
  intro epsilon hepsilon z hz
  have henergy_gap : gap ≤ profile.energy z := henergy z hz
  have hdenom : 0 < 2 * epsilon ^ 2 := by positivity
  have hexponent : gap / (2 * epsilon ^ 2) ≤ profile.energy z / (2 * epsilon ^ 2) :=
    (div_le_div_iff_of_pos_right hdenom).2 henergy_gap
  have hlikelihood : profileLikelihood profile epsilon z ≤
      Real.exp (-(gap / (2 * epsilon ^ 2))) :=
    profileLikelihood_le_of_exponent_lower hexponent
  unfold profileDensity
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left hlikelihood (gaussianPrior_nonneg z))

/-- The literal physical complement has a real-density exponential remainder.
The constant is the actual finite Gaussian-prior mass rather than a synthetic
branch weight. -/
theorem exists_profileComplement_mass_bound
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ rho gap : ℝ, 0 < rho ∧ 0 < gap ∧
      ∀ {epsilon : ℝ}, 0 < epsilon →
        ∫ z in (strictProfileTubeUnion profile rho)ᶜ, profileDensity profile epsilon z ∂volume ≤
          Real.exp (-(gap / (2 * epsilon ^ 2))) *
            ∫ z : ℝ × ℝ, gaussianPrior z ∂volume := by
  rcases exists_profileComplement_density_pointwise_bound profile with
    ⟨rho, gap, hrho, hgap, hpointwise⟩
  refine ⟨rho, gap, hrho, hgap, ?_⟩
  intro epsilon hepsilon
  let c : ℝ := Real.exp (-(gap / (2 * epsilon ^ 2)))
  let remainder : Set (ℝ × ℝ) := (strictProfileTubeUnion profile rho)ᶜ
  have hrem_measurable : MeasurableSet remainder := by
    dsimp [remainder]
    exact (measurableSet_strictProfileTubeUnion profile rho).compl
  have hprior_integrable : Integrable (fun z : ℝ × ℝ => c * gaussianPrior z) volume :=
    integrable_gaussianPrior.const_mul c
  have hprior_nonneg : 0 ≤ᵐ[volume] fun z : ℝ × ℝ => c * gaussianPrior z := by
    filter_upwards with z
    exact mul_nonneg (Real.exp_nonneg _) (gaussianPrior_nonneg z)
  have hset :
      ∫ z in remainder, profileDensity profile epsilon z ∂volume ≤
        ∫ z in remainder, c * gaussianPrior z ∂volume := by
    refine setIntegral_mono_on (integrable_profileDensity profile epsilon).integrableOn
      hprior_integrable.integrableOn hrem_measurable ?_
    intro z hz
    exact hpointwise hepsilon z hz
  have hfull :
      ∫ z in remainder, c * gaussianPrior z ∂volume ≤
        ∫ z : ℝ × ℝ, c * gaussianPrior z ∂volume :=
    setIntegral_le_integral hprior_integrable hprior_nonneg
  change ∫ z in remainder, profileDensity profile epsilon z ∂volume ≤
    c * ∫ z : ℝ × ℝ, gaussianPrior z ∂volume
  calc
    ∫ z in remainder, profileDensity profile epsilon z ∂volume ≤
        ∫ z in remainder, c * gaussianPrior z ∂volume := hset
    _ ≤ ∫ z : ℝ × ℝ, c * gaussianPrior z ∂volume := hfull
    _ = c * ∫ z : ℝ × ℝ, gaussianPrior z ∂volume := by rw [integral_const_mul]

/-- A positive literal residual gap is negligible after the selected
codimension-one evidence scaling.  This is independent of the profile and is
kept separate from the subsequent quotient argument. -/
theorem profileComplement_gap_scaled_tendsto_zero {gap : ℝ} (hgap : 0 < gap) :
    Tendsto (fun epsilon : ℝ =>
      Real.exp (-gap / (2 * epsilon ^ 2)) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using rescaled_energyGap_tail_tendsto_zero hgap 1

/-- The literal complement carries vanishing normalized posterior mass.  The
proof divides only by the genuine full evidence, using the independently
proved selected-sheet lower floor.  It therefore closes the complement part
of the profile P2-G2 assembly without promoting a full posterior-selection
law. -/
theorem exists_profileComplement_posteriorWeight_tendsto_zero
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ rho gap : ℝ, 0 < rho ∧ 0 < gap ∧
      Tendsto (fun epsilon : ℝ =>
        (∫ z in (strictProfileTubeUnion profile rho)ᶜ,
          profileDensity profile epsilon z ∂volume) /
        (∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases exists_profileComplement_mass_bound profile with
    ⟨rho, gap, hrho, hgap, hmass⟩
  let L : ℝ := ∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume
  let A : ℝ := ∫ z : ℝ × ℝ, gaussianPrior z ∂volume
  have hL : 0 < L := profileSheetRescaledLimitDensity_integral_pos profile
  have hA : 0 ≤ A := by
    dsimp [A]
    exact integral_nonneg fun z => gaussianPrior_nonneg z
  have hfloor := eventually_fullEvidence_ge_sheet_floor profile
  have htail := profileComplement_gap_scaled_tendsto_zero hgap
  have htail_parenthesized : Tendsto (fun epsilon : ℝ =>
      Real.exp (-(gap / (2 * epsilon ^ 2))) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply htail.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hepsilon_pos : 0 < epsilon := hepsilon
    congr 1
    field_simp [ne_of_gt hepsilon_pos]
  have hupper_limit : Tendsto (fun epsilon : ℝ =>
      ((2 / L) * A) * (Real.exp (-(gap / (2 * epsilon ^ 2))) / epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 / L) * A)
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 / L) * A))).mul htail_parenthesized)
  refine ⟨rho, gap, hrho, hgap, ?_⟩
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin, hfloor] with epsilon hepsilon hfloor_epsilon
    have hepsilon_pos : 0 < epsilon := hepsilon
    have hfloor_pos : 0 <
        ∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume := by
      have : 0 < (1 / 2 : ℝ) * L * epsilon := by positivity
      exact lt_of_lt_of_le this hfloor_epsilon
    exact div_nonneg
      (setIntegral_nonneg (measurableSet_strictProfileTubeUnion profile rho).compl
        fun z _ => profileDensity_nonneg profile epsilon z)
      hfloor_pos.le
  · filter_upwards [self_mem_nhdsWithin, hfloor] with epsilon hepsilon hfloor_epsilon
    have hepsilon_pos : 0 < epsilon := hepsilon
    have hmass_epsilon := hmass hepsilon_pos
    have hfloor_pos : 0 <
        ∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume := by
      have : 0 < (1 / 2 : ℝ) * L * epsilon := by positivity
      exact lt_of_lt_of_le this hfloor_epsilon
    have hupper_nonneg : 0 ≤ Real.exp (-(gap / (2 * epsilon ^ 2))) * A :=
      mul_nonneg (Real.exp_nonneg _) hA
    calc
      (∫ z in (strictProfileTubeUnion profile rho)ᶜ,
          profileDensity profile epsilon z ∂volume) /
          (∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume) ≤
        (Real.exp (-(gap / (2 * epsilon ^ 2))) * A) /
          (∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume) := by
          apply div_le_div_of_nonneg_right _ hfloor_pos.le
          simpa [A] using hmass_epsilon
      _ ≤ (Real.exp (-(gap / (2 * epsilon ^ 2))) * A) /
          ((1 / 2 : ℝ) * L * epsilon) :=
        div_le_div_of_nonneg_left hupper_nonneg (by positivity) hfloor_epsilon
      _ = ((2 / L) * A) *
          (Real.exp (-(gap / (2 * epsilon ^ 2))) / epsilon) := by
        field_simp [ne_of_gt hL, ne_of_gt hepsilon_pos]
  · exact hupper_limit

end

end VPSP.P2ProfileComplementRemainder

#print axioms VPSP.P2ProfileComplementRemainder.exists_profileComplement_density_pointwise_bound
#print axioms VPSP.P2ProfileComplementRemainder.exists_profileComplement_mass_bound
#print axioms VPSP.P2ProfileComplementRemainder.profileComplement_gap_scaled_tendsto_zero
#print axioms VPSP.P2ProfileComplementRemainder.exists_profileComplement_posteriorWeight_tendsto_zero
