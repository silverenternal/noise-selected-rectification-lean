import Research.NoiseSelectedRectification.P2ProfileSheetBoundary
import Research.NoiseSelectedRectification.P2ProfileLiteralComplementGap
import Research.NoiseSelectedRectification.P2ProfileIsolatedTubeMass

/-!
# Common-radius physical allocation for the profile route

This module removes the quantifier mismatch between the rank-two root-tube
estimate and the exterior-complement estimate.  It derives the latter at an
arbitrary smaller root radius from the same F-side local coercivity and
exterior-gap witness, so all later evidence and observable decompositions use
one literal allocation.
-/

namespace VPSP.P2ProfileSharedAllocation

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2StrictProfileTubeGeometry
open VPSP.P2ProfileLiteralComplementGap
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileIsolatedTubeMass

noncomputable section

/-- The exterior gap persists when the root tube radius is reduced, provided
the annulus exposed by that reduction is controlled by the same local
coercivity witness. -/
theorem energy_lower_bound_outside_sharedProfileTubeUnion
    (profile : UniformlySeparatedSimpleRootProfile) {c rho eta sigma : ℝ}
    (hc : 0 < c) (heta : 0 < eta) (hsigma : 0 < sigma)
    (hcoercive : ∀ ⦃r u : ℝ⦄, r ∈ profile.roots → |u| ≤ rho →
      c * |u| ≤ |profile.g (r + u)|)
    (hgap : ∀ x : ℝ, (∀ r ∈ profile.roots, rho ≤ |x - r|) → eta ≤ |profile.g x|) :
    ∀ z ∉ strictProfileTubeUnion profile sigma,
      min (sigma ^ 2 / 4) ((min eta (c * sigma)) ^ 2 / 4) ≤ profile.energy z := by
  intro z hz
  have hsheet : z ∉ strictProfileSheetTube := by
    intro hzsheet
    exact hz (Or.inl hzsheet)
  have hyhalf : (1 / 2 : ℝ) ≤ |z.2| := by
    change ¬ |z.2| < (1 / 2 : ℝ) at hsheet
    exact le_of_not_gt hsheet
  by_cases hyfar : sigma ≤ |z.2 - 1|
  · have hy_sq : (1 / 4 : ℝ) ≤ z.2 ^ 2 := by
      have hnonneg : 0 ≤ |z.2| := abs_nonneg _
      have hsq := sq_le_sq₀ (show 0 ≤ (1 / 2 : ℝ) by norm_num) hnonneg
      norm_num [sq_abs] at hsq ⊢
      exact hsq.mpr hyhalf
    have hyfar_sq : sigma ^ 2 ≤ (z.2 - 1) ^ 2 := by
      have hnonneg : 0 ≤ |z.2 - 1| := abs_nonneg _
      have := sq_le_sq₀ hsigma.le hnonneg
      simpa [sq_abs] using this.mpr hyfar
    have hproduct : sigma ^ 2 / 4 ≤ z.2 ^ 2 * (z.2 - 1) ^ 2 := by
      calc
        sigma ^ 2 / 4 = (1 / 4 : ℝ) * sigma ^ 2 := by ring
        _ ≤ z.2 ^ 2 * (z.2 - 1) ^ 2 :=
          mul_le_mul hy_sq hyfar_sq (sq_nonneg _) (by positivity)
    have henergy : sigma ^ 2 / 4 ≤ profile.energy z := by
      unfold energy forward
      nlinarith [sq_nonneg (z.2 * profile.g z.1)]
    exact (min_le_left _ _).trans henergy
  · have hynear : |z.2 - 1| < sigma := lt_of_not_ge hyfar
    have hxaway : ∀ r ∈ profile.roots, sigma ≤ |z.1 - r| := by
      intro r hr
      by_contra hnot
      have hxnear : |z.1 - r| < sigma := lt_of_not_ge hnot
      apply hz
      right
      exact Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨hr, ⟨hxnear, hynear⟩⟩⟩
    have hg : min eta (c * sigma) ≤ |profile.g z.1| := by
      by_cases hfar : ∀ r ∈ profile.roots, rho ≤ |z.1 - r|
      · exact (min_le_left _ _).trans (hgap z.1 hfar)
      · push Not at hfar
        rcases hfar with ⟨r, hr, hnear_root⟩
        have hlocal := hcoercive hr (le_of_lt hnear_root)
        have hdist : sigma ≤ |z.1 - r| := hxaway r hr
        have hcoercive_at_x : c * |z.1 - r| ≤ |profile.g z.1| := by
          rw [show r + (z.1 - r) = z.1 by ring] at hlocal
          exact hlocal
        have hsmall : c * sigma ≤ |profile.g z.1| :=
          (mul_le_mul_of_nonneg_left hdist hc.le).trans hcoercive_at_x
        exact (min_le_right _ _).trans hsmall
    have hy_sq : (1 / 4 : ℝ) ≤ z.2 ^ 2 := by
      have hnonneg : 0 ≤ |z.2| := abs_nonneg _
      have hsq := sq_le_sq₀ (show 0 ≤ (1 / 2 : ℝ) by norm_num) hnonneg
      norm_num [sq_abs] at hsq ⊢
      exact hsq.mpr hyhalf
    have hgamma_nonneg : 0 ≤ min eta (c * sigma) :=
      le_min heta.le (mul_nonneg hc.le hsigma.le)
    have hg_sq : (min eta (c * sigma)) ^ 2 ≤ profile.g z.1 ^ 2 := by
      have hnonneg : 0 ≤ |profile.g z.1| := abs_nonneg _
      have := sq_le_sq₀ hgamma_nonneg hnonneg
      simpa [sq_abs] using this.mpr hg
    have hproduct : (min eta (c * sigma)) ^ 2 / 4 ≤ z.2 ^ 2 * profile.g z.1 ^ 2 := by
      calc
        (min eta (c * sigma)) ^ 2 / 4 =
            (1 / 4 : ℝ) * (min eta (c * sigma)) ^ 2 := by ring
        _ ≤ z.2 ^ 2 * profile.g z.1 ^ 2 :=
          mul_le_mul hy_sq hg_sq (sq_nonneg _) (by positivity)
    have henergy : (min eta (c * sigma)) ^ 2 / 4 ≤ profile.energy z := by
      unfold energy forward
      nlinarith [sq_nonneg (z.2 * (z.2 - 1))]
    exact (min_le_right _ _).trans henergy

/-- One common physical radius controls both the literal countable root mass
and the literal complement gap.  This is the quantifier-safe interface needed
before a full evidence or observable numerator may be decomposed. -/
theorem exists_sharedProfileTube_allocation
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ c rho sigma epsilon₀ gap : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧ 0 < sigma ∧ sigma ≤ rho ∧
      0 < epsilon₀ ∧ 0 < gap ∧
      (∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ epsilon₀ →
        ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume ≤
          epsilon ^ 2 * isolatedGaussianMassConstant c rho *
            ∑' r : profile.roots, Real.exp (-(r : ℝ) ^ 2 / 4)) ∧
      (∀ z ∉ strictProfileTubeUnion profile sigma, gap ≤ profile.energy z) := by
  rcases exists_summable_literal_isolatedTube_mass profile with
    ⟨c, rho, sigma₀, epsilon₀, hc, hrho, hrho_quarter, hsigma₀, hsigma₀_rho,
      hepsilon₀, _hsummable, hroot_mass⟩
  rcases profile.exists_uniform_physical_geometry with
    ⟨_separation, cphys, rho_phys, eta, _hseparation, hcphys, hrho_phys,
      _hrho_sep, _hrho_phys_quarter, heta, _hrootsep, hcoercive, hgap⟩
  let sigma : ℝ := min sigma₀ rho_phys
  let gamma : ℝ := min eta (cphys * sigma)
  let gap : ℝ := min (sigma ^ 2 / 4) (gamma ^ 2 / 4)
  have hsigma : 0 < sigma := by
    dsimp [sigma]
    exact lt_min hsigma₀ hrho_phys
  have hsigma_sigma₀ : sigma ≤ sigma₀ := by
    dsimp [sigma]
    exact min_le_left _ _
  have hsigma_phys : sigma ≤ rho_phys := by
    dsimp [sigma]
    exact min_le_right _ _
  have hgamma : 0 < gamma := by
    dsimp [gamma]
    exact lt_min heta (mul_pos hcphys hsigma)
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact lt_min (by positivity) (by positivity)
  have hroot_subset :
      (⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma) ⊆
        ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma₀ := by
    intro z hz
    rcases Set.mem_iUnion.1 hz with ⟨r, hr⟩
    exact Set.mem_iUnion.2 ⟨r, ⟨hr.1.trans_le hsigma_sigma₀, hr.2.trans_le hsigma_sigma₀⟩⟩
  have henergy : ∀ z ∉ strictProfileTubeUnion profile sigma, gap ≤ profile.energy z := by
    intro z hz
    have hshared := energy_lower_bound_outside_sharedProfileTubeUnion profile
      hcphys heta hsigma hcoercive hgap z hz
    simpa [gap, gamma] using hshared
  refine ⟨c, rho, sigma, epsilon₀, gap, hc, hrho, hrho_quarter, hsigma,
    hsigma_sigma₀.trans hsigma₀_rho, hepsilon₀, hgap_pos, ?_, henergy⟩
  intro epsilon hepsilon_pos hepsilon_le
  have hlarge := hroot_mass hepsilon_pos hepsilon_le
  have hmono :
      ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
        profileDensity profile epsilon z ≤
      ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma₀,
        profileDensity profile epsilon z := by
    exact MeasureTheory.setIntegral_mono_set (s := ⋃ r : profile.roots,
        strictProfileRootTube (r : ℝ) sigma) (t := ⋃ r : profile.roots,
        strictProfileRootTube (r : ℝ) sigma₀)
      (integrable_profileDensity profile epsilon).integrableOn
      (Filter.Eventually.of_forall fun z => profileDensity_nonneg profile epsilon z)
      (Filter.Eventually.of_forall fun z hz => hroot_subset hz)
  calc
    ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
        profileDensity profile epsilon z ≤
      ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma₀,
        profileDensity profile epsilon z := hmono
    _ ≤ epsilon ^ 2 * isolatedGaussianMassConstant c rho *
        ∑' r : profile.roots, Real.exp (-(r : ℝ) ^ 2 / 4) := hlarge

/-- The shared-radius complement has a genuine ambient likelihood bound.  The
same `sigma` as the root-union estimate appears in the set itself, so later
partition arguments do not need to reconcile separate existential witnesses. -/
theorem exists_sharedProfileComplement_mass_bound
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ c rho sigma epsilon₀ gap : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧ 0 < sigma ∧ sigma ≤ rho ∧
      0 < epsilon₀ ∧ 0 < gap ∧
      (∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ epsilon₀ →
        ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume ≤
          epsilon ^ 2 * isolatedGaussianMassConstant c rho *
            ∑' r : profile.roots, Real.exp (-(r : ℝ) ^ 2 / 4)) ∧
      (∀ {epsilon : ℝ}, 0 < epsilon →
        ∫ z in (strictProfileTubeUnion profile sigma)ᶜ,
          profileDensity profile epsilon z ∂volume ≤
          Real.exp (-(gap / (2 * epsilon ^ 2))) *
            ∫ z : ℝ × ℝ, gaussianPrior z ∂volume) := by
  rcases exists_sharedProfileTube_allocation profile with
    ⟨c, rho, sigma, epsilon₀, gap, hc, hrho, hrho_quarter, hsigma, hsigma_rho,
      hepsilon₀, hgap, hroot_mass, henergy⟩
  refine ⟨c, rho, sigma, epsilon₀, gap, hc, hrho, hrho_quarter, hsigma,
    hsigma_rho, hepsilon₀, hgap, hroot_mass, ?_⟩
  intro epsilon hepsilon
  let remainder : Set (ℝ × ℝ) := (strictProfileTubeUnion profile sigma)ᶜ
  let factor : ℝ := Real.exp (-(gap / (2 * epsilon ^ 2)))
  have hrem_measurable : MeasurableSet remainder := by
    dsimp [remainder]
    exact (measurableSet_strictProfileTubeUnion profile sigma).compl
  have hmajorant_integrable : Integrable (fun z : ℝ × ℝ => factor * gaussianPrior z) volume :=
    integrable_gaussianPrior.const_mul factor
  have hmajorant_nonneg : 0 ≤ᵐ[volume] fun z : ℝ × ℝ => factor * gaussianPrior z := by
    filter_upwards with z
    exact mul_nonneg (Real.exp_nonneg _) (gaussianPrior_nonneg z)
  have hpointwise : ∀ z ∈ remainder,
      profileDensity profile epsilon z ≤ factor * gaussianPrior z := by
    intro z hz
    have henergy_gap : gap ≤ profile.energy z := henergy z hz
    have hdenom : 0 < 2 * epsilon ^ 2 := by positivity
    have hexponent : gap / (2 * epsilon ^ 2) ≤ profile.energy z / (2 * epsilon ^ 2) :=
      (div_le_div_iff_of_pos_right hdenom).2 henergy_gap
    have hlikelihood : profileLikelihood profile epsilon z ≤ factor := by
      dsimp [factor]
      exact profileLikelihood_le_of_exponent_lower hexponent
    unfold profileDensity
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hlikelihood (gaussianPrior_nonneg z))
  have hset :
      ∫ z in remainder, profileDensity profile epsilon z ∂volume ≤
        ∫ z in remainder, factor * gaussianPrior z ∂volume := by
    refine MeasureTheory.setIntegral_mono_on
      (integrable_profileDensity profile epsilon).integrableOn
      hmajorant_integrable.integrableOn hrem_measurable hpointwise
  have hfull :
      ∫ z in remainder, factor * gaussianPrior z ∂volume ≤
        ∫ z : ℝ × ℝ, factor * gaussianPrior z ∂volume :=
    MeasureTheory.setIntegral_le_integral hmajorant_integrable hmajorant_nonneg
  change ∫ z in remainder, profileDensity profile epsilon z ∂volume ≤
    factor * ∫ z : ℝ × ℝ, gaussianPrior z ∂volume
  calc
    ∫ z in remainder, profileDensity profile epsilon z ∂volume ≤
        ∫ z in remainder, factor * gaussianPrior z ∂volume := hset
    _ ≤ ∫ z : ℝ × ℝ, factor * gaussianPrior z ∂volume := hfull
    _ = factor * ∫ z : ℝ × ℝ, gaussianPrior z ∂volume := by
      rw [integral_const_mul]

end

end VPSP.P2ProfileSharedAllocation

#print axioms VPSP.P2ProfileSharedAllocation.energy_lower_bound_outside_sharedProfileTubeUnion
#print axioms VPSP.P2ProfileSharedAllocation.exists_sharedProfileTube_allocation
#print axioms VPSP.P2ProfileSharedAllocation.exists_sharedProfileComplement_mass_bound
