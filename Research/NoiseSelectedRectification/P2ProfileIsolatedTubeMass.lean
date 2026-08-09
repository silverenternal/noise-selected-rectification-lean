import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass
import Research.NoiseSelectedRectification.P2ProfileRootCountability
import Research.NoiseSelectedRectification.P2ProfileIsolatedChangeOfVariables

/-!
# Root-uniform physical isolated-tube mass

This module turns the literal pointwise profile majorant into the exact
per-root `epsilon^2 exp(-r^2/4)` mass scale. It uses a closed coordinate box
only as an integration envelope for the strict physical root tube; the latter
remains the literal allocation object.
-/

namespace VPSP.P2ProfileIsolatedTubeMass

open MeasureTheory Set
open VPSP.P1TwoNormalGaussianMass
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileIsolatedRescaling
open VPSP.P2ProfileIsolatedChangeOfVariables
open VPSP.P2StrictProfileTubeGeometry
open VPSP.P2ProfileRootCountability

noncomputable section

/-- Closed normal-coordinate envelope for the strict root tube. -/
def isolatedCoordinateBox (rho epsilon : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(rho / epsilon)) (rho / epsilon) ×ˢ Icc (-(rho / epsilon)) (rho / epsilon)

/-- Root-independent Gaussian factor of the isolated density majorant. -/
def isolatedCommonGaussian (c rho : ℝ) : ℝ × ℝ → ℝ :=
  twoNormalGaussianProfile ((1 - rho) ^ 2 * c ^ 2 / 4) ((1 - rho) ^ 2 / 4)

/-- The common finite two-normal mass left after the physical root weight has
been factored out. -/
def isolatedGaussianMassConstant (c rho : ℝ) : ℝ :=
  Real.sqrt (Real.pi / ((1 - rho) ^ 2 * c ^ 2 / 4)) *
    Real.sqrt (Real.pi / ((1 - rho) ^ 2 / 4))

theorem isolatedDensityMajorant_eq_root_mul_common (c rho r : ℝ) (q : ℝ × ℝ) :
    isolatedDensityMajorant c rho r q =
      Real.exp (-r ^ 2 / 4) * isolatedCommonGaussian c rho q := by
  unfold isolatedDensityMajorant isolatedCommonGaussian twoNormalGaussianProfile
  ring_nf

theorem integrable_isolatedCommonGaussian {c rho : ℝ}
    (hc : 0 < c) (hrho : rho ≤ 1 / 4) :
    Integrable (isolatedCommonGaussian c rho) volume := by
  have hone_rho : 0 < 1 - rho := by linarith
  change Integrable
    (twoNormalGaussianProfile ((1 - rho) ^ 2 * c ^ 2 / 4) ((1 - rho) ^ 2 / 4)) volume
  apply integrable_twoNormalGaussianProfile <;> positivity

theorem measurableSet_isolatedCoordinateBox (rho epsilon : ℝ) :
    MeasurableSet (isolatedCoordinateBox rho epsilon) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem isCompact_isolatedCoordinateBox (rho epsilon : ℝ) :
    IsCompact (isolatedCoordinateBox rho epsilon) :=
  isCompact_Icc.prod isCompact_Icc

/-- The affine root-centred rescaling is continuous independently of the
noise level.  Keeping this fact named avoids treating a compact image as
measurable by an implicit coordinate convention. -/
theorem continuous_isolatedRescaling (r epsilon : ℝ) :
    Continuous (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  exact (hasFDerivAt_isolatedRescaling r epsilon q).continuousAt

/-- Every point of the closed rescaled envelope satisfies the literal normal
window conditions required by the density majorant. -/
theorem isolatedCoordinateBox_mem_normalWindow {rho epsilon : ℝ}
    (hepsilon : 0 < epsilon) {q : ℝ × ℝ} (hq : q ∈ isolatedCoordinateBox rho epsilon) :
    |epsilon * q.1| ≤ rho ∧ |epsilon * q.2| ≤ rho := by
  rcases hq with ⟨hq₁, hq₂⟩
  constructor <;> apply abs_le.mpr <;> constructor
  · have h := mul_le_mul_of_nonneg_left hq₁.1 hepsilon.le
    simpa [mul_neg, mul_div_cancel₀ _ (ne_of_gt hepsilon)] using h
  · have h := mul_le_mul_of_nonneg_left hq₁.2 hepsilon.le
    simpa [mul_div_cancel₀ _ (ne_of_gt hepsilon)] using h
  · have h := mul_le_mul_of_nonneg_left hq₂.1 hepsilon.le
    simpa [mul_neg, mul_div_cancel₀ _ (ne_of_gt hepsilon)] using h
  · have h := mul_le_mul_of_nonneg_left hq₂.2 hepsilon.le
    simpa [mul_div_cancel₀ _ (ne_of_gt hepsilon)] using h

/-- The strict physical tube is contained in the affine image of its closed
coordinate envelope. This only enlarges a set for an upper integral bound;
it does not alter the literal allocation used elsewhere. -/
theorem strictProfileRootTube_subset_image_isolatedCoordinateBox
    (r : ℝ) {rho epsilon : ℝ} (hepsilon : 0 < epsilon) :
    strictProfileRootTube r rho ⊆
      (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) ''
        isolatedCoordinateBox rho epsilon := by
  intro z hz
  have hx : -rho < z.1 - r ∧ z.1 - r < rho := abs_lt.mp hz.1
  have hy : -rho < z.2 - 1 ∧ z.2 - 1 < rho := abs_lt.mp hz.2
  refine ⟨((z.1 - r) / epsilon, (z.2 - 1) / epsilon), ?_, ?_⟩
  · constructor <;> rw [mem_Icc] <;> constructor
    · rw [← neg_div]
      exact (div_le_div_iff₀ hepsilon hepsilon).mpr
        (mul_le_mul_of_nonneg_right hx.1.le hepsilon.le)
    · exact (div_le_div_iff₀ hepsilon hepsilon).mpr
        (mul_le_mul_of_nonneg_right hx.2.le hepsilon.le)
    · rw [← neg_div]
      exact (div_le_div_iff₀ hepsilon hepsilon).mpr
        (mul_le_mul_of_nonneg_right hy.1.le hepsilon.le)
    · exact (div_le_div_iff₀ hepsilon hepsilon).mpr
        (mul_le_mul_of_nonneg_right hy.2.le hepsilon.le)
  · apply Prod.ext <;> simp [isolatedRescaling, isolatedTubeCoordinate,
      mul_div_cancel₀ _ (ne_of_gt hepsilon)]

/-- The exact local change of variables and the actual density majorant give
a real image-integral upper bound on any compact coordinate set.  This is the
reusable bridge before choosing the root box; all tube membership constraints
remain explicit hypotheses. -/
theorem image_isolatedDensity_le_epsilon_sq_majorant
    (profile : UniformlySeparatedSimpleRootProfile)
    {c rho epsilon epsilon₀ r : ℝ}
    (hc : 0 < c) (hrho : rho ≤ 1 / 4)
    (hroot : r ∈ profile.roots) (hepsilon : 0 < epsilon) (heps : epsilon ≤ epsilon₀)
    (hmajorant : ∀ ⦃r : ℝ⦄, r ∈ profile.roots → ∀ {epsilon u v : ℝ},
      0 < epsilon → epsilon ≤ epsilon₀ → |epsilon * u| ≤ rho → |epsilon * v| ≤ rho →
      profileDensity profile epsilon (isolatedRescaling r epsilon u v) ≤
        isolatedDensityMajorant c rho r (u, v))
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (hcompact : IsCompact s)
    (htube : ∀ q ∈ s, |epsilon * q.1| ≤ rho ∧ |epsilon * q.2| ≤ rho) :
    ∫ x in (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) '' s,
        profileDensity profile epsilon x ∂volume ≤
      epsilon ^ 2 * ∫ q in s, isolatedDensityMajorant c rho r q ∂volume := by
  have hcoordinate_continuous : Continuous (fun q : ℝ × ℝ =>
      profileDensity profile epsilon (isolatedRescaling r epsilon q.1 q.2)) := by
    exact (continuous_profileDensity profile epsilon).comp
      (continuous_isolatedRescaling r epsilon)
  have hcoordinate_integrable : IntegrableOn (fun q : ℝ × ℝ =>
      profileDensity profile epsilon (isolatedRescaling r epsilon q.1 q.2)) s volume :=
    hcoordinate_continuous.continuousOn.integrableOn_compact hcompact
  have hmajorant_integrable : Integrable (isolatedDensityMajorant c rho r) volume := by
    rw [show isolatedDensityMajorant c rho r =
        fun q => Real.exp (-r ^ 2 / 4) * isolatedCommonGaussian c rho q by
      funext q
      exact isolatedDensityMajorant_eq_root_mul_common c rho r q]
    exact (integrable_isolatedCommonGaussian hc hrho).const_mul _
  have hpointwise : ∀ q ∈ s,
      profileDensity profile epsilon (isolatedRescaling r epsilon q.1 q.2) ≤
        isolatedDensityMajorant c rho r q := by
    intro q hq
    exact hmajorant hroot hepsilon heps (htube q hq).1 (htube q hq).2
  have hintegral :
      ∫ q in s, profileDensity profile epsilon (isolatedRescaling r epsilon q.1 q.2) ∂volume ≤
        ∫ q in s, isolatedDensityMajorant c rho r q ∂volume := by
    exact setIntegral_mono_on hcoordinate_integrable hmajorant_integrable.integrableOn hs hpointwise
  calc
    ∫ x in (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) '' s,
        profileDensity profile epsilon x ∂volume =
      epsilon ^ 2 * ∫ q in s,
        profileDensity profile epsilon (isolatedRescaling r epsilon q.1 q.2) ∂volume :=
      integralOn_image_isolatedRescaling_eq r hepsilon s hs (profileDensity profile epsilon)
    _ ≤ epsilon ^ 2 * ∫ q in s, isolatedDensityMajorant c rho r q ∂volume :=
      mul_le_mul_of_nonneg_left hintegral (sq_nonneg _)

/-- The closed coordinate envelope has a completely explicit full-space
Gaussian mass.  This is the root-independent constant that will be summed
only after the literal physical packing theorem is invoked. -/
theorem integral_isolatedDensityMajorant (c rho r : ℝ) :
    ∫ q : ℝ × ℝ, isolatedDensityMajorant c rho r q ∂volume =
      Real.exp (-r ^ 2 / 4) * isolatedGaussianMassConstant c rho := by
  rw [show isolatedDensityMajorant c rho r =
      fun q => Real.exp (-r ^ 2 / 4) * isolatedCommonGaussian c rho q by
    funext q
    exact isolatedDensityMajorant_eq_root_mul_common c rho r q]
  rw [integral_const_mul]
  rw [show ∫ q : ℝ × ℝ, isolatedCommonGaussian c rho q ∂volume =
      isolatedGaussianMassConstant c rho by
    simpa [isolatedCommonGaussian, isolatedGaussianMassConstant] using
      (integral_twoNormalGaussianProfile ((1 - rho) ^ 2 * c ^ 2 / 4) ((1 - rho) ^ 2 / 4))]

/-- A literal root tube is dominated by the mass of its closed affine
coordinate envelope.  The statement does not replace the physical tube by
that envelope: it records the one-sided inclusion used in the integral. -/
theorem strictProfileRootTube_integral_le_image_integral
    (profile : UniformlySeparatedSimpleRootProfile) (r rho epsilon : ℝ)
    (hepsilon : 0 < epsilon) :
    ∫ z in strictProfileRootTube r rho, profileDensity profile epsilon z ∂volume ≤
      ∫ z in (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) ''
        isolatedCoordinateBox rho epsilon, profileDensity profile epsilon z ∂volume := by
  apply setIntegral_mono_set (integrable_profileDensity profile epsilon).integrableOn
  · filter_upwards with z
    exact profileDensity_nonneg profile epsilon z
  · exact Filter.Eventually.of_forall
      (strictProfileRootTube_subset_image_isolatedCoordinateBox r hepsilon)

/-- Actual per-root isolated-tube mass at the rank-two scale.  The factor
`epsilon^2` is obtained from the affine physical change of variables; the
only root-dependent term is `exp (-r^2/4)`.  No enumeration or synthetic
branch density is used. -/
theorem strictProfileRootTube_mass_le_rankTwoGaussian
    (profile : UniformlySeparatedSimpleRootProfile)
    {c rho sigma epsilon epsilon₀ r : ℝ}
    (hc : 0 < c) (hrho : rho ≤ 1 / 4)
    (hsigma_le : sigma ≤ rho)
    (hroot : r ∈ profile.roots) (hepsilon : 0 < epsilon) (heps : epsilon ≤ epsilon₀)
    (hmajorant : ∀ ⦃r : ℝ⦄, r ∈ profile.roots → ∀ {epsilon u v : ℝ},
      0 < epsilon → epsilon ≤ epsilon₀ → |epsilon * u| ≤ rho → |epsilon * v| ≤ rho →
      profileDensity profile epsilon (isolatedRescaling r epsilon u v) ≤
        isolatedDensityMajorant c rho r (u, v)) :
    ∫ z in strictProfileRootTube r sigma, profileDensity profile epsilon z ∂volume ≤
      epsilon ^ 2 * (Real.exp (-r ^ 2 / 4) * isolatedGaussianMassConstant c rho) := by
  let box := isolatedCoordinateBox sigma epsilon
  have hbox_measurable : MeasurableSet box := measurableSet_isolatedCoordinateBox sigma epsilon
  have hbox_compact : IsCompact box := isCompact_isolatedCoordinateBox sigma epsilon
  have hbox_window : ∀ q ∈ box, |epsilon * q.1| ≤ rho ∧ |epsilon * q.2| ≤ rho := by
    intro q hq
    rcases isolatedCoordinateBox_mem_normalWindow hepsilon hq with ⟨hq₁, hq₂⟩
    exact ⟨hq₁.trans hsigma_le, hq₂.trans hsigma_le⟩
  have himage := image_isolatedDensity_le_epsilon_sq_majorant profile hc hrho hroot hepsilon heps
    hmajorant box hbox_measurable hbox_compact hbox_window
  have hmajorant_integrable : Integrable (isolatedDensityMajorant c rho r) volume := by
    rw [show isolatedDensityMajorant c rho r =
        fun q => Real.exp (-r ^ 2 / 4) * isolatedCommonGaussian c rho q by
      funext q
      exact isolatedDensityMajorant_eq_root_mul_common c rho r q]
    exact (integrable_isolatedCommonGaussian hc hrho).const_mul _
  have hmajorant_nonneg : 0 ≤ᵐ[volume] isolatedDensityMajorant c rho r := by
    filter_upwards with q
    unfold isolatedDensityMajorant
    positivity
  have hbox_to_full :
      ∫ q in box, isolatedDensityMajorant c rho r q ∂volume ≤
        ∫ q : ℝ × ℝ, isolatedDensityMajorant c rho r q ∂volume :=
    setIntegral_le_integral hmajorant_integrable hmajorant_nonneg
  calc
    ∫ z in strictProfileRootTube r sigma, profileDensity profile epsilon z ∂volume ≤
        ∫ z in (fun q : ℝ × ℝ => isolatedRescaling r epsilon q.1 q.2) '' box,
          profileDensity profile epsilon z ∂volume :=
      strictProfileRootTube_integral_le_image_integral profile r sigma epsilon hepsilon
    _ ≤ epsilon ^ 2 * ∫ q in box, isolatedDensityMajorant c rho r q ∂volume := himage
    _ ≤ epsilon ^ 2 * ∫ q : ℝ × ℝ, isolatedDensityMajorant c rho r q ∂volume :=
      mul_le_mul_of_nonneg_left hbox_to_full (sq_nonneg _)
    _ = epsilon ^ 2 * (Real.exp (-r ^ 2 / 4) * isolatedGaussianMassConstant c rho) := by
      rw [integral_isolatedDensityMajorant]

/-- The profile's literal geometry and its actual density majorant can be
made compatible without a hidden atlas choice.  We retain the density window
`rho` and shrink only the physical tube radius to `sigma = min rho rho_phys`.
This preserves the majorant and inherits literal pairwise disjointness from
the F-side physical radius. -/
theorem exists_summable_literal_isolatedTube_mass
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ c rho sigma epsilon₀ : ℝ, 0 < c ∧ 0 < rho ∧ rho ≤ 1 / 4 ∧ 0 < sigma ∧
      sigma ≤ rho ∧ 0 < epsilon₀ ∧
      (∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ epsilon₀ →
        Summable (fun r : profile.roots =>
          ∫ z in strictProfileRootTube (r : ℝ) sigma, profileDensity profile epsilon z ∂volume)) ∧
      (∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ epsilon₀ →
        ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume ≤
          epsilon ^ 2 * isolatedGaussianMassConstant c rho *
            ∑' r : profile.roots, Real.exp (-(r : ℝ) ^ 2 / 4)) := by
  rcases exists_isolated_profileDensity_le_majorant profile with
    ⟨c, rho, epsilon₀, hc, hrho, hrho_quarter, hepsilon₀, hmajorant⟩
  rcases profile.exists_uniform_physical_geometry with
    ⟨separation, _cphys, rho_phys, _eta, hseparation, _hcphys, hrho_phys,
      _hrho_sep, _hrho_phys_quarter, _heta, hrootsep, _hcoercive, _hgap⟩
  let sigma : ℝ := min rho rho_phys
  have hsigma : 0 < sigma := by dsimp [sigma]; exact lt_min hrho hrho_phys
  have hsigma_rho : sigma ≤ rho := by dsimp [sigma]; exact min_le_left _ _
  have hsigma_phys : sigma ≤ rho_phys := by dsimp [sigma]; exact min_le_right _ _
  refine ⟨c, rho, sigma, epsilon₀, hc, hrho, hrho_quarter, hsigma, hsigma_rho, hepsilon₀,
    ?_, ?_⟩
  · intro epsilon hepsilon heps
    have hrootGaussian : Summable (fun r : profile.roots => Real.exp (-(r : ℝ) ^ 2 / 4)) :=
      summable_rootGaussian profile hseparation hrootsep
    have hscaled : Summable (fun r : profile.roots =>
        epsilon ^ 2 * isolatedGaussianMassConstant c rho * Real.exp (-(r : ℝ) ^ 2 / 4)) :=
      hrootGaussian.mul_left _
    apply hscaled.of_nonneg_of_le
    · intro r
      exact setIntegral_nonneg (measurableSet_strictProfileRootTube (r : ℝ) sigma)
        (fun z _ => profileDensity_nonneg profile epsilon z)
    · intro r
      have hmass := strictProfileRootTube_mass_le_rankTwoGaussian profile hc hrho_quarter hsigma_rho
        r.property hepsilon heps hmajorant
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmass
  · intro epsilon hepsilon heps
    letI : Countable profile.roots := root_set_countable profile
    let tube : profile.roots → Set (ℝ × ℝ) := fun r => strictProfileRootTube (r : ℝ) sigma
    have htube_measurable : ∀ r, MeasurableSet (tube r) := by
      intro r
      exact measurableSet_strictProfileRootTube (r : ℝ) sigma
    have htube_disjoint : Pairwise (Function.onFun Disjoint tube) := by
      intro r s hrs
      have hsubset_r : tube r ⊆ strictProfileRootTube (r : ℝ) rho_phys := by
        intro z hz
        exact ⟨hz.1.trans_le hsigma_phys, hz.2.trans_le hsigma_phys⟩
      have hsubset_s : tube s ⊆ strictProfileRootTube (s : ℝ) rho_phys := by
        intro z hz
        exact ⟨hz.1.trans_le hsigma_phys, hz.2.trans_le hsigma_phys⟩
      have hroots_ne : (r : ℝ) ≠ (s : ℝ) := fun h => hrs (Subtype.ext h)
      exact Disjoint.mono hsubset_r hsubset_s
        (strictProfileRootTube_disjoint_of_center_separation hseparation
          (hrootsep r.property s.property hroots_ne) _hrho_sep)
    have hsum : Summable (fun r : profile.roots =>
        ∫ z in tube r, profileDensity profile epsilon z ∂volume) := by
      have hrootGaussian : Summable (fun r : profile.roots => Real.exp (-(r : ℝ) ^ 2 / 4)) :=
        summable_rootGaussian profile hseparation hrootsep
      have hscaled : Summable (fun r : profile.roots =>
          epsilon ^ 2 * isolatedGaussianMassConstant c rho * Real.exp (-(r : ℝ) ^ 2 / 4)) :=
        hrootGaussian.mul_left _
      apply hscaled.of_nonneg_of_le
      · intro r
        exact setIntegral_nonneg (htube_measurable r)
          (fun z _ => profileDensity_nonneg profile epsilon z)
      · intro r
        have hmass := strictProfileRootTube_mass_le_rankTwoGaussian profile hc hrho_quarter hsigma_rho
          r.property hepsilon heps hmajorant
        simpa [tube, mul_assoc, mul_left_comm, mul_comm] using hmass
    have hscaled : Summable (fun r : profile.roots =>
        epsilon ^ 2 * isolatedGaussianMassConstant c rho * Real.exp (-(r : ℝ) ^ 2 / 4)) :=
      (summable_rootGaussian profile hseparation hrootsep).mul_left _
    have htermwise : ∀ r : profile.roots,
        (∫ z in tube r, profileDensity profile epsilon z ∂volume) ≤
          epsilon ^ 2 * isolatedGaussianMassConstant c rho * Real.exp (-(r : ℝ) ^ 2 / 4) := by
      intro r
      have hmass := strictProfileRootTube_mass_le_rankTwoGaussian profile hc hrho_quarter hsigma_rho
        r.property hepsilon heps hmajorant
      simpa [tube, mul_assoc, mul_left_comm, mul_comm] using hmass
    have htsum := hsum.tsum_le_tsum htermwise hscaled
    have hintegral : IntegrableOn (profileDensity profile epsilon) (⋃ r, tube r) volume :=
      (integrable_profileDensity profile epsilon).integrableOn
    have hiUnion := integral_iUnion htube_measurable htube_disjoint hintegral
    calc
      ∫ z in ⋃ r : profile.roots, strictProfileRootTube (r : ℝ) sigma,
          profileDensity profile epsilon z ∂volume =
        ∑' r : profile.roots, ∫ z in tube r, profileDensity profile epsilon z ∂volume := by
          simpa [tube] using hiUnion
      _ ≤ ∑' r : profile.roots,
          epsilon ^ 2 * isolatedGaussianMassConstant c rho * Real.exp (-(r : ℝ) ^ 2 / 4) := htsum
      _ = epsilon ^ 2 * isolatedGaussianMassConstant c rho *
          ∑' r : profile.roots, Real.exp (-(r : ℝ) ^ 2 / 4) := by
          rw [← tsum_mul_left]

end

end VPSP.P2ProfileIsolatedTubeMass

#print axioms VPSP.P2ProfileIsolatedTubeMass.image_isolatedDensity_le_epsilon_sq_majorant
#print axioms VPSP.P2ProfileIsolatedTubeMass.strictProfileRootTube_mass_le_rankTwoGaussian
#print axioms VPSP.P2ProfileIsolatedTubeMass.exists_summable_literal_isolatedTube_mass
