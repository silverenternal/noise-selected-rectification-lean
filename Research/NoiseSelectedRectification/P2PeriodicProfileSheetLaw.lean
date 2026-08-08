import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian
import Research.NoiseSelectedRectification.P2PeriodicCleanFibreRescaling

/-!
# Actual sheet law for a periodic simple-root profile

This module turns the P1 profile family into a genuine finite-noise density
and proves the selected-sheet rescaling identities used by P2.  It does not
discard the profile-dependent `g(s)` term or use a branch-labelled proxy.
The remaining global allocation estimate is recorded separately in the
human proof, where compactness and the countable Gaussian tail are audited.
-/

namespace VPSP.P2PeriodicProfileSheetLaw

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.P2PeriodicCleanFibreRescaling

noncomputable section

/-- The unnormalised standard Gaussian prior used by the actual profile
posterior.  The conventional constant is immaterial after normalization. -/
def profileGaussianPrior (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2)

def profileLikelihood (profile : PeriodicSimpleRootProfile) (epsilon : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(profile.energy x) / (2 * epsilon ^ 2))

/-- The genuine finite-noise ambient density for a profile. -/
def profilePosteriorDensity (profile : PeriodicSimpleRootProfile) (epsilon : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  profileGaussianPrior x * profileLikelihood profile epsilon x

theorem energy_nonneg (profile : PeriodicSimpleRootProfile) (x : ℝ × ℝ) :
    0 ≤ profile.energy x := by
  unfold PeriodicSimpleRootProfile.energy
  positivity

theorem profileLikelihood_nonneg (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (x : ℝ × ℝ) : 0 ≤ profileLikelihood profile epsilon x :=
  Real.exp_nonneg _

theorem profileLikelihood_le_one (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (x : ℝ × ℝ) : profileLikelihood profile epsilon x ≤ 1 := by
  unfold profileLikelihood
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (energy_nonneg profile x)) (by positivity)

theorem profileGaussianPrior_nonneg (x : ℝ × ℝ) : 0 ≤ profileGaussianPrior x :=
  Real.exp_nonneg _

theorem profileGaussianPrior_pos (x : ℝ × ℝ) : 0 < profileGaussianPrior x :=
  Real.exp_pos _

theorem profilePosteriorDensity_nonneg (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (x : ℝ × ℝ) : 0 ≤ profilePosteriorDensity profile epsilon x :=
  mul_nonneg (profileGaussianPrior_nonneg x) (profileLikelihood_nonneg profile epsilon x)

theorem profilePosteriorDensity_pos (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (x : ℝ × ℝ) : 0 < profilePosteriorDensity profile epsilon x :=
  mul_pos (profileGaussianPrior_pos x) (Real.exp_pos _)

theorem profilePosteriorDensity_le_prior (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (x : ℝ × ℝ) :
    profilePosteriorDensity profile epsilon x ≤ profileGaussianPrior x := by
  unfold profilePosteriorDensity
  exact mul_le_of_le_one_right (profileGaussianPrior_nonneg x)
    (profileLikelihood_le_one profile epsilon x)

theorem continuous_profilePosteriorDensity (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : Continuous (profilePosteriorDensity profile epsilon) := by
  have hg : Continuous profile.g := profile.contDiff_three.continuous
  unfold profilePosteriorDensity profileGaussianPrior profileLikelihood
    PeriodicSimpleRootProfile.energy PeriodicSimpleRootProfile.forward
  fun_prop

theorem integrable_profileGaussianPrior : Integrable profileGaussianPrior volume := by
  have hfactor : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hproduct : Integrable (fun x : ℝ × ℝ =>
      Real.exp (-(1 / 2 : ℝ) * x.1 ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * x.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact hfactor.mul_prod hfactor
  refine hproduct.congr ?_
  filter_upwards with x
  unfold profileGaussianPrior
  rw [← Real.exp_add]
  congr 1
  ring

theorem integrable_profilePosteriorDensity (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : Integrable (profilePosteriorDensity profile epsilon) volume := by
  refine integrable_profileGaussianPrior.mono'
    (continuous_profilePosteriorDensity profile epsilon).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (profilePosteriorDensity_nonneg profile epsilon x)]
  exact profilePosteriorDensity_le_prior profile epsilon x

/-- The evidence is defined from the same density that is later normalized. -/
def profileEvidence (profile : PeriodicSimpleRootProfile) (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, profilePosteriorDensity profile epsilon x ∂volume

theorem profileEvidence_pos (profile : PeriodicSimpleRootProfile) (epsilon : ℝ) :
    0 < profileEvidence profile epsilon := by
  unfold profileEvidence
  exact integral_pos_of_integrable_nonneg_nonzero
    (continuous_profilePosteriorDensity profile epsilon)
    (integrable_profilePosteriorDensity profile epsilon)
    (fun x => profilePosteriorDensity_nonneg profile epsilon x)
    (profilePosteriorDensity_pos profile epsilon (0, 0)).ne'

/-- The physical selected sheet tube; no branch label is introduced. -/
def profileSheetTube : Set (ℝ × ℝ) := {x | |x.2| ≤ 1 / 2}

def profileSheetRescaledWindow (epsilon : ℝ) : Set (ℝ × ℝ) :=
  {p | |epsilon * p.2| ≤ 1 / 2}

def profileSheetRescaledDensity (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (profileSheetRescaledWindow epsilon).indicator
    (fun q => profilePosteriorDensity profile epsilon (q.1, epsilon * q.2)) p

def profileSheetRescaledLimitDensity (profile : PeriodicSimpleRootProfile)
    (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2) / 2) *
    Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2)

def profileSheetRescaledMajorant (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) *
    Real.exp (-(1 / 8 : ℝ) * p.2 ^ 2)

theorem integrable_profileSheetRescaledMajorant :
    Integrable profileSheetRescaledMajorant volume := by
  unfold profileSheetRescaledMajorant
  have hs : Integrable (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hu : Integrable (fun u : ℝ => Real.exp (-(1 / 8 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  rw [Measure.volume_eq_prod]
  exact hs.mul_prod hu

theorem profile_energy_sheet_rescaled (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (p : ℝ × ℝ) :
    profile.energy (p.1, epsilon * p.2) = epsilon ^ 2 * p.2 ^ 2 *
      (profile.g p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2) := by
  simpa [sheetRescaling] using energy_sheetRescaling profile epsilon p.1 p.2

theorem profilePosteriorDensity_sheet_rescaled_eq_raw
    (profile : PeriodicSimpleRootProfile) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : ℝ × ℝ) :
    profilePosteriorDensity profile epsilon (p.1, epsilon * p.2) =
      Real.exp (-(p.1 ^ 2 + (epsilon * p.2) ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 *
          (profile.g p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2)) / 2) := by
  unfold profilePosteriorDensity profileGaussianPrior profileLikelihood
  rw [profile_energy_sheet_rescaled]
  congr 2
  field_simp [ne_of_gt hepsilon]

theorem measurableSet_profileSheetRescaledWindow (epsilon : ℝ) :
    MeasurableSet (profileSheetRescaledWindow epsilon) := by
  have hlinear : Measurable (fun p : ℝ × ℝ => epsilon * p.2) := by fun_prop
  change MeasurableSet ((fun p : ℝ × ℝ => |epsilon * p.2|) ⁻¹' Iic (1 / 2))
  exact hlinear.abs measurableSet_Iic

theorem profileSheetRescaledDensity_nonneg (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (p : ℝ × ℝ) : 0 ≤ profileSheetRescaledDensity profile epsilon p := by
  unfold profileSheetRescaledDensity
  by_cases hp : p ∈ profileSheetRescaledWindow epsilon
  · rw [Set.indicator_of_mem hp]
    exact profilePosteriorDensity_nonneg profile epsilon _
  · rw [Set.indicator_of_notMem hp]

theorem profileSheetRescaledDensity_le_majorant (profile : PeriodicSimpleRootProfile)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    profileSheetRescaledDensity profile epsilon p ≤ profileSheetRescaledMajorant p := by
  by_cases hp : p ∈ profileSheetRescaledWindow epsilon
  · unfold profileSheetRescaledDensity
    rw [Set.indicator_of_mem hp]
    have hprior : profileGaussianPrior (p.1, epsilon * p.2) ≤
        Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) := by
      unfold profileGaussianPrior
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (epsilon * p.2)]
    have hnormal := rescaled_sheet_exponent_lower_bound profile (s := p.1) hepsilon hp
    have hlikelihood : profileLikelihood profile epsilon (p.1, epsilon * p.2) ≤
        Real.exp (-(1 / 8 : ℝ) * p.2 ^ 2) := by
      unfold profileLikelihood
      apply Real.exp_le_exp.mpr
      have hnormal' : p.2 ^ 2 / 8 ≤
          profile.energy (p.1, epsilon * p.2) / (2 * epsilon ^ 2) := by
        simpa only [sheetRescaling] using hnormal
      have hneg := neg_le_neg hnormal'
      calc
        -profile.energy (p.1, epsilon * p.2) / (2 * epsilon ^ 2) =
            -(profile.energy (p.1, epsilon * p.2) / (2 * epsilon ^ 2)) := by ring
        _ ≤ -(p.2 ^ 2 / 8) := hneg
        _ = -(1 / 8 : ℝ) * p.2 ^ 2 := by ring
    unfold profilePosteriorDensity profileSheetRescaledMajorant
    exact mul_le_mul hprior hlikelihood
      (profileLikelihood_nonneg profile epsilon _) (Real.exp_nonneg _)
  · unfold profileSheetRescaledDensity
    rw [Set.indicator_of_notMem hp]
    exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

theorem profileSheetRescaledDensity_tendsto (profile : PeriodicSimpleRootProfile)
    (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => profileSheetRescaledDensity profile epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (profileSheetRescaledLimitDensity profile p)) := by
  have hwindow : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      p ∈ profileSheetRescaledWindow epsilon := by
    have hzero : Tendsto (fun epsilon : ℝ => epsilon * p.2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)).mul tendsto_const_nhds
    have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        |epsilon * p.2| < 1 / 2 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hzero)
        (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hsmall] with epsilon hepsilon
    exact le_of_lt hepsilon
  have hraw : Tendsto (fun epsilon : ℝ =>
      Real.exp (-(p.1 ^ 2 + (epsilon * p.2) ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 *
          (profile.g p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2)) / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (profileSheetRescaledLimitDensity profile p)) := by
    have hcont : ContinuousAt (fun epsilon : ℝ =>
        Real.exp (-(p.1 ^ 2 + (epsilon * p.2) ^ 2) / 2) *
          Real.exp (-(p.2 ^ 2 *
            (profile.g p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2)) / 2)) 0 := by fun_prop
    have hvalue : (Real.exp (-(p.1 ^ 2 + ((0 : ℝ) * p.2) ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 *
          (profile.g p.1 ^ 2 + ((0 : ℝ) * p.2 - 1) ^ 2)) / 2)) =
        profileSheetRescaledLimitDensity profile p := by
      unfold profileSheetRescaledLimitDensity
      ring_nf
    rw [← hvalue]
    exact hcont.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  apply Tendsto.congr' ?_ hraw
  filter_upwards [hwindow, self_mem_nhdsWithin] with epsilon hmem hepsilon
  unfold profileSheetRescaledDensity
  rw [Set.indicator_of_mem hmem,
    profilePosteriorDensity_sheet_rescaled_eq_raw profile hepsilon]

/-- DCT for the genuine sheet kernel, valid for every profile in the named
class. -/
theorem profileSheetRescaledDensity_integral_tendsto (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      profileSheetRescaledDensity profile epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence profileSheetRescaledMajorant
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        profilePosteriorDensity profile epsilon (p.1, epsilon * p.2)) volume := by
      exact ((continuous_profilePosteriorDensity profile epsilon).comp
        (by fun_prop)).aestronglyMeasurable
    exact hmeas.indicator (measurableSet_profileSheetRescaledWindow epsilon)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (profileSheetRescaledDensity_nonneg profile epsilon p)]
      exact profileSheetRescaledDensity_le_majorant profile hepsilon p
  · exact integrable_profileSheetRescaledMajorant
  · exact Filter.Eventually.of_forall fun p => profileSheetRescaledDensity_tendsto profile p

/-- The physical normal-coordinate map used in the actual change of
variables.  It is independent of a root enumeration and its determinant is
kept explicit. -/
def profileSheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  sheetRescaling epsilon p

def profileSheetRescalingDerivative (epsilon : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 0; 0, epsilon]).toContinuousLinearMap

theorem hasFDerivAt_profileSheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (profileSheetRescaling epsilon)
      (profileSheetRescalingDerivative epsilon) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => epsilon * q.2)
      (epsilon • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using hsnd.const_mul epsilon
  unfold profileSheetRescaling profileSheetRescalingDerivative sheetRescaling
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp [smul_eq_mul]

theorem profileSheetRescalingDerivative_det (epsilon : ℝ) :
    (profileSheetRescalingDerivative epsilon).det = epsilon := by
  unfold profileSheetRescalingDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem profileSheetRescaling_bijective {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    Function.Bijective (profileSheetRescaling epsilon) := by
  constructor
  · intro p q hpq
    have hfst : p.1 = q.1 := by
      simpa [profileSheetRescaling, sheetRescaling] using congrArg Prod.fst hpq
    have hsnd : epsilon * p.2 = epsilon * q.2 := by
      simpa [profileSheetRescaling, sheetRescaling] using congrArg Prod.snd hpq
    exact Prod.ext hfst (mul_left_cancel₀ hepsilon hsnd)
  · intro x
    refine ⟨(x.1, x.2 / epsilon), ?_⟩
    apply Prod.ext
    · rfl
    · exact mul_div_cancel₀ x.2 hepsilon

theorem profileSheetRescaling_image_window {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    profileSheetRescaling epsilon '' profileSheetRescaledWindow epsilon = profileSheetTube := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change |epsilon * p.2| ≤ 1 / 2 at hp
    exact hp
  · intro hx
    refine ⟨(x.1, x.2 / epsilon), ?_, ?_⟩
    · change |epsilon * (x.2 / epsilon)| ≤ 1 / 2
      rw [mul_div_cancel₀ _ hepsilon]
      exact hx
    · apply Prod.ext
      · rfl
      · exact mul_div_cancel₀ x.2 hepsilon

/-- Exact COV for the selected physical sheet contribution of the real
profile density.  This is the source of the unique epsilon factor in the
evidence scale. -/
theorem profileSheetTube_integral_eq_epsilon_mul_rescaled
    (profile : PeriodicSimpleRootProfile) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in profileSheetTube, profilePosteriorDensity profile epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ, profileSheetRescaledDensity profile epsilon p ∂volume := by
  have hwindow_measurable : MeasurableSet (profileSheetRescaledWindow epsilon) :=
    measurableSet_profileSheetRescaledWindow epsilon
  have hchange := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (profileSheetRescaling epsilon) (fun _ => profileSheetRescalingDerivative epsilon)
    (profileSheetRescaledWindow epsilon) hwindow_measurable
    (fun p _ => (hasFDerivAt_profileSheetRescaling epsilon p).hasFDerivWithinAt)
    ((profileSheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (profilePosteriorDensity profile epsilon)
  rw [profileSheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in profileSheetTube, profilePosteriorDensity profile epsilon x ∂volume =
        ∫ p in profileSheetRescaledWindow epsilon,
          |(profileSheetRescalingDerivative epsilon).det| *
            profilePosteriorDensity profile epsilon (profileSheetRescaling epsilon p) ∂volume := hchange
    _ = ∫ p in profileSheetRescaledWindow epsilon,
          epsilon * profilePosteriorDensity profile epsilon (p.1, epsilon * p.2) ∂volume := by
      apply setIntegral_congr_fun hwindow_measurable
      intro p _
      rw [profileSheetRescalingDerivative_det, abs_of_pos hepsilon]
      rfl
    _ = epsilon * ∫ p in profileSheetRescaledWindow epsilon,
          profilePosteriorDensity profile epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ, profileSheetRescaledDensity profile epsilon p ∂volume := by
      congr 1
      unfold profileSheetRescaledDensity
      symm
      exact MeasureTheory.integral_indicator hwindow_measurable

/-- The selected sheet evidence has the exact first-order limit.  This is a
statement about the actual ambient density restricted to a literal physical
set, not an abstract normal-coordinate proxy. -/
theorem inv_mul_profileSheetTube_evidence_tendsto (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x in profileSheetTube, profilePosteriorDensity profile epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume)) := by
  have hsheet := profileSheetRescaledDensity_integral_tendsto profile
  apply Tendsto.congr' ?_ hsheet
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  rw [profileSheetTube_integral_eq_epsilon_mul_rescaled profile hepsilon_pos]
  symm
  calc
    epsilon⁻¹ *
        (epsilon * ∫ p : ℝ × ℝ, profileSheetRescaledDensity profile epsilon p ∂volume) =
        (epsilon⁻¹ * epsilon) *
          ∫ p : ℝ × ℝ, profileSheetRescaledDensity profile epsilon p ∂volume := by ring
    _ = ∫ p : ℝ × ℝ, profileSheetRescaledDensity profile epsilon p ∂volume := by
      rw [inv_mul_cancel₀ (ne_of_gt hepsilon_pos), one_mul]

/-- A bounded ambient observable in the sheet's physical normal variables. -/
def profileAmbientObservableRescaledDensity (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  test (p.1, epsilon * p.2) * profileSheetRescaledDensity profile epsilon p

def profileAmbientObservableLimitDensity (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  test (p.1, 0) * profileSheetRescaledLimitDensity profile p

theorem profileSheetRescaledLimitDensity_nonneg (profile : PeriodicSimpleRootProfile)
    (p : ℝ × ℝ) : 0 ≤ profileSheetRescaledLimitDensity profile p :=
  mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

theorem profileSheetRescaledLimitDensity_le_majorant (profile : PeriodicSimpleRootProfile)
    (p : ℝ × ℝ) :
    profileSheetRescaledLimitDensity profile p ≤ profileSheetRescaledMajorant p := by
  have hnormal : Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2) ≤
      Real.exp (-(1 / 8 : ℝ) * p.2 ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (profile.g p.1), sq_nonneg p.2]
  unfold profileSheetRescaledLimitDensity profileSheetRescaledMajorant
  have hfirst : Real.exp (-(p.1 ^ 2) / 2) =
      Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) := by
    congr 1
    ring
  rw [hfirst]
  exact mul_le_mul_of_nonneg_left hnormal (Real.exp_nonneg _)

theorem integrable_profileAmbientObservableRescaledDensity
    (profile : PeriodicSimpleRootProfile) {epsilon bound : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (profileAmbientObservableRescaledDensity profile test epsilon) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have htest : Continuous (fun p : ℝ × ℝ => test (p.1, epsilon * p.2)) := by
    apply hcontinuous.comp
    fun_prop
  have hmeas : AEStronglyMeasurable
      (profileAmbientObservableRescaledDensity profile test epsilon) volume := by
    unfold profileAmbientObservableRescaledDensity
    exact (htest.aestronglyMeasurable.mul
      (((continuous_profilePosteriorDensity profile epsilon).comp (by fun_prop)).aestronglyMeasurable.indicator
        (measurableSet_profileSheetRescaledWindow epsilon)))
  refine (integrable_profileSheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold profileAmbientObservableRescaledDensity
  rw [norm_mul, Real.norm_of_nonneg
    (profileSheetRescaledDensity_nonneg profile epsilon p)]
  exact mul_le_mul (hbound (p.1, epsilon * p.2))
    (profileSheetRescaledDensity_le_majorant profile hepsilon p)
    (profileSheetRescaledDensity_nonneg profile epsilon p) hbound_nonneg

theorem integrable_profileAmbientObservableLimitDensity
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (profileAmbientObservableLimitDensity profile test) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (profileAmbientObservableLimitDensity profile test) volume := by
    unfold profileAmbientObservableLimitDensity
    have hcoordinate : Continuous (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) := by fun_prop
    have hlimit : Continuous (profileSheetRescaledLimitDensity profile) := by
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      unfold profileSheetRescaledLimitDensity
      fun_prop
    exact ((hcontinuous.comp hcoordinate).mul
      hlimit).aestronglyMeasurable
  refine (integrable_profileSheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold profileAmbientObservableLimitDensity
  rw [norm_mul, Real.norm_of_nonneg (profileSheetRescaledLimitDensity_nonneg profile p)]
  exact mul_le_mul (hbound (p.1, 0))
    (profileSheetRescaledLimitDensity_le_majorant profile p)
    (profileSheetRescaledLimitDensity_nonneg profile p) hbound_nonneg

/-- DCT with the epsilon-dependent physical observable retained. -/
theorem profileAmbientObservableRescaledDensity_integral_tendsto
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      profileAmbientObservableRescaledDensity profile test epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume)) := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => bound * profileSheetRescaledMajorant p)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_profileAmbientObservableRescaledDensity profile hepsilon
      test hcontinuous hbound).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      unfold profileAmbientObservableRescaledDensity
      rw [norm_mul, Real.norm_of_nonneg
        (profileSheetRescaledDensity_nonneg profile epsilon p)]
      exact mul_le_mul (hbound (p.1, epsilon * p.2))
        (profileSheetRescaledDensity_le_majorant profile hepsilon p)
        (profileSheetRescaledDensity_nonneg profile epsilon p) hbound_nonneg
  · exact integrable_profileSheetRescaledMajorant.const_mul bound
  · exact Filter.Eventually.of_forall fun p => by
      have htest : Tendsto (fun epsilon : ℝ => test (p.1, epsilon * p.2))
          (𝓝[>] (0 : ℝ)) (𝓝 (test (p.1, 0))) := by
        have hcoordinate : ContinuousAt (fun epsilon : ℝ => (p.1, epsilon * p.2)) 0 := by fun_prop
        convert (hcontinuous.continuousAt.comp hcoordinate).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left) using 1 <;>
          simp [Function.comp_def]
      simpa [profileAmbientObservableRescaledDensity,
        profileAmbientObservableLimitDensity] using
        htest.mul (profileSheetRescaledDensity_tendsto profile p)

theorem profileSheetTube_ambientObservable_integral_eq_epsilon_mul_rescaled
    (profile : PeriodicSimpleRootProfile) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) :
    (∫ x in profileSheetTube, test x * profilePosteriorDensity profile epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        profileAmbientObservableRescaledDensity profile test epsilon p ∂volume := by
  have hwindow_measurable : MeasurableSet (profileSheetRescaledWindow epsilon) :=
    measurableSet_profileSheetRescaledWindow epsilon
  have hchange := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (profileSheetRescaling epsilon) (fun _ => profileSheetRescalingDerivative epsilon)
    (profileSheetRescaledWindow epsilon) hwindow_measurable
    (fun p _ => (hasFDerivAt_profileSheetRescaling epsilon p).hasFDerivWithinAt)
    ((profileSheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (fun x => test x * profilePosteriorDensity profile epsilon x)
  rw [profileSheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in profileSheetTube, test x * profilePosteriorDensity profile epsilon x ∂volume =
      ∫ p in profileSheetRescaledWindow epsilon,
        |(profileSheetRescalingDerivative epsilon).det| *
          (test (profileSheetRescaling epsilon p) *
            profilePosteriorDensity profile epsilon (profileSheetRescaling epsilon p)) ∂volume := hchange
    _ = ∫ p in profileSheetRescaledWindow epsilon,
        epsilon * (test (p.1, epsilon * p.2) *
          profilePosteriorDensity profile epsilon (p.1, epsilon * p.2)) ∂volume := by
      apply setIntegral_congr_fun hwindow_measurable
      intro p _
      rw [profileSheetRescalingDerivative_det, abs_of_pos hepsilon]
      rfl
    _ = epsilon * ∫ p in profileSheetRescaledWindow epsilon,
        test (p.1, epsilon * p.2) *
          profilePosteriorDensity profile epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ,
        profileAmbientObservableRescaledDensity profile test epsilon p ∂volume := by
      congr 1
      unfold profileAmbientObservableRescaledDensity profileSheetRescaledDensity
      rw [← MeasureTheory.integral_indicator hwindow_measurable]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ profileSheetRescaledWindow epsilon
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]

theorem inv_mul_profileSheetTube_ambientObservable_numerator_tendsto
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x in profileSheetTube, test x * profilePosteriorDensity profile epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume)) := by
  have hsheet := profileAmbientObservableRescaledDensity_integral_tendsto
    profile test hcontinuous bound hbound
  apply Tendsto.congr' ?_ hsheet
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  rw [profileSheetTube_ambientObservable_integral_eq_epsilon_mul_rescaled
    profile hepsilon_pos test]
  symm
  calc
    epsilon⁻¹ * (epsilon * ∫ p : ℝ × ℝ,
        profileAmbientObservableRescaledDensity profile test epsilon p ∂volume) =
        (epsilon⁻¹ * epsilon) * ∫ p : ℝ × ℝ,
          profileAmbientObservableRescaledDensity profile test epsilon p ∂volume := by ring
    _ = ∫ p : ℝ × ℝ,
        profileAmbientObservableRescaledDensity profile test epsilon p ∂volume := by
      rw [inv_mul_cancel₀ (ne_of_gt hepsilon_pos), one_mul]

/-- The actual normalized finite-noise density; it uses the global evidence,
not the selected-sheet evidence. -/
def profilePosteriorWeight (profile : PeriodicSimpleRootProfile) (epsilon : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  profilePosteriorDensity profile epsilon x / profileEvidence profile epsilon

theorem profilePosteriorWeight_nonneg (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (x : ℝ × ℝ) : 0 ≤ profilePosteriorWeight profile epsilon x :=
  div_nonneg (profilePosteriorDensity_nonneg profile epsilon x)
    (profileEvidence_pos profile epsilon).le

theorem integrable_profilePosteriorWeight (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : Integrable (profilePosteriorWeight profile epsilon) volume := by
  unfold profilePosteriorWeight
  exact (integrable_profilePosteriorDensity profile epsilon).div_const _

theorem integral_profilePosteriorWeight_eq_one (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : ∫ x : ℝ × ℝ, profilePosteriorWeight profile epsilon x ∂volume = 1 := by
  unfold profilePosteriorWeight profileEvidence
  rw [integral_div]
  exact div_self (profileEvidence_pos profile epsilon).ne'

/-- The probability measure whose bounded-Lipschitz limit is proved in the
human P2 theorem. -/
def profilePosteriorMeasure (profile : PeriodicSimpleRootProfile) (epsilon : ℝ) :
    Measure (ℝ × ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (profilePosteriorWeight profile epsilon x))

theorem profilePosteriorMeasure_univ (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : profilePosteriorMeasure profile epsilon Set.univ = 1 := by
  unfold profilePosteriorMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_profilePosteriorWeight profile epsilon)
      (Filter.Eventually.of_forall (profilePosteriorWeight_nonneg profile epsilon)),
    integral_profilePosteriorWeight_eq_one]
  norm_num

theorem profilePosteriorMeasure_isProbability (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : IsProbabilityMeasure (profilePosteriorMeasure profile epsilon) :=
  ⟨profilePosteriorMeasure_univ profile epsilon⟩

end

end VPSP.P2PeriodicProfileSheetLaw

#print axioms VPSP.P2PeriodicProfileSheetLaw.profileSheetRescaledDensity_integral_tendsto
