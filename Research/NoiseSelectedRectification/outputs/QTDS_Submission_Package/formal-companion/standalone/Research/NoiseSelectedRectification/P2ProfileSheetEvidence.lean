import Research.NoiseSelectedRectification.P2ProfileGaussianDensity
import Research.NoiseSelectedRectification.P2UniformlySeparatedSheetRescaling

/-!
# Nonperiodic selected-sheet rescaled density

This is the sheet counterpart of the isolated-tube mass module.  It keeps the
same genuine ambient density and proves the analytic dominated-convergence
kernel without a periodicity assumption.  The physical change of variables
and the positive evidence floor are deliberately separate next steps.
-/

namespace VPSP.P2ProfileSheetEvidence

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileGaussianDensity
open VPSP.P2UniformlySeparatedSheetRescaling

noncomputable section

/-- Coordinate window whose physical image is the literal selected sheet
strip.  It is an integration device, not a new allocation object. -/
def profileSheetRescaledWindow (epsilon : ℝ) : Set (ℝ × ℝ) :=
  {p | |epsilon * p.2| ≤ 1 / 2}

/-- The actual ambient density in the sheet's one-normal coordinates. -/
def profileSheetRescaledDensity (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (profileSheetRescaledWindow epsilon).indicator
    (fun q => profileDensity profile epsilon (sheetRescaling epsilon q)) p

/-- The pointwise small-noise kernel dictated by the true normal Gram scale
`1 + g(s)^2`. -/
def profileSheetRescaledLimitDensity (profile : UniformlySeparatedSimpleRootProfile)
    (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2) / 2) *
    Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2)

/-- One integrable, profile-independent majorant for the real sheet kernel. -/
def profileSheetRescaledMajorant (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) *
    Real.exp (-(1 / 8 : ℝ) * p.2 ^ 2)

theorem measurableSet_profileSheetRescaledWindow (epsilon : ℝ) :
    MeasurableSet (profileSheetRescaledWindow epsilon) := by
  have habs : Measurable (fun p : ℝ × ℝ => |epsilon * p.2|) := by
    exact (show Continuous (fun p : ℝ × ℝ => |epsilon * p.2|) by fun_prop).measurable
  change MeasurableSet ((fun p : ℝ × ℝ => |epsilon * p.2|) ⁻¹' Iic (1 / 2))
  exact measurableSet_Iic.preimage habs

theorem integrable_profileSheetRescaledMajorant :
    Integrable profileSheetRescaledMajorant volume := by
  unfold profileSheetRescaledMajorant
  have hs : Integrable (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hu : Integrable (fun u : ℝ => Real.exp (-(1 / 8 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  rw [Measure.volume_eq_prod]
  exact hs.mul_prod hu

theorem profileSheetRescaledDensity_nonneg (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (p : ℝ × ℝ) : 0 ≤ profileSheetRescaledDensity profile epsilon p := by
  unfold profileSheetRescaledDensity
  by_cases hp : p ∈ profileSheetRescaledWindow epsilon
  · rw [Set.indicator_of_mem hp]
    exact profileDensity_nonneg profile epsilon _
  · rw [Set.indicator_of_notMem hp]

/-- On its literal physical window, the real finite-noise density is bounded
by the fixed product Gaussian.  No periodicity or root enumeration enters. -/
theorem profileSheetRescaledDensity_le_majorant
    (profile : UniformlySeparatedSimpleRootProfile)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    profileSheetRescaledDensity profile epsilon p ≤ profileSheetRescaledMajorant p := by
  by_cases hp : p ∈ profileSheetRescaledWindow epsilon
  · unfold profileSheetRescaledDensity
    rw [Set.indicator_of_mem hp]
    have hprior : gaussianPrior (sheetRescaling epsilon p) ≤
        Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) := by
      unfold gaussianPrior sheetRescaling
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (epsilon * p.2)]
    have hnormal := rescaled_sheet_exponent_lower_bound profile (s := p.1) hepsilon hp
    have hlikelihood : profileLikelihood profile epsilon (sheetRescaling epsilon p) ≤
        Real.exp (-(1 / 8 : ℝ) * p.2 ^ 2) := by
      unfold profileLikelihood
      apply Real.exp_le_exp.mpr
      have hnormal' : p.2 ^ 2 / 8 ≤
          profile.energy (sheetRescaling epsilon p) / (2 * epsilon ^ 2) := hnormal
      calc
        -(profile.energy (sheetRescaling epsilon p) / (2 * epsilon ^ 2)) ≤ -(p.2 ^ 2 / 8) :=
          neg_le_neg hnormal'
        _ = -(1 / 8 : ℝ) * p.2 ^ 2 := by ring
    unfold profileDensity profileSheetRescaledMajorant
    exact mul_le_mul hprior hlikelihood
      (profileLikelihood_nonneg profile epsilon _) (Real.exp_nonneg _)
  · unfold profileSheetRescaledDensity
    rw [Set.indicator_of_notMem hp]
    exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

theorem profileSheetRescaledDensity_tendsto
    (profile : UniformlySeparatedSimpleRootProfile) (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => profileSheetRescaledDensity profile epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (profileSheetRescaledLimitDensity profile p)) := by
  have hwindow : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), p ∈ profileSheetRescaledWindow epsilon := by
    have hzero : Tendsto (fun epsilon : ℝ => epsilon * p.2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)).mul tendsto_const_nhds
    have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), |epsilon * p.2| < 1 / 2 := by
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
  have hepsilon_pos : 0 < epsilon := hepsilon
  unfold profileSheetRescaledDensity
  rw [Set.indicator_of_mem hmem]
  unfold profileDensity gaussianPrior profileLikelihood
  rw [show profile.energy (sheetRescaling epsilon p) =
      epsilon ^ 2 * p.2 ^ 2 *
        (profile.g p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2) by
    simpa [sheetRescaling] using energy_sheetRescaling profile epsilon p.1 p.2]
  congr 2
  field_simp [ne_of_gt hepsilon_pos]

theorem continuous_profileSheetRescaledLimitDensity
    (profile : UniformlySeparatedSimpleRootProfile) :
    Continuous (profileSheetRescaledLimitDensity profile) := by
  unfold profileSheetRescaledLimitDensity
  have hg : Continuous profile.g := profile.contDiff_three.continuous
  fun_prop

theorem profileSheetRescaledLimitDensity_nonneg
    (profile : UniformlySeparatedSimpleRootProfile) (p : ℝ × ℝ) :
    0 ≤ profileSheetRescaledLimitDensity profile p := by
  unfold profileSheetRescaledLimitDensity
  positivity

theorem profileSheetRescaledLimitDensity_le_majorant
    (profile : UniformlySeparatedSimpleRootProfile) (p : ℝ × ℝ) :
    profileSheetRescaledLimitDensity profile p ≤ profileSheetRescaledMajorant p := by
  have hnormal : Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2) ≤
      Real.exp (-(1 / 8 : ℝ) * p.2 ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (profile.g p.1), sq_nonneg p.2]
  unfold profileSheetRescaledLimitDensity profileSheetRescaledMajorant
  rw [show -(p.1 ^ 2) / 2 = -(1 / 2 : ℝ) * p.1 ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left hnormal (Real.exp_nonneg _)

theorem integrable_profileSheetRescaledLimitDensity
    (profile : UniformlySeparatedSimpleRootProfile) :
    Integrable (profileSheetRescaledLimitDensity profile) volume := by
  refine integrable_profileSheetRescaledMajorant.mono'
    (continuous_profileSheetRescaledLimitDensity profile).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (profileSheetRescaledLimitDensity_nonneg profile p)]
  exact profileSheetRescaledLimitDensity_le_majorant profile p

/-- The limiting normal-Gram kernel has positive total mass.  This is the
nondegenerate coefficient needed before a sheet rescaling can become an
evidence floor. -/
theorem profileSheetRescaledLimitDensity_integral_pos
    (profile : UniformlySeparatedSimpleRootProfile) :
    0 < ∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0, 0))
    (continuous_profileSheetRescaledLimitDensity profile)
    (integrable_profileSheetRescaledLimitDensity profile)
    (fun p => profileSheetRescaledLimitDensity_nonneg profile p)
  unfold profileSheetRescaledLimitDensity
  exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

/-- Dominated convergence for the actual nonperiodic selected-sheet kernel.
This is analytic input for the later physical evidence identity, not yet a
claim about the full posterior. -/
theorem profileSheetRescaledDensity_integral_tendsto
    (profile : UniformlySeparatedSimpleRootProfile) :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      profileSheetRescaledDensity profile epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence profileSheetRescaledMajorant
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        profileDensity profile epsilon (sheetRescaling epsilon p)) volume := by
      have hsheet : Continuous (sheetRescaling epsilon) := by
        unfold sheetRescaling
        fun_prop
      exact ((continuous_profileDensity profile epsilon).comp hsheet).aestronglyMeasurable
    exact hmeas.indicator (measurableSet_profileSheetRescaledWindow epsilon)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (profileSheetRescaledDensity_nonneg profile epsilon p)]
      exact profileSheetRescaledDensity_le_majorant profile hepsilon p
  · exact integrable_profileSheetRescaledMajorant
  · exact Filter.Eventually.of_forall fun p => profileSheetRescaledDensity_tendsto profile p

end

end VPSP.P2ProfileSheetEvidence

#print axioms VPSP.P2ProfileSheetEvidence.profileSheetRescaledDensity_le_majorant
#print axioms VPSP.P2ProfileSheetEvidence.profileSheetRescaledLimitDensity_integral_pos
#print axioms VPSP.P2ProfileSheetEvidence.profileSheetRescaledDensity_integral_tendsto
