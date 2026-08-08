import Research.NoiseSelectedRectification.P1MixedCodimensionPosteriorLaw

/-!
# Rescaled sheet law for the mixed-codimension polynomial witness

For the literal polynomial inverse problem, the codimension-one component
`y = 0` has the exact normal rescaling `y = epsilon * u`.  This module keeps
the resulting two-variable kernel explicit.  Its candidate limit is

`exp (-s^2 / 2) * exp (-(u^2 * (s^2 + 1)) / 2)`.

The factor is integrable on the noncompact `(s,u)` plane after the physical
sheet window is retained.  The remaining task for a full tangential posterior
law is an exact ambient-to-rescaled change-of-variables identity together with
the scaled contribution of the non-sheet physical region.
-/

namespace VPSP.P1MixedCodimensionRescaledSheet

open Filter Topology MeasureTheory Set
open VPSP.P1MixedCodimensionPolynomialWitness
open VPSP.P1MixedCodimensionPosteriorLaw
open VPSP.P1TwoNormalGaussianMass

noncomputable section

/-- The literal preimage of the physical half-width sheet tube under
`(s,u) ↦ (s, epsilon * u)`. -/
def sheetRescaledWindow (epsilon : ℝ) : Set (ℝ × ℝ) :=
  {p | |epsilon * p.2| ≤ 1 / 2}

/-- The actual posterior density evaluated in sheet normal coordinates,
with the physical half-tube retained by an indicator. -/
def sheetRescaledDensity (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (sheetRescaledWindow epsilon).indicator
    (fun q => mixedPosteriorDensity epsilon (q.1, epsilon * q.2)) p

/-- The exact finite nonzero normal-coordinate formula, with the removable
`epsilon^2` cancellation performed only under a positive-noise hypothesis. -/
def sheetRescaledRawKernel (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2 + (epsilon * p.2) ^ 2) / 2) *
    Real.exp (-(p.2 ^ 2 * (p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2)) / 2)

/-- The actual linear normal-coordinate chart.  It is deliberately named so
the `epsilon` Jacobian is retained in the exact evidence identity below. -/
def sheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, epsilon * p.2)

def sheetRescalingDerivative (epsilon : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 0; 0, epsilon]).toContinuousLinearMap

theorem hasFDerivAt_sheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (sheetRescaling epsilon) (sheetRescalingDerivative epsilon) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => epsilon * q.2)
      (epsilon • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using hsnd.const_mul epsilon
  unfold sheetRescaling sheetRescalingDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp [smul_eq_mul]

theorem sheetRescalingDerivative_det (epsilon : ℝ) :
    (sheetRescalingDerivative epsilon).det = epsilon := by
  unfold sheetRescalingDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem sheetRescaling_bijective {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    Function.Bijective (sheetRescaling epsilon) := by
  constructor
  · intro p q hpq
    have hfst : p.1 = q.1 := by
      simpa [sheetRescaling] using congrArg Prod.fst hpq
    have hsnd : epsilon * p.2 = epsilon * q.2 := by
      simpa [sheetRescaling] using congrArg Prod.snd hpq
    exact Prod.ext hfst (mul_left_cancel₀ hepsilon hsnd)
  · intro x
    refine ⟨(x.1, x.2 / epsilon), ?_⟩
    apply Prod.ext
    · rfl
    · exact mul_div_cancel₀ x.2 hepsilon

theorem sheetRescaling_image_window {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    sheetRescaling epsilon '' sheetRescaledWindow epsilon = sheetHalfTube := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change |epsilon * p.2| ≤ 1 / 2 at hp
    exact ⟨Set.mem_univ _, abs_le.mp hp⟩
  · intro hx
    refine ⟨(x.1, x.2 / epsilon), ?_, ?_⟩
    · change |epsilon * (x.2 / epsilon)| ≤ 1 / 2
      rw [mul_div_cancel₀ _ hepsilon]
      exact abs_le.mpr hx.2
    · apply Prod.ext
      · rfl
      · exact mul_div_cancel₀ x.2 hepsilon

/-- Exact ambient-to-rescaled identity on the physical sheet half tube.  The
factor `epsilon` is the actual absolute Jacobian; it is not absorbed into a
normalization convention. -/
theorem sheetHalfTube_integral_eq_epsilon_mul_sheetRescaledDensity
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in sheetHalfTube, mixedPosteriorDensity epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ, sheetRescaledDensity epsilon p ∂volume := by
  have hwindow_measurable : MeasurableSet (sheetRescaledWindow epsilon) := by
    change MeasurableSet ((fun p : ℝ × ℝ => |epsilon * p.2|) ⁻¹' Iic (1 / 2))
    have hlinear : Measurable (fun p : ℝ × ℝ => epsilon * p.2) := by fun_prop
    exact hlinear.abs measurableSet_Iic
  have hchange := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (sheetRescaling epsilon) (fun _ => sheetRescalingDerivative epsilon) (sheetRescaledWindow epsilon)
    hwindow_measurable
    (fun p _ => (hasFDerivAt_sheetRescaling epsilon p).hasFDerivWithinAt)
    ((sheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (mixedPosteriorDensity epsilon)
  rw [sheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in sheetHalfTube, mixedPosteriorDensity epsilon x ∂volume =
        ∫ p in sheetRescaledWindow epsilon,
          |(sheetRescalingDerivative epsilon).det| *
            mixedPosteriorDensity epsilon (sheetRescaling epsilon p) ∂volume := hchange
    _ = ∫ p in sheetRescaledWindow epsilon,
          epsilon * mixedPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      apply setIntegral_congr_fun hwindow_measurable
      intro p _
      rw [sheetRescalingDerivative_det, abs_of_pos hepsilon]
      rfl
    _ = epsilon * ∫ p in sheetRescaledWindow epsilon,
          mixedPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ, sheetRescaledDensity epsilon p ∂volume := by
      congr 1
      unfold sheetRescaledDensity
      symm
      exact MeasureTheory.integral_indicator hwindow_measurable

/-- The explicit tangential-normal limiting density. -/
def sheetRescaledLimitDensity (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2) / 2) *
    Real.exp (-(p.2 ^ 2 * (p.1 ^ 2 + 1)) / 2)

/-- An epsilon-independent integrable envelope on the physical rescaled
sheet window.  The first Gaussian controls the noncompact tangential
coordinate and the second controls the rescaled normal coordinate. -/
def sheetRescaledMajorant (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8)

theorem measurableSet_sheetRescaledWindow (epsilon : ℝ) :
    MeasurableSet (sheetRescaledWindow epsilon) := by
  have hlinear : Measurable (fun p : ℝ × ℝ => epsilon * p.2) := by fun_prop
  change MeasurableSet ((fun p : ℝ × ℝ => |epsilon * p.2|) ⁻¹' Iic (1 / 2))
  exact hlinear.abs measurableSet_Iic

theorem sheetRescaledWindow_mem_iff {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : ℝ × ℝ) :
    p ∈ sheetRescaledWindow epsilon ↔ p.2 ∈ Icc (-(1 / 2) / epsilon) ((1 / 2) / epsilon) := by
  simp only [sheetRescaledWindow, Set.mem_setOf_eq, Set.mem_Icc]
  rw [abs_le]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · apply (div_le_iff₀ hepsilon).2
      simpa [mul_comm] using hl
    · apply (le_div_iff₀ hepsilon).2
      simpa [mul_comm] using hu
  · rintro ⟨hl, hu⟩
    constructor
    · have h := (div_le_iff₀ hepsilon).1 hl
      simpa [mul_comm] using h
    · have h := (le_div_iff₀ hepsilon).1 hu
      simpa [mul_comm] using h

/-- This is the exact cancellation in the polynomial energy after normal
rescaling.  It is the source of the `s`-dependent Gaussian normal profile. -/
theorem mixedEnergy_sheet_rescaled (epsilon : ℝ) (p : ℝ × ℝ) :
    mixedEnergy (p.1, epsilon * p.2) =
      epsilon ^ 2 * p.2 ^ 2 * (p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2) := by
  unfold mixedEnergy mixedForward
  ring

theorem mixedPosteriorDensity_sheet_rescaled_eq_raw
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    mixedPosteriorDensity epsilon (p.1, epsilon * p.2) =
      sheetRescaledRawKernel epsilon p := by
  unfold mixedPosteriorDensity gaussianPrior ambientLikelihood sheetRescaledRawKernel
  rw [mixedEnergy_sheet_rescaled]
  congr 2
  field_simp [ne_of_gt hepsilon]

/-- The rescaled sheet kernel has the stated tangential-normal pointwise
limit.  The indicator is handled honestly: every fixed rescaled coordinate
eventually belongs to the physical half-width sheet tube. -/
theorem sheetRescaledDensity_tendsto (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => sheetRescaledDensity epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetRescaledLimitDensity p)) := by
  have hwindow : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      p ∈ sheetRescaledWindow epsilon := by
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
  have hraw : Tendsto (fun epsilon : ℝ => sheetRescaledRawKernel epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetRescaledLimitDensity p)) := by
    have hcont : ContinuousAt (fun epsilon : ℝ => sheetRescaledRawKernel epsilon p) 0 := by
      unfold sheetRescaledRawKernel
      fun_prop
    have hvalue : sheetRescaledRawKernel 0 p = sheetRescaledLimitDensity p := by
      unfold sheetRescaledRawKernel sheetRescaledLimitDensity
      ring_nf
    rw [← hvalue]
    exact hcont.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  apply Tendsto.congr' ?_ hraw
  filter_upwards [hwindow, self_mem_nhdsWithin] with epsilon hmem hepsilon
  unfold sheetRescaledDensity
  rw [Set.indicator_of_mem hmem,
    mixedPosteriorDensity_sheet_rescaled_eq_raw hepsilon]

/-- On the physical rescaled sheet window the real nonlinear energy gives a
uniform normal barrier.  This retains the true `s` dependence before the
integrable product envelope drops it. -/
theorem ambientLikelihood_sheet_rescaled_le_majorant_normal
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {p : ℝ × ℝ}
    (hp : p ∈ sheetRescaledWindow epsilon) :
    ambientLikelihood epsilon (p.1, epsilon * p.2) ≤
      Real.exp (-(p.2 ^ 2 * (p.1 ^ 2 + 1 / 4)) / 2) := by
  unfold sheetRescaledWindow at hp
  have hhalf : |epsilon * p.2| ≤ 1 / 2 := hp
  have hone : 1 / 4 ≤ (epsilon * p.2 - 1) ^ 2 := by
    have hupper : epsilon * p.2 ≤ 1 / 2 := (abs_le.mp hhalf).2
    have hnegative : epsilon * p.2 - 1 ≤ -(1 / 2 : ℝ) := by linarith
    have habs : 1 / 2 ≤ |epsilon * p.2 - 1| := by
      rw [abs_of_nonpos (hnegative.trans (by norm_num))]
      linarith
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (abs_nonneg (epsilon * p.2 - 1))).mpr habs
    calc
      1 / 4 = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ |epsilon * p.2 - 1| ^ 2 := hsq
      _ = (epsilon * p.2 - 1) ^ 2 := by rw [sq_abs]
  have henergy : epsilon ^ 2 * (p.2 ^ 2 * (p.1 ^ 2 + 1 / 4)) ≤
      mixedEnergy (p.1, epsilon * p.2) := by
    rw [mixedEnergy_sheet_rescaled]
    have hfactor : p.1 ^ 2 + 1 / 4 ≤ p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2 := by
      linarith
    calc
      epsilon ^ 2 * (p.2 ^ 2 * (p.1 ^ 2 + 1 / 4)) =
          epsilon ^ 2 * p.2 ^ 2 * (p.1 ^ 2 + 1 / 4) := by ring
      _ ≤ epsilon ^ 2 * p.2 ^ 2 * (p.1 ^ 2 + (epsilon * p.2 - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
  calc
    ambientLikelihood epsilon (p.1, epsilon * p.2) ≤
        Real.exp (-(epsilon ^ 2 * (p.2 ^ 2 * (p.1 ^ 2 + 1 / 4))) /
          (2 * epsilon ^ 2)) :=
      ambientLikelihood_le_of_mixedEnergy_lower hepsilon henergy
    _ = Real.exp (-(p.2 ^ 2 * (p.1 ^ 2 + 1 / 4)) / 2) := by
      congr 1
      field_simp [ne_of_gt hepsilon]

/-- The retained physical sheet window is dominated by the declared
integrable two-dimensional Gaussian envelope. -/
theorem sheetRescaledDensity_le_majorant
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    0 ≤ sheetRescaledDensity epsilon p ∧
      sheetRescaledDensity epsilon p ≤ sheetRescaledMajorant p := by
  unfold sheetRescaledDensity
  by_cases hp : p ∈ sheetRescaledWindow epsilon
  · rw [Set.indicator_of_mem hp]
    constructor
    · exact mixedPosteriorDensity_nonneg epsilon _
    · unfold mixedPosteriorDensity sheetRescaledMajorant
      calc
        gaussianPrior (p.1, epsilon * p.2) *
            ambientLikelihood epsilon (p.1, epsilon * p.2) ≤
            Real.exp (-(p.1 ^ 2) / 2) *
              Real.exp (-(p.2 ^ 2 * (p.1 ^ 2 + 1 / 4)) / 2) := by
          apply mul_le_mul
          · unfold gaussianPrior
            apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg (epsilon * p.2)]
          · exact ambientLikelihood_sheet_rescaled_le_majorant_normal hepsilon hp
          · exact Real.exp_nonneg _
          · exact Real.exp_nonneg _
        _ ≤ Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8) := by
          apply mul_le_mul_of_nonneg_left
          · apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg p.1]
          · exact Real.exp_nonneg _
  · rw [Set.indicator_of_notMem hp]
    exact ⟨le_rfl, by
      unfold sheetRescaledMajorant
      positivity⟩

/-- The noncompact tangential-normal Gaussian envelope is genuinely
integrable; it is not a declared domination hypothesis. -/
theorem integrable_sheetRescaledMajorant :
    Integrable sheetRescaledMajorant volume := by
  refine (integrable_twoNormalGaussianProfile (b₁ := (1 / 2 : ℝ)) (b₂ := (1 / 8 : ℝ))
    (by norm_num) (by norm_num)).congr ?_
  filter_upwards with p
  unfold sheetRescaledMajorant twoNormalGaussianProfile
  apply congrArg₂ (· * ·)
  · congr 1
    ring
  · congr 1
    ring

/-- A finite-noise retained sheet kernel is integrable through the actual
Gaussian envelope. -/
theorem integrable_sheetRescaledDensity {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (sheetRescaledDensity epsilon) volume := by
  refine integrable_sheetRescaledMajorant.mono' ?_ ?_
  · unfold sheetRescaledDensity
    apply AEStronglyMeasurable.indicator
    · have hraw : Continuous (fun p : ℝ × ℝ =>
        mixedPosteriorDensity epsilon (p.1, epsilon * p.2)) := by
        apply (continuous_mixedPosteriorDensity epsilon).comp
        fun_prop
      exact hraw.aestronglyMeasurable
    · exact measurableSet_sheetRescaledWindow epsilon
  · filter_upwards with p
    rw [Real.norm_of_nonneg (sheetRescaledDensity_le_majorant hepsilon p).1]
    exact sheetRescaledDensity_le_majorant hepsilon p |>.2

/-- The candidate tangential-normal density is integrable, obtained as the
pointwise small-noise limit under the same global Gaussian envelope. -/
theorem integrable_sheetRescaledLimitDensity :
    Integrable sheetRescaledLimitDensity volume := by
  refine integrable_sheetRescaledMajorant.mono' ?_ ?_
  · unfold sheetRescaledLimitDensity
    fun_prop
  · filter_upwards with p
    rw [Real.norm_of_nonneg]
    · unfold sheetRescaledLimitDensity sheetRescaledMajorant
      apply mul_le_mul_of_nonneg_left
      · apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg p.1]
      · exact Real.exp_nonneg _
    · exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

/-- The actual retained rescaled sheet numerator converges to the explicit
noncompact tangential-normal integral by dominated convergence. -/
theorem sheetRescaledDensity_integral_tendsto :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ, sheetRescaledDensity epsilon p ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence sheetRescaledMajorant
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_sheetRescaledDensity hepsilon).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (sheetRescaledDensity_le_majorant hepsilon p).1]
      exact sheetRescaledDensity_le_majorant hepsilon p |>.2
  · exact integrable_sheetRescaledMajorant
  · exact Filter.Eventually.of_forall sheetRescaledDensity_tendsto

/-- A density-level union bound for the two physical non-sheet regions.  The
overlap is removed before integration, so this does not double count a branch
when it is used in the scaled evidence remainder. -/
theorem mixedPosteriorDensity_setIntegral_union_le
    (epsilon : ℝ) (s t : Set (ℝ × ℝ))
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫ x in s ∪ t, mixedPosteriorDensity epsilon x ∂volume ≤
      (∫ x in s, mixedPosteriorDensity epsilon x ∂volume) +
        ∫ x in t, mixedPosteriorDensity epsilon x ∂volume := by
  let density : ℝ × ℝ → ℝ := mixedPosteriorDensity epsilon
  have hdensity : Integrable density volume := integrable_mixedPosteriorDensity epsilon
  have hnonneg : ∀ x, 0 ≤ density x := fun x => mixedPosteriorDensity_nonneg epsilon x
  have hset_eq : s ∪ t = s ∪ (t \ s) := by
    ext x
    simp
  calc
    ∫ x in s ∪ t, mixedPosteriorDensity epsilon x ∂volume =
        ∫ x in s ∪ t, density x ∂volume := by rfl
    _ = ∫ x in s ∪ (t \ s), density x ∂volume := by rw [← hset_eq]
    _ = (∫ x in s, density x ∂volume) + ∫ x in t \ s, density x ∂volume := by
      exact MeasureTheory.setIntegral_union Set.disjoint_sdiff_right (ht.diff hs)
        hdensity.integrableOn hdensity.integrableOn
    _ ≤ (∫ x in s, density x ∂volume) + ∫ x in t, density x ∂volume := by
      apply add_le_add_right
      apply setIntegral_mono_set hdensity.integrableOn
      · exact Filter.Eventually.of_forall hnonneg
      · exact Filter.Eventually.of_forall fun x hx => hx.1
    _ = (∫ x in s, mixedPosteriorDensity epsilon x ∂volume) +
          ∫ x in t, mixedPosteriorDensity epsilon x ∂volume := by rfl

/-- The literal complement of the sheet half tube is bounded by its true
codimension-two and fixed-energy pieces before any normalization. -/
theorem mixedPosteriorDensity_sheetHalfTube_compl_mass_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ x in sheetHalfTubeᶜ, mixedPosteriorDensity epsilon x ∂volume ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 +
        Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) *
          ∫ x : ℝ × ℝ, gaussianPrior x ∂volume := by
  let isolated_image : Set (ℝ × ℝ) := isolatedTubeCoordinate '' isolatedNormalTube
  have hsubset : sheetHalfTubeᶜ ⊆ isolated_image ∪ outsideNormalWindows := by
    simpa [isolated_image] using sheetHalfTube_compl_subset_isolatedTube_or_outsideNormalWindows
  calc
    ∫ x in sheetHalfTubeᶜ, mixedPosteriorDensity epsilon x ∂volume ≤
        ∫ x in isolated_image ∪ outsideNormalWindows,
          mixedPosteriorDensity epsilon x ∂volume := by
      apply setIntegral_mono_set (integrable_mixedPosteriorDensity epsilon).integrableOn
      · exact Filter.Eventually.of_forall fun x => mixedPosteriorDensity_nonneg epsilon x
      · exact Filter.Eventually.of_forall fun x hx => hsubset hx
    _ ≤ (∫ x in isolated_image, mixedPosteriorDensity epsilon x ∂volume) +
          ∫ x in outsideNormalWindows, mixedPosteriorDensity epsilon x ∂volume :=
      mixedPosteriorDensity_setIntegral_union_le epsilon isolated_image outsideNormalWindows
        (by simpa [isolated_image] using
          measurableSet_isolatedTubeCoordinate_image_isolatedNormalTube)
        measurableSet_outsideNormalWindows
    _ ≤ (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 +
          Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) *
            ∫ x : ℝ × ℝ, gaussianPrior x ∂volume := by
      apply add_le_add
      · simpa [isolated_image] using mixedPosteriorDensity_isolatedNormalTube_mass_le hepsilon
      · exact mixedPosteriorDensity_outsideNormalWindows_mass_le hepsilon

/-- After division by the codimension-one scale, the literal physical
complement of the sheet half tube disappears.  The proof uses the true
`O(epsilon^2)` isolated contribution and the actual fixed energy tail; this
is exactly what prevents the escaping `u ≈ epsilon⁻¹` region from invalidating
the sheet dominated-convergence argument. -/
theorem inv_mul_mixedPosteriorDensity_sheetHalfTube_compl_mass_tendsto_zero :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x in sheetHalfTubeᶜ, mixedPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
        mixedPosteriorDensity epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact mul_nonneg (inv_nonneg.mpr hepsilon.le)
      (integral_nonneg fun x => mixedPosteriorDensity_nonneg epsilon x)
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
        mixedPosteriorDensity epsilon x ∂volume ≤
        (2 * Real.sqrt (2 * Real.pi)) ^ 2 * epsilon +
          (∫ x : ℝ × ℝ, gaussianPrior x ∂volume) *
            (epsilon⁻¹ * Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpositive : 0 < epsilon := hepsilon
    have hmass := mixedPosteriorDensity_sheetHalfTube_compl_mass_le hpositive
    have hinv : 0 ≤ epsilon⁻¹ := inv_nonneg.mpr hpositive.le
    have htail_eq :
        Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) =
          Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2) := by
      congr 1
      field_simp [ne_of_gt hpositive]
    calc
      epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
          mixedPosteriorDensity epsilon x ∂volume ≤
          epsilon⁻¹ * ((2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 +
            Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) *
              ∫ x : ℝ × ℝ, gaussianPrior x ∂volume) :=
        mul_le_mul_of_nonneg_left hmass hinv
      _ = (2 * Real.sqrt (2 * Real.pi)) ^ 2 * epsilon +
          (∫ x : ℝ × ℝ, gaussianPrior x ∂volume) *
            (epsilon⁻¹ * Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
        rw [htail_eq]
        field_simp [ne_of_gt hpositive]
  have hlinear : Tendsto (fun epsilon : ℝ =>
      (2 * Real.sqrt (2 * Real.pi)) ^ 2 * epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)))
  have htail := (tendsto_inv_mul_exp_neg_inv_sq
    (show 0 < (9 / 32 : ℝ) by norm_num)).const_mul
      (∫ x : ℝ × ℝ, gaussianPrior x ∂volume)
  have hlimit : Tendsto (fun epsilon : ℝ =>
      (2 * Real.sqrt (2 * Real.pi)) ^ 2 * epsilon +
        (∫ x : ℝ × ℝ, gaussianPrior x ∂volume) *
          (epsilon⁻¹ * Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hlinear.add htail
  exact squeeze_zero' hnonneg hupper hlimit

/-- The exact evidence has the sheet rescaled limit.  The identity explicitly
reassembles the physical half-tube complement after the Jacobian change of
variables, rather than defining the evidence to be the sheet contribution. -/
theorem inv_mul_mixedEvidence_tendsto_sheetRescaledLimit :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ * mixedEvidence epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume)) := by
  have hsheet := sheetRescaledDensity_integral_tendsto
  have hcomplement := inv_mul_mixedPosteriorDensity_sheetHalfTube_compl_mass_tendsto_zero
  have hsum : Tendsto (fun epsilon : ℝ =>
      (∫ p : ℝ × ℝ, sheetRescaledDensity epsilon p ∂volume) +
        epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
          mixedPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume) + 0)) :=
    hsheet.add hcomplement
  have hidentity : ∀ {epsilon : ℝ}, 0 < epsilon →
      epsilon⁻¹ * mixedEvidence epsilon =
        (∫ p : ℝ × ℝ, sheetRescaledDensity epsilon p ∂volume) +
          epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
            mixedPosteriorDensity epsilon x ∂volume := by
    intro epsilon hepsilon
    have hreassemble : mixedEvidence epsilon =
        (∫ x in sheetHalfTube, mixedPosteriorDensity epsilon x ∂volume) +
          ∫ x in sheetHalfTubeᶜ, mixedPosteriorDensity epsilon x ∂volume := by
      unfold mixedEvidence
      exact (integral_add_compl
        (MeasurableSet.univ.prod measurableSet_Icc)
        (integrable_mixedPosteriorDensity epsilon)).symm
    rw [hreassemble, sheetHalfTube_integral_eq_epsilon_mul_sheetRescaledDensity hepsilon]
    field_simp [ne_of_gt hepsilon]
  have hsum' : Tendsto (fun epsilon : ℝ =>
      (∫ p : ℝ × ℝ, sheetRescaledDensity epsilon p ∂volume) +
        epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
          mixedPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume)) := by
    simpa using hsum
  apply Tendsto.congr' ?_ hsum'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact (hidentity hepsilon).symm

/-- The explicit rescaled limit has strictly positive total mass.  Positivity
is derived from the same finite-noise evidence lower bound used by the real
posterior, not assumed of the candidate density. -/
theorem sheetRescaledLimitDensity_integral_pos :
    0 < ∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume := by
  have hlimit := inv_mul_mixedEvidence_tendsto_sheetRescaledLimit
  have hlower : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      2 * Real.exp (-(3 / 2 : ℝ)) ≤ epsilon⁻¹ * mixedEvidence epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    have hevidence := mixedEvidence_lower_linear hepsilon.1 hepsilon.2
    calc
      2 * Real.exp (-(3 / 2 : ℝ)) =
          epsilon⁻¹ * (2 * epsilon * Real.exp (-(3 / 2 : ℝ))) := by
        field_simp [ne_of_gt hepsilon.1]
      _ ≤ epsilon⁻¹ * mixedEvidence epsilon :=
        mul_le_mul_of_nonneg_left hevidence (inv_nonneg.mpr hepsilon.1.le)
  have hle : 2 * Real.exp (-(3 / 2 : ℝ)) ≤
      ∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume :=
    ge_of_tendsto hlimit hlower
  exact lt_of_lt_of_le (by positivity) hle

/-- The normalized two-dimensional rescaled-sheet density.  It is retained
as a genuine ambient-coordinate density; no unproved marginalization in the
tangential coordinate is used here. -/
def sheetRescaledLimitNormalizedDensity (p : ℝ × ℝ) : ℝ :=
  sheetRescaledLimitDensity p /
    ∫ q : ℝ × ℝ, sheetRescaledLimitDensity q ∂volume

theorem sheetRescaledLimitDensity_nonneg (p : ℝ × ℝ) :
    0 ≤ sheetRescaledLimitDensity p := by
  unfold sheetRescaledLimitDensity
  positivity

theorem sheetRescaledLimitNormalizedDensity_nonneg (p : ℝ × ℝ) :
    0 ≤ sheetRescaledLimitNormalizedDensity p := by
  unfold sheetRescaledLimitNormalizedDensity
  exact div_nonneg (sheetRescaledLimitDensity_nonneg p)
    sheetRescaledLimitDensity_integral_pos.le

theorem continuous_sheetRescaledLimitDensity : Continuous sheetRescaledLimitDensity := by
  unfold sheetRescaledLimitDensity
  fun_prop

theorem continuous_sheetRescaledLimitNormalizedDensity :
    Continuous sheetRescaledLimitNormalizedDensity := by
  unfold sheetRescaledLimitNormalizedDensity
  exact continuous_sheetRescaledLimitDensity.div_const _

theorem integrable_sheetRescaledLimitNormalizedDensity :
    Integrable sheetRescaledLimitNormalizedDensity volume := by
  unfold sheetRescaledLimitNormalizedDensity
  exact integrable_sheetRescaledLimitDensity.div_const _

theorem integral_sheetRescaledLimitNormalizedDensity_eq_one :
    ∫ p : ℝ × ℝ, sheetRescaledLimitNormalizedDensity p ∂volume = 1 := by
  unfold sheetRescaledLimitNormalizedDensity
  rw [MeasureTheory.integral_div]
  exact div_self (ne_of_gt sheetRescaledLimitDensity_integral_pos)

/-- The named limiting probability measure of the rescaled sheet.  Its
`withDensity` representation is explicit and will be used to express the
bounded-continuous posterior law below. -/
def sheetRescaledLimitMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal (sheetRescaledLimitNormalizedDensity p))

theorem sheetRescaledLimitMeasure_univ : sheetRescaledLimitMeasure Set.univ = 1 := by
  unfold sheetRescaledLimitMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      integrable_sheetRescaledLimitNormalizedDensity
      (Filter.Eventually.of_forall sheetRescaledLimitNormalizedDensity_nonneg),
    integral_sheetRescaledLimitNormalizedDensity_eq_one]
  norm_num

theorem sheetRescaledLimitMeasure_isProbability :
    IsProbabilityMeasure sheetRescaledLimitMeasure :=
  ⟨sheetRescaledLimitMeasure_univ⟩

/-- The limiting density also packages as an actual `ProbabilityMeasure`,
not merely as a positive test functional. -/
def sheetRescaledLimitProbability : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨sheetRescaledLimitMeasure, sheetRescaledLimitMeasure_isProbability⟩

/-- A tangential observable lifted to the rescaled sheet coordinates.  The
test depends only on `s`; the normal variable remains integrated against the
actual two-variable rescaled density. -/
def sheetRescaledTangentialObservableDensity
    (test : ℝ → ℝ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  test p.1 * sheetRescaledDensity epsilon p

def sheetRescaledTangentialLimitObservableDensity
    (test : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  test p.1 * sheetRescaledLimitDensity p

/-- Integration against the named rescaled-sheet probability measure is the
explicit normalized density functional. -/
theorem integral_tangential_test_sheetRescaledLimitMeasure
    (test : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, test p.1 ∂sheetRescaledLimitMeasure) =
      (∫ p : ℝ × ℝ,
        sheetRescaledTangentialLimitObservableDensity test p ∂volume) /
        (∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (sheetRescaledLimitNormalizedDensity p)) :=
    (ENNReal.continuous_ofReal.comp
      continuous_sheetRescaledLimitNormalizedDensity).measurable
  have hfinite : ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal (sheetRescaledLimitNormalizedDensity p) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold sheetRescaledLimitMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
  have htoReal : ∀ p : ℝ × ℝ,
      (ENNReal.ofReal (sheetRescaledLimitNormalizedDensity p)).toReal =
        sheetRescaledLimitNormalizedDensity p := fun p =>
    ENNReal.toReal_ofReal (sheetRescaledLimitNormalizedDensity_nonneg p)
  simp_rw [htoReal, smul_eq_mul]
  unfold sheetRescaledTangentialLimitObservableDensity
  rw [← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  unfold sheetRescaledLimitNormalizedDensity
  ring

theorem integrable_sheetRescaledTangentialObservableDensity
    {epsilon bound : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ s : ℝ, ‖test s‖ ≤ bound) :
    Integrable (sheetRescaledTangentialObservableDensity test epsilon) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound 0)
  have hmeas : AEStronglyMeasurable
      (sheetRescaledTangentialObservableDensity test epsilon) volume := by
    unfold sheetRescaledTangentialObservableDensity
    exact ((hcontinuous.comp continuous_fst).aestronglyMeasurable.mul
      (integrable_sheetRescaledDensity hepsilon).aestronglyMeasurable)
  refine (integrable_sheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold sheetRescaledTangentialObservableDensity
  rw [norm_mul, Real.norm_of_nonneg (sheetRescaledDensity_le_majorant hepsilon p).1]
  exact mul_le_mul (hbound p.1) (sheetRescaledDensity_le_majorant hepsilon p).2
    (sheetRescaledDensity_le_majorant hepsilon p).1 hbound_nonneg

theorem integrable_sheetRescaledTangentialLimitObservableDensity
    (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ s : ℝ, ‖test s‖ ≤ bound) :
    Integrable (sheetRescaledTangentialLimitObservableDensity test) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound 0)
  have hmeas : AEStronglyMeasurable
      (sheetRescaledTangentialLimitObservableDensity test) volume := by
    unfold sheetRescaledTangentialLimitObservableDensity
    have hlimit_continuous : Continuous sheetRescaledLimitDensity := by
      unfold sheetRescaledLimitDensity
      fun_prop
    exact ((hcontinuous.comp continuous_fst).mul hlimit_continuous).aestronglyMeasurable
  refine (integrable_sheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold sheetRescaledTangentialLimitObservableDensity
  have hlimit_nonneg : 0 ≤ sheetRescaledLimitDensity p := by
    unfold sheetRescaledLimitDensity
    positivity
  have hlimit_le : sheetRescaledLimitDensity p ≤ sheetRescaledMajorant p := by
    unfold sheetRescaledLimitDensity sheetRescaledMajorant
    apply mul_le_mul_of_nonneg_left
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg p.1]
    · exact Real.exp_nonneg _
  rw [norm_mul, Real.norm_of_nonneg hlimit_nonneg]
  exact mul_le_mul (hbound p.1) hlimit_le hlimit_nonneg hbound_nonneg

/-- Dominated convergence for a bounded continuous tangential observable on
the retained actual sheet kernel. -/
theorem sheetRescaledTangentialObservableDensity_integral_tendsto
    (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ s : ℝ, ‖test s‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, sheetRescaledTangentialObservableDensity test epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        sheetRescaledTangentialLimitObservableDensity test p ∂volume)) := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound 0)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => bound * sheetRescaledMajorant p)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_sheetRescaledTangentialObservableDensity
      hepsilon test hcontinuous hbound).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      unfold sheetRescaledTangentialObservableDensity
      rw [norm_mul, Real.norm_of_nonneg (sheetRescaledDensity_le_majorant hepsilon p).1]
      exact mul_le_mul (hbound p.1) (sheetRescaledDensity_le_majorant hepsilon p).2
        (sheetRescaledDensity_le_majorant hepsilon p).1 hbound_nonneg
  · exact integrable_sheetRescaledMajorant.const_mul bound
  · exact Filter.Eventually.of_forall fun p => by
      simpa [sheetRescaledTangentialObservableDensity,
        sheetRescaledTangentialLimitObservableDensity] using
        (tendsto_const_nhds.mul (sheetRescaledDensity_tendsto p))

/-- Exact change of variables for a tangential observable on the physical
sheet tube.  It is the numerator counterpart of the evidence identity. -/
theorem sheetHalfTube_tangentialObservable_integral_eq_epsilon_mul_rescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (test : ℝ → ℝ) :
    (∫ x in sheetHalfTube,
      test x.1 * mixedPosteriorDensity epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        sheetRescaledTangentialObservableDensity test epsilon p ∂volume := by
  have hwindow_measurable : MeasurableSet (sheetRescaledWindow epsilon) := by
    change MeasurableSet ((fun p : ℝ × ℝ => |epsilon * p.2|) ⁻¹' Iic (1 / 2))
    have hlinear : Measurable (fun p : ℝ × ℝ => epsilon * p.2) := by fun_prop
    exact hlinear.abs measurableSet_Iic
  have hchange := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (sheetRescaling epsilon) (fun _ => sheetRescalingDerivative epsilon) (sheetRescaledWindow epsilon)
    hwindow_measurable
    (fun p _ => (hasFDerivAt_sheetRescaling epsilon p).hasFDerivWithinAt)
    ((sheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (fun x => test x.1 * mixedPosteriorDensity epsilon x)
  rw [sheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in sheetHalfTube,
        test x.1 * mixedPosteriorDensity epsilon x ∂volume =
        ∫ p in sheetRescaledWindow epsilon,
          |(sheetRescalingDerivative epsilon).det| *
            (test (sheetRescaling epsilon p).1 *
              mixedPosteriorDensity epsilon (sheetRescaling epsilon p)) ∂volume := hchange
    _ = ∫ p in sheetRescaledWindow epsilon,
          epsilon * (test p.1 * mixedPosteriorDensity epsilon (p.1, epsilon * p.2)) ∂volume := by
      apply setIntegral_congr_fun hwindow_measurable
      intro p _
      rw [sheetRescalingDerivative_det, abs_of_pos hepsilon]
      rfl
    _ = epsilon * ∫ p in sheetRescaledWindow epsilon,
          test p.1 * mixedPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ,
          sheetRescaledTangentialObservableDensity test epsilon p ∂volume := by
      congr 1
      unfold sheetRescaledTangentialObservableDensity sheetRescaledDensity
      rw [← MeasureTheory.integral_indicator hwindow_measurable]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ sheetRescaledWindow epsilon
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]

theorem integrable_tangentialObservable_mul_mixedPosteriorDensity
    (epsilon : ℝ) (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ s : ℝ, ‖test s‖ ≤ bound) :
    Integrable (fun x : ℝ × ℝ => test x.1 * mixedPosteriorDensity epsilon x) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound 0)
  have htest_meas : AEStronglyMeasurable (fun x : ℝ × ℝ => test x.1) volume :=
    (hcontinuous.comp continuous_fst).aestronglyMeasurable
  have hdensity_meas : AEStronglyMeasurable (mixedPosteriorDensity epsilon) volume :=
    (continuous_mixedPosteriorDensity epsilon).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ =>
      test x.1 * mixedPosteriorDensity epsilon x) volume := htest_meas.mul hdensity_meas
  refine (integrable_gaussianPrior.const_mul bound).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (mixedPosteriorDensity_nonneg epsilon x)]
  exact mul_le_mul (hbound x.1) (mixedPosteriorDensity_le_gaussianPrior epsilon x)
    (mixedPosteriorDensity_nonneg epsilon x) hbound_nonneg

/-- A bounded tangential test has no contribution from the literal physical
half-tube complement at the sheet evidence scale.  This is not a DCT claim in
the rescaled `u` coordinate: it transfers the already-proved actual
`O(epsilon^2)` isolated/exterior mass bound to observables before taking the
limit. -/
theorem inv_mul_setIntegral_tangentialObservable_sheetHalfTube_compl_tendsto_zero
    (test : ℝ → ℝ) (bound : ℝ) (hbound : ∀ s : ℝ, ‖test s‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x in sheetHalfTubeᶜ, test x.1 * mixedPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hscalar := inv_mul_mixedPosteriorDensity_sheetHalfTube_compl_mass_tendsto_zero
  have hscaled_scalar : Tendsto (fun epsilon : ℝ =>
      ∫ x in sheetHalfTubeᶜ, epsilon⁻¹ * mixedPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Tendsto.congr' ?_ hscalar
    filter_upwards with epsilon
    rw [MeasureTheory.integral_const_mul]
  have htest := VPSP.P1ActualPosteriorAssembly.setIntegral_test_mul_tendsto_zero_of_scalarComplement
    volume (fun _ : ℝ => sheetHalfTubeᶜ) (fun x : ℝ × ℝ => test x.1)
    (fun epsilon x => epsilon⁻¹ * mixedPosteriorDensity epsilon x) bound
    (fun x => hbound x.1)
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon x
      exact mul_nonneg (inv_nonneg.mpr hepsilon.le)
        (mixedPosteriorDensity_nonneg epsilon x))
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      exact (integrable_mixedPosteriorDensity epsilon).integrableOn.const_mul epsilon⁻¹)
    hscaled_scalar
  apply Tendsto.congr' ?_ htest
  filter_upwards with epsilon
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring

/-- The actual, globally integrated tangential numerator has the rescaled
sheet limit.  The proof first transports the physical sheet tube exactly and
then adds the literal complement estimate; consequently the isolated branch
near `u ≍ epsilon⁻¹` is accounted for rather than silently lost. -/
theorem inv_mul_tangentialObservable_numerator_tendsto
    (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ s : ℝ, ‖test s‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x : ℝ × ℝ, test x.1 * mixedPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        sheetRescaledTangentialLimitObservableDensity test p ∂volume)) := by
  have hsheet := sheetRescaledTangentialObservableDensity_integral_tendsto
    test hcontinuous bound hbound
  have hcomplement := inv_mul_setIntegral_tangentialObservable_sheetHalfTube_compl_tendsto_zero
    test bound hbound
  have hsum : Tendsto (fun epsilon : ℝ =>
      (∫ p : ℝ × ℝ, sheetRescaledTangentialObservableDensity test epsilon p ∂volume) +
        epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
          test x.1 * mixedPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ,
        sheetRescaledTangentialLimitObservableDensity test p ∂volume) + 0)) :=
    hsheet.add hcomplement
  have hidentity : ∀ {epsilon : ℝ}, 0 < epsilon →
      epsilon⁻¹ * ∫ x : ℝ × ℝ,
          test x.1 * mixedPosteriorDensity epsilon x ∂volume =
        (∫ p : ℝ × ℝ, sheetRescaledTangentialObservableDensity test epsilon p ∂volume) +
          epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
            test x.1 * mixedPosteriorDensity epsilon x ∂volume := by
    intro epsilon hepsilon
    have hreassemble : (∫ x : ℝ × ℝ,
        test x.1 * mixedPosteriorDensity epsilon x ∂volume) =
        (∫ x in sheetHalfTube,
          test x.1 * mixedPosteriorDensity epsilon x ∂volume) +
          ∫ x in sheetHalfTubeᶜ,
            test x.1 * mixedPosteriorDensity epsilon x ∂volume := by
      exact (integral_add_compl (MeasurableSet.univ.prod measurableSet_Icc)
        (integrable_tangentialObservable_mul_mixedPosteriorDensity epsilon test hcontinuous
          bound hbound)).symm
    rw [hreassemble,
      sheetHalfTube_tangentialObservable_integral_eq_epsilon_mul_rescaled hepsilon]
    field_simp [ne_of_gt hepsilon]
  have hsum' : Tendsto (fun epsilon : ℝ =>
      (∫ p : ℝ × ℝ, sheetRescaledTangentialObservableDensity test epsilon p ∂volume) +
        epsilon⁻¹ * ∫ x in sheetHalfTubeᶜ,
          test x.1 * mixedPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        sheetRescaledTangentialLimitObservableDensity test p ∂volume)) := by
    simpa using hsum
  apply Tendsto.congr' ?_ hsum'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact (hidentity hepsilon).symm

/-- **Actual tangential posterior-law test theorem.**  For every bounded
continuous test of the sheet coordinate, the normalized *ambient* posterior
converges to the normalized rescaled-sheet functional.  Both numerator and
denominator are first scaled by the physical codimension-one factor
`epsilon`; the complement estimate above is what makes this a law for the
full posterior rather than an assertion about a selected chart. -/
theorem mixedPosteriorWeight_tangential_test_tendsto
    (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ s : ℝ, ‖test s‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x : ℝ × ℝ, test x.1 * mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ,
        sheetRescaledTangentialLimitObservableDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume)) := by
  have hnum := inv_mul_tangentialObservable_numerator_tendsto
    test hcontinuous bound hbound
  have hden := inv_mul_mixedEvidence_tendsto_sheetRescaledLimit
  have hden_ne : (∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume) ≠ 0 :=
    ne_of_gt sheetRescaledLimitDensity_integral_pos
  have hquot := hnum.div hden hden_ne
  apply Tendsto.congr' ?_ hquot
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpositive : 0 < epsilon := hepsilon
  symm
  calc
    ∫ x : ℝ × ℝ, test x.1 * mixedPosteriorWeight epsilon x ∂volume =
        ∫ x : ℝ × ℝ,
          (test x.1 * mixedPosteriorDensity epsilon x) / mixedEvidence epsilon ∂volume := by
      unfold mixedPosteriorWeight
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      ring
    _ = (∫ x : ℝ × ℝ, test x.1 * mixedPosteriorDensity epsilon x ∂volume) /
          mixedEvidence epsilon := by
      rw [MeasureTheory.integral_div]
    _ = (epsilon⁻¹ * ∫ x : ℝ × ℝ,
          test x.1 * mixedPosteriorDensity epsilon x ∂volume) /
        (epsilon⁻¹ * mixedEvidence epsilon) := by
      field_simp [ne_of_gt hpositive, (mixedEvidence_pos epsilon).ne']

/-- **Named limiting-law form.**  The preceding normalized functional is
represented by `sheetRescaledLimitMeasure`, an explicit probability measure
on the retained tangential-normal coordinate plane.  This theorem is for
bounded continuous tests (and therefore in particular for bounded-Lipschitz
tests); it is deliberately not stated as an unproved broad weak-convergence
or total-variation claim. -/
theorem mixedPosteriorWeight_tangential_test_tendsto_sheetRescaledLimitMeasure
    (test : ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ s : ℝ, ‖test s‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x : ℝ × ℝ, test x.1 * mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, test p.1 ∂sheetRescaledLimitMeasure)) := by
  rw [integral_tangential_test_sheetRescaledLimitMeasure]
  exact mixedPosteriorWeight_tangential_test_tendsto test hcontinuous bound hbound

end

end VPSP.P1MixedCodimensionRescaledSheet

#print axioms VPSP.P1MixedCodimensionRescaledSheet.mixedEnergy_sheet_rescaled
#print axioms VPSP.P1MixedCodimensionRescaledSheet.sheetRescaledDensity_tendsto
#print axioms VPSP.P1MixedCodimensionRescaledSheet.sheetRescaledDensity_le_majorant
#print axioms VPSP.P1MixedCodimensionRescaledSheet.integrable_sheetRescaledMajorant
#print axioms VPSP.P1MixedCodimensionRescaledSheet.sheetRescaledDensity_integral_tendsto
#print axioms VPSP.P1MixedCodimensionRescaledSheet.sheetRescaledLimitMeasure_isProbability
#print axioms VPSP.P1MixedCodimensionRescaledSheet.inv_mul_mixedEvidence_tendsto_sheetRescaledLimit
#print axioms VPSP.P1MixedCodimensionRescaledSheet.inv_mul_tangentialObservable_numerator_tendsto
#print axioms VPSP.P1MixedCodimensionRescaledSheet.mixedPosteriorWeight_tangential_test_tendsto_sheetRescaledLimitMeasure
