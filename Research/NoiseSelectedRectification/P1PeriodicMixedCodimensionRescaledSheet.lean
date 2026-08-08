import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionSelection
import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian

/-!
# Rescaled sheet kernel for the periodic mixed-codimension witness

The periodic witness has an actual selected sheet `y = 0`, an unbounded
countable family of codimension-two branches, and a literal cemetery.  This
module studies the genuine ambient posterior in the normal variables
`(s, u) ↦ (s, epsilon * u)`.  It retains the epsilon Jacobian and the true
nonconstant normal Gram factor `sin(pi*s)^2 + 1`.

This is not a proxy law: later modules must still reassemble the physical
isolated/cemetery complement before calling the result a posterior law.
-/

namespace VPSP.P1PeriodicMixedCodimensionRescaledSheet

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionSelection
open VPSP.P1TwoNormalGaussianMass

noncomputable section

/-- The exact preimage of the physical allocated sheet strip under the normal
rescaling. -/
def periodicSheetRescaledWindow (epsilon : ℝ) : Set (ℝ × ℝ) :=
  {p | |epsilon * p.2| ≤ 1 / 2}

/-- The physical normal-coordinate chart.  The determinant is `epsilon` and
is intentionally never absorbed into a convention. -/
def periodicSheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, epsilon * p.2)

def periodicSheetRescalingDerivative (epsilon : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 0; 0, epsilon]).toContinuousLinearMap

theorem hasFDerivAt_periodicSheetRescaling (epsilon : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (periodicSheetRescaling epsilon)
      (periodicSheetRescalingDerivative epsilon) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => epsilon * q.2)
      (epsilon • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using hsnd.const_mul epsilon
  unfold periodicSheetRescaling periodicSheetRescalingDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp [smul_eq_mul]

theorem periodicSheetRescalingDerivative_det (epsilon : ℝ) :
    (periodicSheetRescalingDerivative epsilon).det = epsilon := by
  unfold periodicSheetRescalingDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem periodicSheetRescaling_bijective {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    Function.Bijective (periodicSheetRescaling epsilon) := by
  constructor
  · intro p q hpq
    have hfst : p.1 = q.1 := by
      simpa [periodicSheetRescaling] using congrArg Prod.fst hpq
    have hsnd : epsilon * p.2 = epsilon * q.2 := by
      simpa [periodicSheetRescaling] using congrArg Prod.snd hpq
    exact Prod.ext hfst (mul_left_cancel₀ hepsilon hsnd)
  · intro x
    refine ⟨(x.1, x.2 / epsilon), ?_⟩
    apply Prod.ext
    · rfl
    · exact mul_div_cancel₀ x.2 hepsilon

theorem periodicSheetRescaling_image_window {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    periodicSheetRescaling epsilon '' periodicSheetRescaledWindow epsilon = periodicSheetTube := by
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

/-- The finite-noise posterior density in rescaled physical sheet
coordinates, including the literal sheet indicator. -/
def periodicSheetRescaledDensity (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (periodicSheetRescaledWindow epsilon).indicator
    (fun q => periodicPosteriorDensity epsilon (q.1, epsilon * q.2)) p

/-- The same kernel after the removable epsilon-square cancellation, valid at
every finite nonzero noise and continuous at zero. -/
def periodicSheetRescaledRawKernel (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2 + (epsilon * p.2) ^ 2) / 2) *
    Real.exp (-(p.2 ^ 2 *
      (Real.sin (Real.pi * p.1) ^ 2 + (epsilon * p.2 - 1) ^ 2)) / 2)

/-- The nonconstant tangential-normal limit.  Its normal variance is the
inverse of the real sheet Gram square `sin(pi*s)^2 + 1`. -/
def periodicSheetRescaledLimitDensity (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2) / 2) *
    Real.exp (-(p.2 ^ 2 * (Real.sin (Real.pi * p.1) ^ 2 + 1)) / 2)

/-- A derived integrable product envelope.  The sine term is retained in the
limit but only dropped after the physical half-strip has supplied a uniform
normal barrier. -/
def periodicSheetRescaledMajorant (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8)

theorem measurableSet_periodicSheetRescaledWindow (epsilon : ℝ) :
    MeasurableSet (periodicSheetRescaledWindow epsilon) := by
  have hlinear : Measurable (fun p : ℝ × ℝ => epsilon * p.2) := by fun_prop
  change MeasurableSet ((fun p : ℝ × ℝ => |epsilon * p.2|) ⁻¹' Iic (1 / 2))
  exact hlinear.abs measurableSet_Iic

/-- Exact ambient-to-rescaled COV on the allocated physical sheet. -/
theorem periodicSheetTube_integral_eq_epsilon_mul_periodicSheetRescaledDensity
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in periodicSheetTube, periodicPosteriorDensity epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume := by
  have hwindow_measurable : MeasurableSet (periodicSheetRescaledWindow epsilon) :=
    measurableSet_periodicSheetRescaledWindow epsilon
  have hchange := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (periodicSheetRescaling epsilon) (fun _ => periodicSheetRescalingDerivative epsilon)
    (periodicSheetRescaledWindow epsilon) hwindow_measurable
    (fun p _ => (hasFDerivAt_periodicSheetRescaling epsilon p).hasFDerivWithinAt)
    ((periodicSheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (periodicPosteriorDensity epsilon)
  rw [periodicSheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in periodicSheetTube, periodicPosteriorDensity epsilon x ∂volume =
        ∫ p in periodicSheetRescaledWindow epsilon,
          |(periodicSheetRescalingDerivative epsilon).det| *
            periodicPosteriorDensity epsilon (periodicSheetRescaling epsilon p) ∂volume := hchange
    _ = ∫ p in periodicSheetRescaledWindow epsilon,
          epsilon * periodicPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      apply setIntegral_congr_fun hwindow_measurable
      intro p _
      rw [periodicSheetRescalingDerivative_det, abs_of_pos hepsilon]
      rfl
    _ = epsilon * ∫ p in periodicSheetRescaledWindow epsilon,
          periodicPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume := by
      congr 1
      unfold periodicSheetRescaledDensity
      symm
      exact MeasureTheory.integral_indicator hwindow_measurable

theorem periodicMixedEnergy_sheet_rescaled (epsilon : ℝ) (p : ℝ × ℝ) :
    periodicMixedEnergy (p.1, epsilon * p.2) =
      epsilon ^ 2 * p.2 ^ 2 *
        (Real.sin (Real.pi * p.1) ^ 2 + (epsilon * p.2 - 1) ^ 2) := by
  unfold periodicMixedEnergy periodicMixedForward
  ring

theorem periodicPosteriorDensity_sheet_rescaled_eq_raw
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    periodicPosteriorDensity epsilon (p.1, epsilon * p.2) =
      periodicSheetRescaledRawKernel epsilon p := by
  unfold periodicPosteriorDensity periodicGaussianPrior periodicAmbientLikelihood
    periodicSheetRescaledRawKernel
  rw [periodicMixedEnergy_sheet_rescaled]
  congr 2
  field_simp [ne_of_gt hepsilon]

/-- Pointwise normal-coordinate convergence, including the indicator's
eventual entry into the fixed physical sheet strip. -/
theorem periodicSheetRescaledDensity_tendsto (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => periodicSheetRescaledDensity epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (periodicSheetRescaledLimitDensity p)) := by
  have hwindow : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      p ∈ periodicSheetRescaledWindow epsilon := by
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
  have hraw : Tendsto (fun epsilon : ℝ => periodicSheetRescaledRawKernel epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (periodicSheetRescaledLimitDensity p)) := by
    have hcont : ContinuousAt (fun epsilon : ℝ => periodicSheetRescaledRawKernel epsilon p) 0 := by
      unfold periodicSheetRescaledRawKernel
      fun_prop
    have hvalue : periodicSheetRescaledRawKernel 0 p = periodicSheetRescaledLimitDensity p := by
      unfold periodicSheetRescaledRawKernel periodicSheetRescaledLimitDensity
      ring_nf
    rw [← hvalue]
    exact hcont.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  apply Tendsto.congr' ?_ hraw
  filter_upwards [hwindow, self_mem_nhdsWithin] with epsilon hmem hepsilon
  unfold periodicSheetRescaledDensity
  rw [Set.indicator_of_mem hmem,
    periodicPosteriorDensity_sheet_rescaled_eq_raw hepsilon]

/-- The true residual energy supplies an epsilon-uniform normal Gaussian
barrier on the physical rescaled sheet window. -/
theorem periodicAmbientLikelihood_sheet_rescaled_le_majorant_normal
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {p : ℝ × ℝ}
    (hp : p ∈ periodicSheetRescaledWindow epsilon) :
    periodicAmbientLikelihood epsilon (p.1, epsilon * p.2) ≤
      Real.exp (-(p.2 ^ 2 *
        (Real.sin (Real.pi * p.1) ^ 2 + 1 / 4)) / 2) := by
  unfold periodicSheetRescaledWindow at hp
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
  have henergy : epsilon ^ 2 * (p.2 ^ 2 *
      (Real.sin (Real.pi * p.1) ^ 2 + 1 / 4)) ≤
      periodicMixedEnergy (p.1, epsilon * p.2) := by
    rw [periodicMixedEnergy_sheet_rescaled]
    have hfactor : Real.sin (Real.pi * p.1) ^ 2 + 1 / 4 ≤
        Real.sin (Real.pi * p.1) ^ 2 + (epsilon * p.2 - 1) ^ 2 := by
      linarith
    calc
      epsilon ^ 2 * (p.2 ^ 2 *
          (Real.sin (Real.pi * p.1) ^ 2 + 1 / 4)) =
          epsilon ^ 2 * p.2 ^ 2 *
            (Real.sin (Real.pi * p.1) ^ 2 + 1 / 4) := by ring
      _ ≤ epsilon ^ 2 * p.2 ^ 2 *
          (Real.sin (Real.pi * p.1) ^ 2 + (epsilon * p.2 - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
  calc
    periodicAmbientLikelihood epsilon (p.1, epsilon * p.2) ≤
        Real.exp (-(epsilon ^ 2 * (p.2 ^ 2 *
          (Real.sin (Real.pi * p.1) ^ 2 + 1 / 4))) / (2 * epsilon ^ 2)) :=
      periodicAmbientLikelihood_le_of_periodicMixedEnergy_lower hepsilon henergy
    _ = Real.exp (-(p.2 ^ 2 *
        (Real.sin (Real.pi * p.1) ^ 2 + 1 / 4)) / 2) := by
      congr 1
      field_simp [ne_of_gt hepsilon]

theorem periodicSheetRescaledDensity_le_majorant
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    0 ≤ periodicSheetRescaledDensity epsilon p ∧
      periodicSheetRescaledDensity epsilon p ≤ periodicSheetRescaledMajorant p := by
  unfold periodicSheetRescaledDensity
  by_cases hp : p ∈ periodicSheetRescaledWindow epsilon
  · rw [Set.indicator_of_mem hp]
    constructor
    · exact periodicPosteriorDensity_nonneg epsilon _
    · unfold periodicPosteriorDensity periodicSheetRescaledMajorant
      calc
        periodicGaussianPrior (p.1, epsilon * p.2) *
            periodicAmbientLikelihood epsilon (p.1, epsilon * p.2) ≤
            Real.exp (-(p.1 ^ 2) / 2) *
              Real.exp (-(p.2 ^ 2 *
                (Real.sin (Real.pi * p.1) ^ 2 + 1 / 4)) / 2) := by
          apply mul_le_mul
          · unfold periodicGaussianPrior
            apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg (epsilon * p.2)]
          · exact periodicAmbientLikelihood_sheet_rescaled_le_majorant_normal hepsilon hp
          · exact Real.exp_nonneg _
          · exact Real.exp_nonneg _
        _ ≤ Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8) := by
          apply mul_le_mul_of_nonneg_left
          · apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg (Real.sin (Real.pi * p.1))]
          · exact Real.exp_nonneg _
  · rw [Set.indicator_of_notMem hp]
    exact ⟨le_rfl, by
      unfold periodicSheetRescaledMajorant
      positivity⟩

theorem integrable_periodicSheetRescaledMajorant :
    Integrable periodicSheetRescaledMajorant volume := by
  refine (integrable_twoNormalGaussianProfile (b₁ := (1 / 2 : ℝ)) (b₂ := (1 / 8 : ℝ))
    (by norm_num) (by norm_num)).congr ?_
  filter_upwards with p
  unfold periodicSheetRescaledMajorant twoNormalGaussianProfile
  apply congrArg₂ (· * ·)
  · congr 1
    ring
  · congr 1
    ring

theorem integrable_periodicSheetRescaledDensity {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (periodicSheetRescaledDensity epsilon) volume := by
  refine integrable_periodicSheetRescaledMajorant.mono' ?_ ?_
  · unfold periodicSheetRescaledDensity
    apply AEStronglyMeasurable.indicator
    · have hraw : Continuous (fun p : ℝ × ℝ =>
        periodicPosteriorDensity epsilon (p.1, epsilon * p.2)) := by
        apply (continuous_periodicPosteriorDensity epsilon).comp
        fun_prop
      exact hraw.aestronglyMeasurable
    · exact measurableSet_periodicSheetRescaledWindow epsilon
  · filter_upwards with p
    rw [Real.norm_of_nonneg (periodicSheetRescaledDensity_le_majorant hepsilon p).1]
    exact periodicSheetRescaledDensity_le_majorant hepsilon p |>.2

theorem integrable_periodicSheetRescaledLimitDensity :
    Integrable periodicSheetRescaledLimitDensity volume := by
  refine integrable_periodicSheetRescaledMajorant.mono' ?_ ?_
  · unfold periodicSheetRescaledLimitDensity
    fun_prop
  · filter_upwards with p
    rw [Real.norm_of_nonneg]
    · unfold periodicSheetRescaledLimitDensity periodicSheetRescaledMajorant
      apply mul_le_mul_of_nonneg_left
      · apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (Real.sin (Real.pi * p.1))]
      · exact Real.exp_nonneg _
    · exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

/-- Dominated convergence for the genuine noncompact sheet kernel. -/
theorem periodicSheetRescaledDensity_integral_tendsto :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence periodicSheetRescaledMajorant
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_periodicSheetRescaledDensity hepsilon).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (periodicSheetRescaledDensity_le_majorant hepsilon p).1]
      exact periodicSheetRescaledDensity_le_majorant hepsilon p |>.2
  · exact integrable_periodicSheetRescaledMajorant
  · exact Filter.Eventually.of_forall periodicSheetRescaledDensity_tendsto

/-- The derived countable codimension-two Gaussian budget is strong enough
after the sheet scale is removed: its entire unnormalised mass is
`o(epsilon)`, not merely each individual branch's mass. -/
theorem inv_mul_periodicPosteriorDensity_iUnion_isolatedTubes_mass_tendsto_zero :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ epsilon⁻¹ * ∫ x in (⋃ i : ℕ,
        periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorDensity epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact mul_nonneg (inv_nonneg.mpr hepsilon.le)
      (integral_nonneg fun x => periodicPosteriorDensity_nonneg epsilon x)
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon⁻¹ * ∫ x in (⋃ i : ℕ,
        periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorDensity epsilon x ∂volume ≤
        ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ,
          periodicIsolatedGaussianBudget i) * (4 * Real.pi)) * epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpositive : 0 < epsilon := hepsilon
    have hmass := periodicPosteriorDensity_iUnion_isolatedTubes_mass_le hpositive
    have hinv : 0 ≤ epsilon⁻¹ := inv_nonneg.mpr hpositive.le
    calc
      epsilon⁻¹ * ∫ x in (⋃ i : ℕ,
          periodicIsolatedTube (periodicIsolatedIndex i)),
          periodicPosteriorDensity epsilon x ∂volume ≤
          epsilon⁻¹ * ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ,
            periodicIsolatedGaussianBudget i) * (4 * Real.pi * epsilon ^ 2)) :=
        mul_le_mul_of_nonneg_left hmass hinv
      _ = ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ,
          periodicIsolatedGaussianBudget i) * (4 * Real.pi)) * epsilon := by
        field_simp [ne_of_gt hpositive]
  have hlinear : Tendsto (fun epsilon : ℝ =>
      ((Real.exp (1 / 32 : ℝ) * ∑' i : ℕ,
        periodicIsolatedGaussianBudget i) * (4 * Real.pi)) * epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlinear

/-- An overlap-safe density union estimate for the literal isolated and
cemetery regions.  The second region is reduced before additivity, so no
boundary or allocation overlap is silently double-counted. -/
theorem periodicPosteriorDensity_setIntegral_union_le
    (epsilon : ℝ) (s t : Set (ℝ × ℝ))
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫ x in s ∪ t, periodicPosteriorDensity epsilon x ∂volume ≤
      (∫ x in s, periodicPosteriorDensity epsilon x ∂volume) +
        ∫ x in t, periodicPosteriorDensity epsilon x ∂volume := by
  let density : ℝ × ℝ → ℝ := periodicPosteriorDensity epsilon
  have hdensity : Integrable density volume := integrable_periodicPosteriorDensity epsilon
  have hnonneg : ∀ x, 0 ≤ density x := fun x => periodicPosteriorDensity_nonneg epsilon x
  have hset_eq : s ∪ t = s ∪ (t \ s) := by
    ext x
    simp
  calc
    ∫ x in s ∪ t, periodicPosteriorDensity epsilon x ∂volume =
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
    _ = (∫ x in s, periodicPosteriorDensity epsilon x ∂volume) +
          ∫ x in t, periodicPosteriorDensity epsilon x ∂volume := by rfl

/-- The literal physical complement of the selected sheet is negligible on
the natural codimension-one evidence scale.  This joins the actual countable
two-normal calculation to the actual cemetery energy tail. -/
theorem inv_mul_periodicPosteriorDensity_sheetTube_compl_mass_tendsto_zero :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x in periodicSheetTubeᶜ, periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
        periodicPosteriorDensity epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact mul_nonneg (inv_nonneg.mpr hepsilon.le)
      (integral_nonneg fun x => periodicPosteriorDensity_nonneg epsilon x)
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
        periodicPosteriorDensity epsilon x ∂volume ≤
        epsilon⁻¹ * ∫ x in (⋃ i : ℕ,
          periodicIsolatedTube (periodicIsolatedIndex i)),
          periodicPosteriorDensity epsilon x ∂volume +
        epsilon⁻¹ * ∫ x in periodicTubeCemetery epsilon,
          periodicPosteriorDensity epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hsubset : periodicSheetTubeᶜ ⊆
        (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)) ∪
          periodicTubeCemetery epsilon := by
      simpa [periodicTubeCemetery] using periodicSheetTube_compl_subset_isolatedUnion_cemetery
    have hmass :
        ∫ x in periodicSheetTubeᶜ, periodicPosteriorDensity epsilon x ∂volume ≤
          (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
            periodicPosteriorDensity epsilon x ∂volume) +
            ∫ x in periodicTubeCemetery epsilon,
              periodicPosteriorDensity epsilon x ∂volume := by
      calc
        ∫ x in periodicSheetTubeᶜ, periodicPosteriorDensity epsilon x ∂volume ≤
            ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)) ∪
              periodicTubeCemetery epsilon,
              periodicPosteriorDensity epsilon x ∂volume := by
          apply setIntegral_mono_set
            (integrable_periodicPosteriorDensity epsilon).integrableOn
          · exact Filter.Eventually.of_forall fun x => periodicPosteriorDensity_nonneg epsilon x
          · exact Filter.Eventually.of_forall fun x hx => hsubset hx
        _ ≤ (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
              periodicPosteriorDensity epsilon x ∂volume) +
              ∫ x in periodicTubeCemetery epsilon,
                periodicPosteriorDensity epsilon x ∂volume :=
          periodicPosteriorDensity_setIntegral_union_le epsilon
            (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i))
            (periodicTubeCemetery epsilon)
            (MeasurableSet.iUnion fun i => measurableSet_periodicIsolatedTube _)
            (by
              unfold periodicTubeCemetery
              exact (MeasurableSet.iUnion fun i => measurableSet_periodicTubeCell 0 i).compl)
    calc
      epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
          periodicPosteriorDensity epsilon x ∂volume ≤
          epsilon⁻¹ * ((∫ x in (⋃ i : ℕ,
            periodicIsolatedTube (periodicIsolatedIndex i)),
            periodicPosteriorDensity epsilon x ∂volume) +
            ∫ x in periodicTubeCemetery epsilon,
              periodicPosteriorDensity epsilon x ∂volume) :=
        mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hepsilon.le)
      _ = epsilon⁻¹ * ∫ x in (⋃ i : ℕ,
            periodicIsolatedTube (periodicIsolatedIndex i)),
            periodicPosteriorDensity epsilon x ∂volume +
          epsilon⁻¹ * ∫ x in periodicTubeCemetery epsilon,
            periodicPosteriorDensity epsilon x ∂volume := by ring
  have hisolated := inv_mul_periodicPosteriorDensity_iUnion_isolatedTubes_mass_tendsto_zero
  have hcemetery := rescaled_periodicCemeteryDensity_mass_tendsto_zero
  have hlimit : Tendsto (fun epsilon : ℝ =>
      epsilon⁻¹ * ∫ x in (⋃ i : ℕ,
        periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorDensity epsilon x ∂volume +
      epsilon⁻¹ * ∫ x in periodicTubeCemetery epsilon,
        periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hisolated.add hcemetery
  exact squeeze_zero' hnonneg hupper hlimit

/-- The full real evidence has the rescaled sheet limit.  The identity keeps
the isolated family and cemetery before using their proved scaled decay. -/
theorem inv_mul_periodicEvidence_tendsto_periodicSheetRescaledLimit :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ * periodicEvidence epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
  have hsheet := periodicSheetRescaledDensity_integral_tendsto
  have hcomplement := inv_mul_periodicPosteriorDensity_sheetTube_compl_mass_tendsto_zero
  have hsum : Tendsto (fun epsilon : ℝ =>
      (∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume) +
        epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
          periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) + 0)) :=
    hsheet.add hcomplement
  have hidentity : ∀ {epsilon : ℝ}, 0 < epsilon →
      epsilon⁻¹ * periodicEvidence epsilon =
        (∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume) +
          epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
            periodicPosteriorDensity epsilon x ∂volume := by
    intro epsilon hepsilon
    have hreassemble : periodicEvidence epsilon =
        (∫ x in periodicSheetTube, periodicPosteriorDensity epsilon x ∂volume) +
          ∫ x in periodicSheetTubeᶜ,
            periodicPosteriorDensity epsilon x ∂volume := by
      unfold periodicEvidence
      exact (integral_add_compl
        (MeasurableSet.univ.prod measurableSet_Icc)
        (integrable_periodicPosteriorDensity epsilon)).symm
    rw [hreassemble,
      periodicSheetTube_integral_eq_epsilon_mul_periodicSheetRescaledDensity hepsilon]
    field_simp [ne_of_gt hepsilon]
  have hsum' : Tendsto (fun epsilon : ℝ =>
      (∫ p : ℝ × ℝ, periodicSheetRescaledDensity epsilon p ∂volume) +
        epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
          periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
    simpa using hsum
  apply Tendsto.congr' ?_ hsum'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact (hidentity hepsilon).symm

/-- Positivity of the limiting normalizer is derived from the same physical
sheet evidence box as the finite-noise posterior, not inserted as a property
of a candidate limit density. -/
theorem periodicSheetRescaledLimitDensity_integral_pos :
    0 < ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume := by
  have hlimit := inv_mul_periodicEvidence_tendsto_periodicSheetRescaledLimit
  have hlower : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      2 * Real.exp (-(15 / 8 : ℝ)) ≤ epsilon⁻¹ * periodicEvidence epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    have hevidence := periodicEvidence_lower_linear hepsilon.1 hepsilon.2
    calc
      2 * Real.exp (-(15 / 8 : ℝ)) =
          epsilon⁻¹ * (2 * epsilon * Real.exp (-(15 / 8 : ℝ))) := by
        field_simp [ne_of_gt hepsilon.1]
      _ ≤ epsilon⁻¹ * periodicEvidence epsilon :=
        mul_le_mul_of_nonneg_left hevidence (inv_nonneg.mpr hepsilon.1.le)
  have hle : 2 * Real.exp (-(15 / 8 : ℝ)) ≤
      ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume :=
    ge_of_tendsto hlimit hlower
  exact lt_of_lt_of_le (by positivity) hle

theorem periodicSheetRescaledLimitDensity_nonneg (p : ℝ × ℝ) :
    0 ≤ periodicSheetRescaledLimitDensity p := by
  unfold periodicSheetRescaledLimitDensity
  positivity

theorem continuous_periodicSheetRescaledLimitDensity :
    Continuous periodicSheetRescaledLimitDensity := by
  unfold periodicSheetRescaledLimitDensity
  fun_prop

/-- The named normal-coordinate limit probability density. -/
def periodicSheetRescaledLimitNormalizedDensity (p : ℝ × ℝ) : ℝ :=
  periodicSheetRescaledLimitDensity p /
    ∫ q : ℝ × ℝ, periodicSheetRescaledLimitDensity q ∂volume

theorem periodicSheetRescaledLimitNormalizedDensity_nonneg (p : ℝ × ℝ) :
    0 ≤ periodicSheetRescaledLimitNormalizedDensity p := by
  unfold periodicSheetRescaledLimitNormalizedDensity
  exact div_nonneg (periodicSheetRescaledLimitDensity_nonneg p)
    periodicSheetRescaledLimitDensity_integral_pos.le

theorem continuous_periodicSheetRescaledLimitNormalizedDensity :
    Continuous periodicSheetRescaledLimitNormalizedDensity := by
  unfold periodicSheetRescaledLimitNormalizedDensity
  exact continuous_periodicSheetRescaledLimitDensity.div_const _

theorem integrable_periodicSheetRescaledLimitNormalizedDensity :
    Integrable periodicSheetRescaledLimitNormalizedDensity volume := by
  unfold periodicSheetRescaledLimitNormalizedDensity
  exact integrable_periodicSheetRescaledLimitDensity.div_const _

theorem integral_periodicSheetRescaledLimitNormalizedDensity_eq_one :
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitNormalizedDensity p ∂volume = 1 := by
  unfold periodicSheetRescaledLimitNormalizedDensity
  rw [MeasureTheory.integral_div]
  exact div_self (ne_of_gt periodicSheetRescaledLimitDensity_integral_pos)

/-- The limit is retained as an actual probability measure rather than only a
normalized scalar functional. -/
def periodicSheetRescaledLimitMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal (periodicSheetRescaledLimitNormalizedDensity p))

theorem periodicSheetRescaledLimitMeasure_univ :
    periodicSheetRescaledLimitMeasure Set.univ = 1 := by
  unfold periodicSheetRescaledLimitMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      integrable_periodicSheetRescaledLimitNormalizedDensity
      (Filter.Eventually.of_forall periodicSheetRescaledLimitNormalizedDensity_nonneg),
    integral_periodicSheetRescaledLimitNormalizedDensity_eq_one]
  norm_num

theorem periodicSheetRescaledLimitMeasure_isProbability :
    IsProbabilityMeasure periodicSheetRescaledLimitMeasure :=
  ⟨periodicSheetRescaledLimitMeasure_univ⟩

end

end VPSP.P1PeriodicMixedCodimensionRescaledSheet

#print axioms VPSP.P1PeriodicMixedCodimensionRescaledSheet.periodicSheetRescaledDensity_integral_tendsto
