import Research.NoiseSelectedRectification.P1VariableJacobianTubeChart
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Full posterior-law limit for one noncompact variable-J clean fibre

This module turns the existing `F(x,y)=exp(-x)y` variable-Jacobian chart into
an actual nonlinear Gaussian-posterior limit.  It is deliberately a one-map
instance of the O2 bridge, not a substitute for the countable-stratified
theorem: its globally bijective chart gives a literal tube union and no
cross-stratum incidence problem.

The point of the example is geometric.  The normal scale `exp(-s)` tends to
zero along one end of the noncompact fibre, while the true chart Jacobian is
`exp s`; the proof retains their exact `pi/J` factor through rescaling and
dominated convergence.
-/

namespace VPSP.P1VariableJacobianPosteriorLaw

open Filter Topology MeasureTheory Set
open VPSP.P1VariableJacobianTubeChart
open VPSP.P1TwoVariableTubeJacobian

noncomputable section

/-- Rescale the exact residual coordinate, while keeping the tangential
coordinate fixed.  This is a generic linear map, but is defined here to keep
the variable-J posterior proof independent of the mixed-codimension witness. -/
def exponentialNormalRescaling (epsilon : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, epsilon * p.2)

def exponentialNormalRescalingDerivative (epsilon : ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 0; 0, epsilon]).toContinuousLinearMap

theorem continuous_exponentialNormalRescaling (epsilon : ℝ) :
    Continuous (exponentialNormalRescaling epsilon) := by
  unfold exponentialNormalRescaling
  fun_prop

theorem continuous_exponentialNormalRescaling_parameter (p : ℝ × ℝ) :
    Continuous (fun epsilon : ℝ => exponentialNormalRescaling epsilon p) := by
  unfold exponentialNormalRescaling
  fun_prop

theorem hasFDerivAt_exponentialNormalRescaling (epsilon : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (exponentialNormalRescaling epsilon)
      (exponentialNormalRescalingDerivative epsilon) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => epsilon * q.2)
      (epsilon • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using hsnd.const_mul epsilon
  unfold exponentialNormalRescaling exponentialNormalRescalingDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp [smul_eq_mul]

theorem exponentialNormalRescalingDerivative_det (epsilon : ℝ) :
    (exponentialNormalRescalingDerivative epsilon).det = epsilon := by
  unfold exponentialNormalRescalingDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem exponentialNormalRescaling_bijective {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    Function.Bijective (exponentialNormalRescaling epsilon) := by
  constructor
  · intro p q hpq
    have hfst : p.1 = q.1 := by
      simpa [exponentialNormalRescaling] using congrArg Prod.fst hpq
    have hsnd : epsilon * p.2 = epsilon * q.2 := by
      simpa [exponentialNormalRescaling] using congrArg Prod.snd hpq
    exact Prod.ext hfst (mul_left_cancel₀ hepsilon hsnd)
  · intro x
    refine ⟨(x.1, x.2 / epsilon), ?_⟩
    apply Prod.ext
    · rfl
    · exact mul_div_cancel₀ x.2 hepsilon

/-- The rescaled, charted **actual** density.  The observation likelihood has
already been evaluated at the true nonlinear residual coordinate. -/
def exponentialRescaledDensity (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp p.1 *
    Real.exp (-(p.1 ^ 2 + (Real.exp p.1 * (epsilon * p.2)) ^ 2) / 2) *
      Real.exp (-(p.2 ^ 2) / 2)

/-- The exact limiting density, including the nonconstant `pi/J` factor. -/
def exponentialRescaledLimitDensity (p : ℝ × ℝ) : ℝ :=
  exponentialFibreComplexity p.1 * Real.exp (-(p.2 ^ 2) / 2)

/-- The normal Gaussian factor used by the product majorant. -/
def standardNormalKernel (w : ℝ) : ℝ := Real.exp (-(w ^ 2) / 2)

theorem integrable_standardNormalKernel : Integrable standardNormalKernel volume := by
  convert integrable_exponentialNormalLikelihood (epsilon := (1 : ℝ)) (by norm_num) using 1
  funext w
  unfold standardNormalKernel exponentialNormalLikelihood
  congr 1
  ring

theorem exponentialRescaledDensity_nonneg (epsilon : ℝ) (p : ℝ × ℝ) :
    0 ≤ exponentialRescaledDensity epsilon p := by
  unfold exponentialRescaledDensity
  positivity

theorem exponentialRescaledLimitDensity_nonneg (p : ℝ × ℝ) :
    0 ≤ exponentialRescaledLimitDensity p := by
  unfold exponentialRescaledLimitDensity exponentialFibreComplexity
  positivity

/-- The nonlinear rescaled density is controlled by the actual `pi/J` limit
density.  No linear surrogate and no supplied branchwise envelope occur. -/
theorem exponentialRescaledDensity_le_limitDensity (epsilon : ℝ) (p : ℝ × ℝ) :
    exponentialRescaledDensity epsilon p ≤ exponentialRescaledLimitDensity p := by
  unfold exponentialRescaledDensity exponentialRescaledLimitDensity
    exponentialFibreComplexity
  have hfactor : Real.exp (-((Real.exp p.1 * (epsilon * p.2)) ^ 2) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (Real.exp p.1 * (epsilon * p.2))]
  have hsplit :
      Real.exp (-(p.1 ^ 2 + (Real.exp p.1 * (epsilon * p.2)) ^ 2) / 2) =
        Real.exp (-(p.1 ^ 2) / 2) *
          Real.exp (-((Real.exp p.1 * (epsilon * p.2)) ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hprefix : 0 ≤ Real.exp p.1 * Real.exp (-(p.1 ^ 2) / 2) *
      Real.exp (-(p.2 ^ 2) / 2) := by positivity
  calc
    Real.exp p.1 *
        (Real.exp (-(p.1 ^ 2) / 2) *
          Real.exp (-((Real.exp p.1 * (epsilon * p.2)) ^ 2) / 2)) *
          Real.exp (-(p.2 ^ 2) / 2) =
      (Real.exp p.1 * Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2) / 2)) *
          Real.exp (-((Real.exp p.1 * (epsilon * p.2)) ^ 2) / 2) := by ring
    _ ≤ (Real.exp p.1 * Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2) / 2)) * 1 :=
      mul_le_mul_of_nonneg_left hfactor hprefix
    _ = Real.exp p.1 * Real.exp (-(p.1 ^ 2) / 2) *
      Real.exp (-(p.2 ^ 2) / 2) := by ring

theorem integrable_exponentialRescaledLimitDensity :
    Integrable exponentialRescaledLimitDensity volume := by
  unfold exponentialRescaledLimitDensity
  rw [Measure.volume_eq_prod]
  exact integrable_exponentialFibreComplexity.mul_prod integrable_standardNormalKernel

theorem continuous_exponentialRescaledDensity (epsilon : ℝ) :
    Continuous (exponentialRescaledDensity epsilon) := by
  unfold exponentialRescaledDensity
  fun_prop

theorem exponentialRescaledDensity_tendsto (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => exponentialRescaledDensity epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (exponentialRescaledLimitDensity p)) := by
  have hcontinuous : Continuous (fun epsilon : ℝ => exponentialRescaledDensity epsilon p) := by
    unfold exponentialRescaledDensity
    fun_prop
  have hsource : Tendsto (fun epsilon : ℝ => epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htendsto := hcontinuous.continuousAt.tendsto.comp hsource
  have hzero : exponentialRescaledDensity 0 p = exponentialRescaledLimitDensity p := by
    simp [exponentialRescaledDensity, exponentialRescaledLimitDensity,
      exponentialFibreComplexity]
  simpa only [Function.comp_def, hzero] using htendsto

theorem integrable_exponentialRescaledDensity {epsilon : ℝ} :
    Integrable (exponentialRescaledDensity epsilon) volume := by
  refine integrable_exponentialRescaledLimitDensity.mono'
    (continuous_exponentialRescaledDensity epsilon).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (exponentialRescaledDensity_nonneg epsilon p)]
  exact exponentialRescaledDensity_le_limitDensity epsilon p

/-- Dominated convergence at the actual noncompact variable-J density. -/
theorem exponentialRescaledDensity_integral_tendsto :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      exponentialRescaledDensity epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, exponentialRescaledLimitDensity p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence exponentialRescaledLimitDensity
  · filter_upwards [self_mem_nhdsWithin] with epsilon _
    exact (integrable_exponentialRescaledDensity (epsilon := epsilon)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon _
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (exponentialRescaledDensity_nonneg epsilon p)]
      exact exponentialRescaledDensity_le_limitDensity epsilon p
  · exact integrable_exponentialRescaledLimitDensity
  · exact Filter.Eventually.of_forall exponentialRescaledDensity_tendsto

/-- The limiting density is continuous; together with its everywhere-positive
value this makes the normalizing constant a theorem, rather than an implicit
denominator assumption. -/
theorem continuous_exponentialRescaledLimitDensity :
    Continuous exponentialRescaledLimitDensity := by
  unfold exponentialRescaledLimitDensity exponentialFibreComplexity
  fun_prop

theorem exponentialRescaledDensity_integral_pos (epsilon : ℝ) :
    0 < ∫ p : ℝ × ℝ, exponentialRescaledDensity epsilon p ∂volume := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := (0, 0))
    (continuous_exponentialRescaledDensity epsilon)
    (integrable_exponentialRescaledDensity (epsilon := epsilon))
    (fun p => exponentialRescaledDensity_nonneg epsilon p) ?_
  exact ne_of_gt (by
    unfold exponentialRescaledDensity
    positivity)

theorem exponentialRescaledLimitDensity_integral_pos :
    0 < ∫ p : ℝ × ℝ, exponentialRescaledLimitDensity p ∂volume := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := (0, 0))
    continuous_exponentialRescaledLimitDensity
    integrable_exponentialRescaledLimitDensity
    (fun p => exponentialRescaledLimitDensity_nonneg p) ?_
  exact ne_of_gt (by
    unfold exponentialRescaledLimitDensity exponentialFibreComplexity
    positivity)

/-- The ambient evidence is intentionally defined from the actual nonlinear
likelihood, not from the already-rescaled coordinate density. -/
def exponentialEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, exponentialAmbientLikelihood epsilon x ∂volume

/-- The genuine normalized ambient posterior density. -/
def exponentialPosteriorWeight (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  exponentialAmbientLikelihood epsilon x / exponentialEvidence epsilon

/-- A bounded observable of the complete rescaled normal-coordinate law. -/
def exponentialRescaledObservableDensity
    (test : ℝ × ℝ → ℝ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  test p * exponentialRescaledDensity epsilon p

/-- The candidate observable density for the limiting rescaled law. -/
def exponentialRescaledLimitObservableDensity
    (test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  test p * exponentialRescaledLimitDensity p

/-- Exact identification of the nonlinear chart density after the normal
rescaling.  This is where both the original nonconstant chart determinant and
the `epsilon` Jacobian are kept visible. -/
theorem exponentialCoordinateLikelihood_after_normalRescaling
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    exponentialCoordinateLikelihood epsilon (exponentialNormalRescaling epsilon p) =
      exponentialRescaledDensity epsilon p := by
  unfold exponentialCoordinateLikelihood exponentialNormalLikelihood
    exponentialNormalRescaling exponentialRescaledDensity
  congr 2
  field_simp [ne_of_gt hepsilon]

/-- Exact evidence COV for the globally bijective nonlinear chart followed by
the normal rescaling.  Thus the displayed `pi / J` density is derived from the
ambient posterior evidence, not used as an assumed proxy. -/
theorem exponentialEvidence_eq_epsilon_mul_rescaledIntegral
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    exponentialEvidence epsilon =
      epsilon * ∫ p : ℝ × ℝ, exponentialRescaledDensity epsilon p ∂volume := by
  unfold exponentialEvidence
  calc
    ∫ x : ℝ × ℝ, exponentialAmbientLikelihood epsilon x ∂volume =
        ∫ z : ℝ × ℝ, exponentialCoordinateLikelihood epsilon z ∂volume := by
      calc
        ∫ x : ℝ × ℝ, exponentialAmbientLikelihood epsilon x ∂volume =
            ∫ z : ℝ × ℝ,
              |(exponentialTubeCoordinateDerivative z).det| *
                exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z) ∂volume :=
          integral_eq_integral_abs_det_fderiv_mul
            exponentialTubeCoordinate exponentialTubeCoordinateDerivative
            hasFDerivAt_exponentialTubeCoordinate exponentialTubeCoordinate_bijective
            (exponentialAmbientLikelihood epsilon)
        _ = ∫ z : ℝ × ℝ, exponentialCoordinateLikelihood epsilon z ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [abs_of_pos (exponentialTubeCoordinateDerivative_det_pos z)]
          exact (exponentialCoordinateLikelihood_eq_chartedAmbient epsilon z).symm
    _ = ∫ p : ℝ × ℝ,
        |(exponentialNormalRescalingDerivative epsilon).det| *
          exponentialCoordinateLikelihood epsilon (exponentialNormalRescaling epsilon p) ∂volume :=
      integral_eq_integral_abs_det_fderiv_mul
        (exponentialNormalRescaling epsilon)
        (fun _ => exponentialNormalRescalingDerivative epsilon)
        (fun p => hasFDerivAt_exponentialNormalRescaling epsilon p)
        (exponentialNormalRescaling_bijective (ne_of_gt hepsilon))
        (exponentialCoordinateLikelihood epsilon)
    _ = ∫ p : ℝ × ℝ, epsilon * exponentialRescaledDensity epsilon p ∂volume := by
      apply integral_congr_ae
      filter_upwards with p
      rw [exponentialNormalRescalingDerivative_det, abs_of_pos hepsilon,
        exponentialCoordinateLikelihood_after_normalRescaling hepsilon]
    _ = epsilon * ∫ p : ℝ × ℝ, exponentialRescaledDensity epsilon p ∂volume := by
      rw [MeasureTheory.integral_const_mul]

theorem exponentialEvidence_pos {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < exponentialEvidence epsilon := by
  rw [exponentialEvidence_eq_epsilon_mul_rescaledIntegral hepsilon]
  exact mul_pos hepsilon (exponentialRescaledDensity_integral_pos epsilon)

/-- The evidence has the true codimension-one rescaled limit. -/
theorem inv_mul_exponentialEvidence_tendsto_rescaledLimit :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ * exponentialEvidence epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, exponentialRescaledLimitDensity p ∂volume)) := by
  have hlimit := exponentialRescaledDensity_integral_tendsto
  apply Tendsto.congr' ?_ hlimit
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  symm
  calc
    epsilon⁻¹ * exponentialEvidence epsilon =
        epsilon⁻¹ * (epsilon * ∫ p : ℝ × ℝ,
          exponentialRescaledDensity epsilon p ∂volume) := by
      rw [exponentialEvidence_eq_epsilon_mul_rescaledIntegral hepsilon_pos]
    _ = ∫ p : ℝ × ℝ, exponentialRescaledDensity epsilon p ∂volume := by
      field_simp [ne_of_gt hepsilon_pos]

theorem integrable_exponentialRescaledObservableDensity
    {epsilon bound : ℝ} (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (exponentialRescaledObservableDensity test epsilon) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (exponentialRescaledObservableDensity test epsilon) volume := by
    unfold exponentialRescaledObservableDensity
    exact hcontinuous.aestronglyMeasurable.mul
      (integrable_exponentialRescaledDensity (epsilon := epsilon)).aestronglyMeasurable
  refine (integrable_exponentialRescaledLimitDensity.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold exponentialRescaledObservableDensity
  rw [norm_mul, Real.norm_of_nonneg (exponentialRescaledDensity_nonneg epsilon p)]
  exact mul_le_mul (hbound p) (exponentialRescaledDensity_le_limitDensity epsilon p)
    (exponentialRescaledDensity_nonneg epsilon p) hbound_nonneg

theorem integrable_exponentialRescaledLimitObservableDensity
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (exponentialRescaledLimitObservableDensity test) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (exponentialRescaledLimitObservableDensity test) volume := by
    unfold exponentialRescaledLimitObservableDensity
    exact hcontinuous.aestronglyMeasurable.mul
      continuous_exponentialRescaledLimitDensity.aestronglyMeasurable
  refine (integrable_exponentialRescaledLimitDensity.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold exponentialRescaledLimitObservableDensity
  rw [norm_mul, Real.norm_of_nonneg (exponentialRescaledLimitDensity_nonneg p)]
  exact mul_le_mul (hbound p) le_rfl
    (exponentialRescaledLimitDensity_nonneg p) hbound_nonneg

/-- DCT for every bounded continuous observable of the full rescaled
coordinate, under the same noncompact `pi / J` density. -/
theorem exponentialRescaledObservableDensity_integral_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, exponentialRescaledObservableDensity test epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        exponentialRescaledLimitObservableDensity test p ∂volume)) := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => bound * exponentialRescaledLimitDensity p)
  · filter_upwards [self_mem_nhdsWithin] with epsilon _
    exact (integrable_exponentialRescaledObservableDensity test hcontinuous hbound).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon _
    exact Filter.Eventually.of_forall fun p => by
      unfold exponentialRescaledObservableDensity
      rw [norm_mul, Real.norm_of_nonneg (exponentialRescaledDensity_nonneg epsilon p)]
      exact mul_le_mul (hbound p) (exponentialRescaledDensity_le_limitDensity epsilon p)
        (exponentialRescaledDensity_nonneg epsilon p) hbound_nonneg
  · exact integrable_exponentialRescaledLimitDensity.const_mul bound
  · exact Filter.Eventually.of_forall fun p => by
      simpa [exponentialRescaledObservableDensity,
        exponentialRescaledLimitObservableDensity] using
        (tendsto_const_nhds.mul (exponentialRescaledDensity_tendsto p))

/-- The actual ambient-to-rescaled coordinate map: first take the nonlinear
chart inverse, then divide only the true residual coordinate by `epsilon`. -/
def exponentialRescaledAmbientCoordinate (epsilon : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((exponentialTubeInverse x).1, (exponentialTubeInverse x).2 / epsilon)

theorem exponentialRescaledAmbientCoordinate_after_tube
    (epsilon : ℝ) (z : ℝ × ℝ) :
    exponentialRescaledAmbientCoordinate epsilon (exponentialTubeCoordinate z) =
      (z.1, z.2 / epsilon) := by
  unfold exponentialRescaledAmbientCoordinate
  rw [exponentialTubeInverse_coordinate]

theorem exponentialRescaledAmbientCoordinate_after_normalRescaling
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    exponentialRescaledAmbientCoordinate epsilon
      (exponentialTubeCoordinate (exponentialNormalRescaling epsilon p)) = p := by
  rw [exponentialRescaledAmbientCoordinate_after_tube]
  unfold exponentialNormalRescaling
  apply Prod.ext
  · rfl
  · field_simp [ne_of_gt hepsilon]

theorem exponentialAmbientLikelihood_nonneg (epsilon : ℝ) (x : ℝ × ℝ) :
    0 ≤ exponentialAmbientLikelihood epsilon x := by
  unfold exponentialAmbientLikelihood
  positivity

theorem continuous_exponentialRescaledAmbientCoordinate (epsilon : ℝ) :
    Continuous (exponentialRescaledAmbientCoordinate epsilon) := by
  unfold exponentialRescaledAmbientCoordinate exponentialTubeInverse
  fun_prop

theorem integrable_exponentialAmbientObservable
    {epsilon bound : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (fun x : ℝ × ℝ =>
      test (exponentialRescaledAmbientCoordinate epsilon x) *
        exponentialAmbientLikelihood epsilon x) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ =>
      test (exponentialRescaledAmbientCoordinate epsilon x) *
        exponentialAmbientLikelihood epsilon x) volume :=
    ((hcontinuous.comp (continuous_exponentialRescaledAmbientCoordinate epsilon)).aestronglyMeasurable.mul
      (integrable_exponentialAmbientLikelihood hepsilon).aestronglyMeasurable)
  refine ((integrable_exponentialAmbientLikelihood hepsilon).const_mul bound).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (exponentialAmbientLikelihood_nonneg epsilon x)]
  exact mul_le_mul (hbound (exponentialRescaledAmbientCoordinate epsilon x)) le_rfl
    (exponentialAmbientLikelihood_nonneg epsilon x) hbound_nonneg

/-- Exact two-stage COV for a complete rescaled observable of the actual
ambient nonlinear likelihood.  The source term is not replaced by a
coordinate surrogate: the first equality uses the genuine tube Jacobian and
the second one uses the normal `epsilon` Jacobian. -/
theorem exponentialAmbientObservable_integral_eq_epsilon_mul_rescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (test : ℝ × ℝ → ℝ) :
    (∫ x : ℝ × ℝ,
      test (exponentialRescaledAmbientCoordinate epsilon x) *
        exponentialAmbientLikelihood epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        exponentialRescaledObservableDensity test epsilon p ∂volume := by
  calc
    ∫ x : ℝ × ℝ,
        test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialAmbientLikelihood epsilon x ∂volume =
      ∫ z : ℝ × ℝ,
        |(exponentialTubeCoordinateDerivative z).det| *
          (test (exponentialRescaledAmbientCoordinate epsilon
            (exponentialTubeCoordinate z)) *
            exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) ∂volume :=
      integral_eq_integral_abs_det_fderiv_mul
        exponentialTubeCoordinate exponentialTubeCoordinateDerivative
        hasFDerivAt_exponentialTubeCoordinate exponentialTubeCoordinate_bijective
        (fun x => test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialAmbientLikelihood epsilon x)
    _ = ∫ z : ℝ × ℝ,
        test (z.1, z.2 / epsilon) * exponentialCoordinateLikelihood epsilon z ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [exponentialRescaledAmbientCoordinate_after_tube,
        abs_of_pos (exponentialTubeCoordinateDerivative_det_pos z)]
      calc
        (exponentialTubeCoordinateDerivative z).det *
            (test (z.1, z.2 / epsilon) *
              exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) =
            test (z.1, z.2 / epsilon) *
              ((exponentialTubeCoordinateDerivative z).det *
                exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) := by ring
        _ = test (z.1, z.2 / epsilon) * exponentialCoordinateLikelihood epsilon z := by
          rw [← exponentialCoordinateLikelihood_eq_chartedAmbient]
    _ = ∫ p : ℝ × ℝ,
        |(exponentialNormalRescalingDerivative epsilon).det| *
          (test ((exponentialNormalRescaling epsilon p).1,
            (exponentialNormalRescaling epsilon p).2 / epsilon) *
            exponentialCoordinateLikelihood epsilon
              (exponentialNormalRescaling epsilon p)) ∂volume :=
      integral_eq_integral_abs_det_fderiv_mul
        (exponentialNormalRescaling epsilon)
        (fun _ => exponentialNormalRescalingDerivative epsilon)
        (fun p => hasFDerivAt_exponentialNormalRescaling epsilon p)
        (exponentialNormalRescaling_bijective (ne_of_gt hepsilon))
        (fun z => test (z.1, z.2 / epsilon) * exponentialCoordinateLikelihood epsilon z)
    _ = ∫ p : ℝ × ℝ,
        epsilon * (test p * exponentialRescaledDensity epsilon p) ∂volume := by
      apply integral_congr_ae
      filter_upwards with p
      rw [exponentialNormalRescalingDerivative_det, abs_of_pos hepsilon,
        exponentialCoordinateLikelihood_after_normalRescaling hepsilon]
      unfold exponentialNormalRescaling
      field_simp [ne_of_gt hepsilon]
    _ = epsilon * ∫ p : ℝ × ℝ,
        exponentialRescaledObservableDensity test epsilon p ∂volume := by
      rw [MeasureTheory.integral_const_mul]
      rfl

/-- The rescaled numerator of the actual ambient posterior has the DCT
limit for every bounded continuous test. -/
theorem inv_mul_exponentialAmbientObservable_integral_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x : ℝ × ℝ,
        test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialAmbientLikelihood epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        exponentialRescaledLimitObservableDensity test p ∂volume)) := by
  have hlimit := exponentialRescaledObservableDensity_integral_tendsto
    test hcontinuous bound hbound
  apply Tendsto.congr' ?_ hlimit
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  calc
    ∫ p : ℝ × ℝ, exponentialRescaledObservableDensity test epsilon p ∂volume =
        epsilon⁻¹ * (∫ x : ℝ × ℝ,
          test (exponentialRescaledAmbientCoordinate epsilon x) *
            exponentialAmbientLikelihood epsilon x ∂volume) := by
      rw [exponentialAmbientObservable_integral_eq_epsilon_mul_rescaled hepsilon_pos]
      field_simp [ne_of_gt hepsilon_pos]

/-- The normalized noncompact `pi/J` density is represented as an actual
probability measure, so the final theorem is a law statement rather than an
unnamed quotient functional. -/
def exponentialRescaledLimitNormalizedDensity (p : ℝ × ℝ) : ℝ :=
  exponentialRescaledLimitDensity p /
    ∫ q : ℝ × ℝ, exponentialRescaledLimitDensity q ∂volume

theorem exponentialRescaledLimitNormalizedDensity_nonneg (p : ℝ × ℝ) :
    0 ≤ exponentialRescaledLimitNormalizedDensity p := by
  unfold exponentialRescaledLimitNormalizedDensity
  exact div_nonneg (exponentialRescaledLimitDensity_nonneg p)
    exponentialRescaledLimitDensity_integral_pos.le

theorem continuous_exponentialRescaledLimitNormalizedDensity :
    Continuous exponentialRescaledLimitNormalizedDensity := by
  unfold exponentialRescaledLimitNormalizedDensity
  exact continuous_exponentialRescaledLimitDensity.div_const _

theorem integrable_exponentialRescaledLimitNormalizedDensity :
    Integrable exponentialRescaledLimitNormalizedDensity volume := by
  unfold exponentialRescaledLimitNormalizedDensity
  exact integrable_exponentialRescaledLimitDensity.div_const _

theorem integral_exponentialRescaledLimitNormalizedDensity_eq_one :
    ∫ p : ℝ × ℝ, exponentialRescaledLimitNormalizedDensity p ∂volume = 1 := by
  unfold exponentialRescaledLimitNormalizedDensity
  rw [MeasureTheory.integral_div]
  exact div_self (ne_of_gt exponentialRescaledLimitDensity_integral_pos)

def exponentialRescaledLimitMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal (exponentialRescaledLimitNormalizedDensity p))

theorem exponentialRescaledLimitMeasure_univ : exponentialRescaledLimitMeasure Set.univ = 1 := by
  unfold exponentialRescaledLimitMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      integrable_exponentialRescaledLimitNormalizedDensity
      (Filter.Eventually.of_forall exponentialRescaledLimitNormalizedDensity_nonneg),
    integral_exponentialRescaledLimitNormalizedDensity_eq_one]
  norm_num

theorem exponentialRescaledLimitMeasure_isProbability :
    IsProbabilityMeasure exponentialRescaledLimitMeasure :=
  ⟨exponentialRescaledLimitMeasure_univ⟩

def exponentialRescaledLimitProbability : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨exponentialRescaledLimitMeasure, exponentialRescaledLimitMeasure_isProbability⟩

theorem integral_test_exponentialRescaledLimitMeasure (test : ℝ × ℝ → ℝ) :
    (∫ p : ℝ × ℝ, test p ∂exponentialRescaledLimitMeasure) =
      (∫ p : ℝ × ℝ,
        exponentialRescaledLimitObservableDensity test p ∂volume) /
        (∫ p : ℝ × ℝ, exponentialRescaledLimitDensity p ∂volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (exponentialRescaledLimitNormalizedDensity p)) :=
    (ENNReal.continuous_ofReal.comp
      continuous_exponentialRescaledLimitNormalizedDensity).measurable
  have hfinite : ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal (exponentialRescaledLimitNormalizedDensity p) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold exponentialRescaledLimitMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
  have htoReal : ∀ p : ℝ × ℝ,
      (ENNReal.ofReal (exponentialRescaledLimitNormalizedDensity p)).toReal =
        exponentialRescaledLimitNormalizedDensity p := fun p =>
    ENNReal.toReal_ofReal (exponentialRescaledLimitNormalizedDensity_nonneg p)
  simp_rw [htoReal, smul_eq_mul]
  unfold exponentialRescaledLimitObservableDensity
  rw [← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  unfold exponentialRescaledLimitNormalizedDensity
  ring

/-- **Actual rescaled posterior-law test theorem.**  Every bounded continuous
test of the nonlinear chart inverse with its normal coordinate rescaled by
`epsilon` converges under the normalized *ambient* posterior.  The theorem
therefore validates the full posterior law for this noncompact, nonconstant-J
clean-fibre model rather than merely a coordinate density calculation. -/
theorem exponentialPosteriorWeight_rescaled_test_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x : ℝ × ℝ,
        test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ,
        exponentialRescaledLimitObservableDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, exponentialRescaledLimitDensity p ∂volume)) := by
  have hnum := inv_mul_exponentialAmbientObservable_integral_tendsto
    test hcontinuous bound hbound
  have hden := inv_mul_exponentialEvidence_tendsto_rescaledLimit
  have hden_ne : (∫ p : ℝ × ℝ, exponentialRescaledLimitDensity p ∂volume) ≠ 0 :=
    ne_of_gt exponentialRescaledLimitDensity_integral_pos
  have hquot := hnum.div hden hden_ne
  apply Tendsto.congr' ?_ hquot
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  symm
  calc
    ∫ x : ℝ × ℝ,
        test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialPosteriorWeight epsilon x ∂volume =
      ∫ x : ℝ × ℝ,
        (test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialAmbientLikelihood epsilon x) /
          exponentialEvidence epsilon ∂volume := by
        unfold exponentialPosteriorWeight
        apply integral_congr_ae
        filter_upwards with x
        ring
    _ = (∫ x : ℝ × ℝ,
        test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialAmbientLikelihood epsilon x ∂volume) /
          exponentialEvidence epsilon := by
        rw [MeasureTheory.integral_div]
    _ = (epsilon⁻¹ * ∫ x : ℝ × ℝ,
        test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialAmbientLikelihood epsilon x ∂volume) /
          (epsilon⁻¹ * exponentialEvidence epsilon) := by
        field_simp [ne_of_gt hepsilon_pos, (exponentialEvidence_pos hepsilon_pos).ne']

/-- Named probability-law form of the preceding theorem.  Bounded continuous
tests include the bounded-Lipschitz class required by the O2 topology. -/
theorem exponentialPosteriorWeight_rescaled_test_tendsto_limitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x : ℝ × ℝ,
        test (exponentialRescaledAmbientCoordinate epsilon x) *
          exponentialPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, test p ∂exponentialRescaledLimitMeasure)) := by
  rw [integral_test_exponentialRescaledLimitMeasure]
  exact exponentialPosteriorWeight_rescaled_test_tendsto test hcontinuous bound hbound

/-- The de-rescaled limit map sends every normal coordinate to the actual
clean fibre.  It is intentionally defined on the full rescaled space before
pushing the limiting probability law forward. -/
def exponentialAmbientLimitMap (p : ℝ × ℝ) : ℝ × ℝ :=
  exponentialTubeCoordinate (p.1, 0)

theorem continuous_exponentialTubeCoordinate : Continuous exponentialTubeCoordinate := by
  unfold exponentialTubeCoordinate
  fun_prop

theorem continuous_exponentialAmbientLimitMap :
    Continuous exponentialAmbientLimitMap := by
  unfold exponentialAmbientLimitMap
  exact continuous_exponentialTubeCoordinate.comp (by fun_prop)

/-- The literal ambient probability law selected by the noncompact clean
fibre.  This is a pushforward of the already-normalized rescaled law, not an
informal "set epsilon to zero" density. -/
def exponentialAmbientLimitMeasure : Measure (ℝ × ℝ) :=
  Measure.map exponentialAmbientLimitMap exponentialRescaledLimitMeasure

theorem exponentialAmbientLimitMeasure_isProbability :
    IsProbabilityMeasure exponentialAmbientLimitMeasure := by
  unfold exponentialAmbientLimitMeasure
  letI : IsProbabilityMeasure exponentialRescaledLimitMeasure :=
    exponentialRescaledLimitMeasure_isProbability
  exact Measure.isProbabilityMeasure_map
    continuous_exponentialAmbientLimitMap.measurable.aemeasurable

def exponentialAmbientLimitProbability : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨exponentialAmbientLimitMeasure, exponentialAmbientLimitMeasure_isProbability⟩

theorem integral_test_exponentialAmbientLimitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test) :
    (∫ x : ℝ × ℝ, test x ∂exponentialAmbientLimitMeasure) =
      (∫ p : ℝ × ℝ,
        test (exponentialAmbientLimitMap p) ∂exponentialRescaledLimitMeasure) := by
  unfold exponentialAmbientLimitMeasure
  exact integral_map continuous_exponentialAmbientLimitMap.measurable.aemeasurable
    hcontinuous.aestronglyMeasurable

def exponentialDeRescaledObservableDensity
    (test : ℝ × ℝ → ℝ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  test (exponentialTubeCoordinate (exponentialNormalRescaling epsilon p)) *
    exponentialRescaledDensity epsilon p

def exponentialDeRescaledLimitObservableDensity
    (test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  test (exponentialAmbientLimitMap p) * exponentialRescaledLimitDensity p

theorem integrable_exponentialDeRescaledObservableDensity
    {epsilon bound : ℝ} (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ x, ‖test x‖ ≤ bound) :
    Integrable (exponentialDeRescaledObservableDensity test epsilon) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (exponentialDeRescaledObservableDensity test epsilon) volume := by
    unfold exponentialDeRescaledObservableDensity
    exact (hcontinuous.comp
      (continuous_exponentialTubeCoordinate.comp
        (continuous_exponentialNormalRescaling epsilon))).aestronglyMeasurable.mul
        (integrable_exponentialRescaledDensity (epsilon := epsilon)).aestronglyMeasurable
  refine (integrable_exponentialRescaledLimitDensity.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold exponentialDeRescaledObservableDensity
  rw [norm_mul, Real.norm_of_nonneg (exponentialRescaledDensity_nonneg epsilon p)]
  exact mul_le_mul (hbound (exponentialTubeCoordinate (exponentialNormalRescaling epsilon p)))
    (exponentialRescaledDensity_le_limitDensity epsilon p)
    (exponentialRescaledDensity_nonneg epsilon p) hbound_nonneg

theorem deRescaledTest_tendsto (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ =>
      test (exponentialTubeCoordinate (exponentialNormalRescaling epsilon p)))
      (𝓝[>] (0 : ℝ)) (𝓝 (test (exponentialAmbientLimitMap p))) := by
  have hcontinuous_eps : Continuous (fun epsilon : ℝ =>
      test (exponentialTubeCoordinate (exponentialNormalRescaling epsilon p))) := by
    exact hcontinuous.comp (continuous_exponentialTubeCoordinate.comp
      (continuous_exponentialNormalRescaling_parameter p))
  have hsource : Tendsto (fun epsilon : ℝ => epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htendsto := hcontinuous_eps.continuousAt.tendsto.comp hsource
  have hzero :
      test (exponentialTubeCoordinate (exponentialNormalRescaling 0 p)) =
        test (exponentialAmbientLimitMap p) := by
    unfold exponentialNormalRescaling exponentialAmbientLimitMap
    norm_num
  simpa only [Function.comp_def, hzero] using htendsto

/-- Dominated convergence for the epsilon-dependent de-rescaling map.  The
proof uses a common density bound and proves pointwise convergence explicitly;
it is not an application of a fixed-map continuous-mapping theorem. -/
theorem exponentialDeRescaledObservableDensity_integral_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x, ‖test x‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, exponentialDeRescaledObservableDensity test epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        exponentialDeRescaledLimitObservableDensity test p ∂volume)) := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => bound * exponentialRescaledLimitDensity p)
  · filter_upwards [self_mem_nhdsWithin] with epsilon _
    exact (integrable_exponentialDeRescaledObservableDensity test hcontinuous hbound).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon _
    exact Filter.Eventually.of_forall fun p => by
      unfold exponentialDeRescaledObservableDensity
      rw [norm_mul, Real.norm_of_nonneg (exponentialRescaledDensity_nonneg epsilon p)]
      exact mul_le_mul
        (hbound (exponentialTubeCoordinate (exponentialNormalRescaling epsilon p)))
        (exponentialRescaledDensity_le_limitDensity epsilon p)
        (exponentialRescaledDensity_nonneg epsilon p) hbound_nonneg
  · exact integrable_exponentialRescaledLimitDensity.const_mul bound
  · exact Filter.Eventually.of_forall fun p => by
      unfold exponentialDeRescaledObservableDensity
        exponentialDeRescaledLimitObservableDensity
      exact (deRescaledTest_tendsto test hcontinuous p).mul
        (exponentialRescaledDensity_tendsto p)

/-- Exact COV for an unrescaled ambient observable.  It is the same two-stage
Jacobian calculation as the rescaled law, but now retains the genuinely
epsilon-dependent ambient test position. -/
theorem exponentialAmbientTest_integral_eq_epsilon_mul_deRescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (test : ℝ × ℝ → ℝ) :
    (∫ x : ℝ × ℝ, test x * exponentialAmbientLikelihood epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        exponentialDeRescaledObservableDensity test epsilon p ∂volume := by
  calc
    ∫ x : ℝ × ℝ, test x * exponentialAmbientLikelihood epsilon x ∂volume =
      ∫ z : ℝ × ℝ,
        |(exponentialTubeCoordinateDerivative z).det| *
          (test (exponentialTubeCoordinate z) *
            exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) ∂volume :=
      integral_eq_integral_abs_det_fderiv_mul
        exponentialTubeCoordinate exponentialTubeCoordinateDerivative
        hasFDerivAt_exponentialTubeCoordinate exponentialTubeCoordinate_bijective
        (fun x => test x * exponentialAmbientLikelihood epsilon x)
    _ = ∫ z : ℝ × ℝ,
        test (exponentialTubeCoordinate z) * exponentialCoordinateLikelihood epsilon z ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [abs_of_pos (exponentialTubeCoordinateDerivative_det_pos z)]
      calc
        (exponentialTubeCoordinateDerivative z).det *
            (test (exponentialTubeCoordinate z) *
              exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) =
            test (exponentialTubeCoordinate z) *
              ((exponentialTubeCoordinateDerivative z).det *
                exponentialAmbientLikelihood epsilon (exponentialTubeCoordinate z)) := by ring
        _ = test (exponentialTubeCoordinate z) * exponentialCoordinateLikelihood epsilon z := by
          rw [← exponentialCoordinateLikelihood_eq_chartedAmbient]
    _ = ∫ p : ℝ × ℝ,
        |(exponentialNormalRescalingDerivative epsilon).det| *
          (test (exponentialTubeCoordinate (exponentialNormalRescaling epsilon p)) *
            exponentialCoordinateLikelihood epsilon
              (exponentialNormalRescaling epsilon p)) ∂volume :=
      integral_eq_integral_abs_det_fderiv_mul
        (exponentialNormalRescaling epsilon)
        (fun _ => exponentialNormalRescalingDerivative epsilon)
        (fun p => hasFDerivAt_exponentialNormalRescaling epsilon p)
        (exponentialNormalRescaling_bijective (ne_of_gt hepsilon))
        (fun z => test (exponentialTubeCoordinate z) * exponentialCoordinateLikelihood epsilon z)
    _ = ∫ p : ℝ × ℝ,
        epsilon * exponentialDeRescaledObservableDensity test epsilon p ∂volume := by
      apply integral_congr_ae
      filter_upwards with p
      rw [exponentialNormalRescalingDerivative_det, abs_of_pos hepsilon,
        exponentialCoordinateLikelihood_after_normalRescaling hepsilon]
      rfl
    _ = epsilon * ∫ p : ℝ × ℝ,
        exponentialDeRescaledObservableDensity test epsilon p ∂volume := by
      rw [MeasureTheory.integral_const_mul]

theorem integrable_exponentialAmbientTest
    {epsilon bound : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ x, ‖test x‖ ≤ bound) :
    Integrable (fun x : ℝ × ℝ => test x * exponentialAmbientLikelihood epsilon x) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ × ℝ => test x * exponentialAmbientLikelihood epsilon x) volume :=
    (hcontinuous.aestronglyMeasurable.mul
      (integrable_exponentialAmbientLikelihood hepsilon).aestronglyMeasurable)
  refine ((integrable_exponentialAmbientLikelihood hepsilon).const_mul bound).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (exponentialAmbientLikelihood_nonneg epsilon x)]
  exact mul_le_mul (hbound x) le_rfl (exponentialAmbientLikelihood_nonneg epsilon x)
    hbound_nonneg

theorem inv_mul_exponentialAmbientTest_integral_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x, ‖test x‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x : ℝ × ℝ, test x * exponentialAmbientLikelihood epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        exponentialDeRescaledLimitObservableDensity test p ∂volume)) := by
  have hlimit := exponentialDeRescaledObservableDensity_integral_tendsto
    test hcontinuous bound hbound
  apply Tendsto.congr' ?_ hlimit
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  calc
    ∫ p : ℝ × ℝ, exponentialDeRescaledObservableDensity test epsilon p ∂volume =
        epsilon⁻¹ * (∫ x : ℝ × ℝ,
          test x * exponentialAmbientLikelihood epsilon x ∂volume) := by
      rw [exponentialAmbientTest_integral_eq_epsilon_mul_deRescaled hepsilon_pos]
      field_simp [ne_of_gt hepsilon_pos]

theorem integral_deRescaledLimitObservable_eq_ambientLimitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test) :
    (∫ p : ℝ × ℝ,
      exponentialDeRescaledLimitObservableDensity test p ∂volume) /
        (∫ p : ℝ × ℝ, exponentialRescaledLimitDensity p ∂volume) =
      ∫ x : ℝ × ℝ, test x ∂exponentialAmbientLimitMeasure := by
  rw [integral_test_exponentialAmbientLimitMeasure test hcontinuous,
    integral_test_exponentialRescaledLimitMeasure]
  unfold exponentialDeRescaledLimitObservableDensity
    exponentialRescaledLimitObservableDensity exponentialAmbientLimitMap
  rfl

/-- **Unrescaled ambient posterior-law theorem.**  The real posterior for
`F(x,y)=exp(-x)y` converges on every bounded continuous—and hence every
bounded-Lipschitz—ambient observable to a probability measure supported on
its clean fibre.  The proof includes the epsilon-dependent de-rescaling DCT.
-/
theorem exponentialPosteriorWeight_ambient_test_tendsto_limitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x, ‖test x‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x : ℝ × ℝ, test x * exponentialPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : ℝ × ℝ, test x ∂exponentialAmbientLimitMeasure)) := by
  have hnum := inv_mul_exponentialAmbientTest_integral_tendsto
    test hcontinuous bound hbound
  have hden := inv_mul_exponentialEvidence_tendsto_rescaledLimit
  have hden_ne : (∫ p : ℝ × ℝ, exponentialRescaledLimitDensity p ∂volume) ≠ 0 :=
    ne_of_gt exponentialRescaledLimitDensity_integral_pos
  have hquot := hnum.div hden hden_ne
  rw [← integral_deRescaledLimitObservable_eq_ambientLimitMeasure test hcontinuous]
  apply Tendsto.congr' ?_ hquot
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  symm
  calc
    ∫ x : ℝ × ℝ, test x * exponentialPosteriorWeight epsilon x ∂volume =
      ∫ x : ℝ × ℝ,
        (test x * exponentialAmbientLikelihood epsilon x) /
          exponentialEvidence epsilon ∂volume := by
        unfold exponentialPosteriorWeight
        apply integral_congr_ae
        filter_upwards with x
        ring
    _ = (∫ x : ℝ × ℝ,
        test x * exponentialAmbientLikelihood epsilon x ∂volume) /
          exponentialEvidence epsilon := by
        rw [MeasureTheory.integral_div]
    _ = (epsilon⁻¹ * ∫ x : ℝ × ℝ,
        test x * exponentialAmbientLikelihood epsilon x ∂volume) /
          (epsilon⁻¹ * exponentialEvidence epsilon) := by
        field_simp [ne_of_gt hepsilon_pos, (exponentialEvidence_pos hepsilon_pos).ne']

end

end VPSP.P1VariableJacobianPosteriorLaw

#print axioms VPSP.P1VariableJacobianPosteriorLaw.exponentialRescaledDensity_integral_tendsto
#print axioms VPSP.P1VariableJacobianPosteriorLaw.exponentialPosteriorWeight_rescaled_test_tendsto
#print axioms VPSP.P1VariableJacobianPosteriorLaw.exponentialRescaledLimitMeasure_isProbability
#print axioms VPSP.P1VariableJacobianPosteriorLaw.exponentialPosteriorWeight_rescaled_test_tendsto_limitMeasure
#print axioms VPSP.P1VariableJacobianPosteriorLaw.exponentialAmbientLimitMeasure_isProbability
#print axioms VPSP.P1VariableJacobianPosteriorLaw.exponentialPosteriorWeight_ambient_test_tendsto_limitMeasure
